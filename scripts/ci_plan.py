#!/usr/bin/env python3
"""Lean dependency-graph planner, parallel shard packer, and CI-esta work-selection emitter.

Stdlib-only (Python >= 3.11). Computes:
  - which CI lanes (`catalog`, `statement_freeze`, `ci_tests`, `lean`) are affected
  - the exact transitive closure of affected Lean modules from the import graph
  - balanced, disjoint parallel CI shards grouped by connected game components
  - DAG-convex multi-core kernel replay batches (shared with `scripts/verify-proofs.py`)
  - provider-neutral `ci-esta/work-selection/v1` JSON for CI-esta observability
"""

from __future__ import annotations

import argparse
from collections import defaultdict, deque
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LIBRARIES = ("GameTheory", "Games", "Problems", "Solutions")
AGGREGATOR_MODULES = frozenset({"GameTheory", "Games", "Verify"})

CATALOG_INPUT_PREFIXES = ("catalog/", "Problems/", "Solutions/", "tests/",
                          "tools/mathlib/MathlibProblems/", "tools/mathlib/MathlibSolutions/")
CATALOG_INPUT_FILES = frozenset({
    "docs/research/programs.toml",
    "tools/mathlib/MathlibVerify.lean",
    "PROBLEMS.md",
    "Verify.lean",
    "scripts/catalog.py",
    "scripts/build_site.py",  # tests/test_build_site.py runs in the catalog lane
    "scripts/indexnow.py",  # tests/test_indexnow.py too
    ".github/workflows/ci.yml",
})
CI_TEST_INPUT_PREFIXES = ("scripts/",)
CI_TEST_INPUT_FILES = frozenset({".github/workflows/ci.yml"})
LEAN_GLOBAL_FILES = frozenset({
    "lean-toolchain",
    "lakefile.toml",
    "lake-manifest.json",
    "scripts/verify-proofs.py",
    "scripts/audit-proofs.lean",
    "scripts/ci_plan.py",
    ".github/workflows/ci.yml",
    "GameTheory/Audit.lean",
})
# Pure import-list aggregators: when modified alongside their library files and containing
# only valid `import <known_module>` lines (and nothing imports the aggregator directly),
# selective builds only need to verify the changed modules rather than the entire repo.
AGGREGATOR_PAIRINGS: dict[str, tuple[str, ...]] = {
    "Games.lean": ("Games/",),
    "GameTheory.lean": ("GameTheory/",),
}

# Modules at or above this weight get their own singleton replay batch for LPT parallelism.
HEAVY_MODULE_WEIGHT = 15_000
# Minimum non-dominant remainder weight before splitting across multiple GitHub Actions runners
# (avoids paying ~20s runner + elan startup for tiny <15s game suites).
SHARD_SPLIT_THRESHOLD = 150_000
# Target weight per shard when scaling out multiple heavy game families.
TARGET_SHARD_WEIGHT = 350_000
# Kernel-reduction proofs (e.g. `decide +kernel`, tactic metaprograms) can be small in source
# bytes yet expensive in elaboration and replay; boost their scheduling weight accordingly.
KERNEL_COMPUTE_WEIGHT_FLOOR = 120_000

IMPORT_RE = re.compile(r"^\s*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([A-Za-z_][A-Za-z0-9_'.]*)", re.M)
PURE_IMPORT_LINE_RE = re.compile(r"^\s*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([A-Za-z_][A-Za-z0-9_'.]*)\s*$")
KERNEL_COMPUTE_RE = re.compile(r"\bdecide\s*\+\s*kernel\b|\bLean\.Elab\b|\bimport\s+Lean\b")


def strip_lean_comments(text: str) -> str:
    """Remove `--` line comments and nested `/- ... -/` block comments."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text[i : i + 2] == "--":
            nl = text.find("\n", i)
            if nl == -1:
                break
            out.append("\n")
            i = nl + 1
        elif text[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            if text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def parse_imports(path: Path) -> list[str]:
    text = strip_lean_comments(path.read_text(encoding="utf-8"))
    return IMPORT_RE.findall(text)


def is_pure_import_aggregator(path: Path, known_modules: set[str]) -> bool:
    """Return True iff `path` consists solely of valid `import <known_module>` lines."""
    if not path.is_file():
        return False
    text = strip_lean_comments(path.read_text(encoding="utf-8"))
    saw_import = False
    for line in text.splitlines():
        if not line.strip():
            continue
        match = PURE_IMPORT_LINE_RE.match(line)
        if not match or match.group(1) not in known_modules:
            return False
        saw_import = True
    return saw_import


def discover_modules(root: Path = ROOT, include_verify: bool = False) -> dict[str, Path]:
    """Return `{module_name: path}` for all repository Lean library modules."""
    found: dict[str, Path] = {}
    for library in LIBRARIES:
        lib_dir = root / library
        candidates = [lib_dir.with_suffix(".lean")]
        if lib_dir.is_dir():
            candidates.extend(sorted(lib_dir.rglob("*.lean")))
        for path in candidates:
            if path.is_file():
                mod = ".".join(path.relative_to(root).with_suffix("").parts)
                found[mod] = path
    if include_verify and (root / "Verify.lean").is_file():
        found["Verify"] = root / "Verify.lean"
    return found


def estimate_module_weight(mod: str, path: Path) -> int:
    text = path.read_text(encoding="utf-8")
    weight = len(text.encode("utf-8"))
    if mod.startswith("Solutions.") and KERNEL_COMPUTE_RE.search(text):
        weight = max(weight, KERNEL_COMPUTE_WEIGHT_FLOOR)
    return max(weight, 200)


class ModuleGraph:
    """In-repo Lean module import DAG, transitive closures, weights, and batching helpers."""

    def __init__(self, root: Path = ROOT):
        self.root = root
        self.paths: dict[str, Path] = discover_modules(root, include_verify=False)
        self.modules: list[str] = sorted(self.paths)
        self.imports: dict[str, set[str]] = {}
        self.rev_imports: dict[str, set[str]] = defaultdict(set)
        self.weights: dict[str, int] = {}

        known = set(self.paths)
        for mod, path in self.paths.items():
            direct = {imp for imp in parse_imports(path) if imp in known and imp != mod}
            self.imports[mod] = direct
            self.weights[mod] = estimate_module_weight(mod, path)
            for dep in direct:
                self.rev_imports[dep].add(mod)

        self.trans_imports: dict[str, set[str]] = {}
        for mod in self.modules:
            self.trans_imports[mod] = self._compute_trans_imports(mod)

    def _compute_trans_imports(self, start: str) -> set[str]:
        visited: set[str] = set()
        stack = list(self.imports.get(start, ()))
        while stack:
            cur = stack.pop()
            if cur in visited:
                continue
            visited.add(cur)
            stack.extend(self.imports.get(cur, ()))
        return visited

    def reverse_closure(self, seeds: set[str], include_aggregators: bool = False) -> list[str]:
        """All modules transitively depending on `seeds` (excluding pure aggregators by default)."""
        affected: set[str] = set()
        queue = deque(m for m in seeds if m in self.paths)
        while queue:
            cur = queue.popleft()
            if cur in affected:
                continue
            affected.add(cur)
            for nxt in self.rev_imports.get(cur, ()):
                if not include_aggregators and nxt in AGGREGATOR_MODULES:
                    continue
                if nxt not in affected:
                    queue.append(nxt)
        return sorted(affected)

    def is_convex(self, batch: set[str]) -> bool:
        """True iff no module outside `batch` sits on an import path between two modules in `batch`."""
        for mod in batch:
            for dep in self.imports.get(mod, ()):
                if dep in batch:
                    continue
                if self.trans_imports.get(dep, set()) & batch:
                    return False
        return True

    def convex_replay_batches(self, modules: list[str], workers: int) -> list[list[str]]:
        """Partition `modules` into LPT-ordered DAG-convex batches for parallel kernel replay."""
        unique = list(dict.fromkeys(m for m in modules if m in self.paths))
        if not unique:
            return []

        heavy: list[list[str]] = []
        small: list[str] = []
        for mod in unique:
            if self.weights.get(mod, 0) >= HEAVY_MODULE_WEIGHT:
                heavy.append([mod])
            else:
                small.append(mod)

        # Group small modules into up to `max(1, workers)` balanced DAG-convex batches.
        # Keep modules ordered by (layer, name) so natural convex groups form cleanly.
        target_small_batches = max(1, min(workers, len(small))) if small else 0
        small_batches: list[set[str]] = []
        small_weights: list[int] = []

        # Sort small modules topologically by transitive import count so dependencies stay adjacent.
        small.sort(key=lambda m: (len(self.trans_imports.get(m, ())), m))
        for mod in small:
            w = self.weights.get(mod, 200)
            placed = False
            # Try existing batches from lightest to heaviest when we already have enough batches,
            # or fill up to target_small_batches first to keep workers busy.
            if len(small_batches) < target_small_batches:
                small_batches.append({mod})
                small_weights.append(w)
                placed = True
            else:
                order = sorted(range(len(small_batches)), key=lambda idx: small_weights[idx])
                for idx in order:
                    candidate = small_batches[idx] | {mod}
                    if self.is_convex(candidate):
                        small_batches[idx] = candidate
                        small_weights[idx] += w
                        placed = True
                        break
            if not placed:
                small_batches.append({mod})
                small_weights.append(w)

        batches: list[list[str]] = heavy + [sorted(b) for b in small_batches]
        # Order batches heaviest-first (Longest Processing Time) to minimize parallel tail latency.
        batches.sort(key=lambda b: (-sum(self.weights.get(m, 0) for m in b), b[0]))

        # Safety invariant: exact disjoint partition and every batch is DAG-convex.
        flat = [m for b in batches for m in b]
        assert len(flat) == len(unique) and set(flat) == set(unique), "replay batches must partition modules"
        assert all(self.is_convex(set(b)) for b in batches), "every replay batch must be DAG-convex"
        return batches


def _slug(name: str) -> str:
    s = re.sub(r"([a-z0-9])([A-Z])", r"\1-\2", name)
    return re.sub(r"[^a-z0-9]+", "-", s.lower()).strip("-") or "group"


def _module_family(mod: str) -> str:
    parts = mod.split(".")
    if parts[0] == "GameTheory":
        return "core"
    if len(parts) >= 2 and parts[0] in ("Games", "Problems", "Solutions"):
        return _slug(parts[1])
    return _slug(parts[0])


def pack_lean_shards(
    graph: ModuleGraph,
    selected_modules: list[str],
    lean_mode: str,
    max_shards: int = 4,
    force_single_shard: bool = False,
) -> list[dict]:
    """Pack selected Lean modules into disjoint parallel CI shards grouped by connected game families."""
    modules = sorted(dict.fromkeys(m for m in selected_modules if m in graph.paths))
    if not modules:
        return []

    total_weight = sum(graph.weights.get(m, 0) for m in modules)
    if force_single_shard or max_shards <= 1:
        return [{
            "id": "all" if lean_mode == "full" else _single_shard_name(modules),
            "modules": modules,
            "verify_full": lean_mode == "full",
            "weight": total_weight,
        }]

    # `Games` (Games.lean) is a pure zero-declaration aggregator importing every game;
    # including it in a split shard would force that shard to compile all other games.
    # Its imports are all verified individually across the shards in multi-shard mode.
    split_modules = [m for m in modules if m != "Games"]

    # Separate foundation modules (`GameTheory`, `GameTheory.*`) from game components.
    core_mods = [m for m in split_modules if m == "GameTheory" or m.startswith("GameTheory.")]
    game_mods = [m for m in split_modules if m not in set(core_mods)]
    game_set = set(game_mods)

    # Build weakly connected components over game modules using BOTH cross-game imports
    # (ignoring GameTheory.* edges) AND same-game family membership so all modules of a
    # game stay in one shard and no two shards duplicate building a shared game dependency.
    adj: dict[str, set[str]] = defaultdict(set)
    by_family: dict[str, list[str]] = defaultdict(list)
    for mod in game_mods:
        by_family[_module_family(mod)].append(mod)
        for dep in graph.imports.get(mod, ()):
            if dep in game_set:
                adj[mod].add(dep)
                adj[dep].add(mod)
    for fam_mods in by_family.values():
        first = fam_mods[0]
        for other in fam_mods[1:]:
            adj[first].add(other)
            adj[other].add(first)

    components: list[tuple[str, list[str], int]] = []
    seen: set[str] = set()
    for mod in game_mods:
        if mod in seen:
            continue
        comp: list[str] = []
        queue = deque([mod])
        while queue:
            cur = queue.popleft()
            if cur in seen:
                continue
            seen.add(cur)
            comp.append(cur)
            for nxt in adj.get(cur, ()):
                if nxt not in seen:
                    queue.append(nxt)
        comp.sort()
        fam_weights: dict[str, int] = defaultdict(int)
        for m in comp:
            fam_weights[_module_family(m)] += graph.weights.get(m, 0)
        comp_name = max(sorted(fam_weights), key=lambda f: fam_weights[f])
        components.append((comp_name, comp, sum(graph.weights.get(m, 0) for m in comp)))

    if core_mods:
        components.append(("core", sorted(core_mods), sum(graph.weights.get(m, 0) for m in core_mods)))

    components.sort(key=lambda c: (-c[2], c[0]))
    if len(components) < 2:
        name = "all" if lean_mode == "full" else components[0][0]
        return [{
            "id": name,
            "modules": modules,
            "verify_full": lean_mode == "full",
            "weight": total_weight,
        }]

    split_total = sum(c[2] for c in components)
    heaviest = components[0][2]
    remainder = split_total - heaviest
    if split_total < 2 * SHARD_SPLIT_THRESHOLD or remainder < SHARD_SPLIT_THRESHOLD:
        name = "all" if lean_mode == "full" else _single_shard_name(modules)
        return [{
            "id": name,
            "modules": modules,
            "verify_full": lean_mode == "full",
            "weight": total_weight,
        }]

    # Scale shard count smoothly: 1 shard for the heaviest component + enough shards so no
    # non-dominant shard exceeds the critical path (~75% of heaviest) or TARGET_SHARD_WEIGHT.
    shard_target = max(TARGET_SHARD_WEIGHT, int(heaviest * 0.75))
    extra_shards = max(1, (remainder + shard_target - 1) // shard_target)
    target_shards = max(2, min(max_shards, len(components), 1 + extra_shards))

    # LPT bin-packing of components into `target_shards` buckets.
    buckets: list[list[tuple[str, list[str], int]]] = [[] for _ in range(target_shards)]
    bucket_weights = [0] * target_shards
    for comp in components:
        idx = min(range(target_shards), key=lambda i: (bucket_weights[i], i))
        buckets[idx].append(comp)
        bucket_weights[idx] += comp[2]

    shards: list[dict] = []
    used_ids: set[str] = set()
    for idx, bucket in enumerate(buckets):
        if not bucket:
            continue
        shard_mods = sorted(m for _, ms, _ in bucket for m in ms)
        comp_names = [name for name, _, _ in bucket]
        if len(comp_names) == 1:
            base_id = comp_names[0]
        elif "core" in comp_names:
            base_id = "core-and-games"
        else:
            base_id = f"games-{idx + 1}"
        shard_id = base_id
        suffix = 2
        while shard_id in used_ids:
            shard_id = f"{base_id}-{suffix}"
            suffix += 1
        used_ids.add(shard_id)
        shards.append({
            "id": shard_id,
            "modules": shard_mods,
            "verify_full": False,
            "weight": sum(w for _, _, w in bucket),
        })

    if len(shards) == 1:
        return [{
            "id": "all" if lean_mode == "full" else shards[0]["id"],
            "modules": modules,
            "verify_full": lean_mode == "full",
            "weight": total_weight,
        }]

    flat = [m for s in shards for m in s["modules"]]
    assert len(flat) == len(split_modules) and set(flat) == set(split_modules), "shards must partition modules"
    return shards


def _single_shard_name(modules: list[str]) -> str:
    families = sorted({_module_family(m) for m in modules})
    if len(families) == 1:
        return families[0]
    non_core = [f for f in families if f != "core"]
    if len(non_core) == 1:
        return non_core[0]
    return "selected"


def _matches_any(path: str, prefixes: tuple[str, ...], exact: frozenset[str]) -> bool:
    return path in exact or any(path.startswith(prefix) for prefix in prefixes)


def lean_module_for_path(path: str, root: Path = ROOT) -> str | None:
    if not path.endswith(".lean"):
        return None
    parts = Path(path).with_suffix("").parts
    if not parts:
        return None
    if parts[0] in LIBRARIES:
        return ".".join(parts)
    if path == "Verify.lean":
        return "Verify"
    return None


def git_changed_files(root: Path, base_sha: str | None, head_sha: str | None) -> list[str] | None:
    if not base_sha or set(base_sha) == {"0"}:
        return None
    ref_head = head_sha or "HEAD"
    try:
        proc = subprocess.run(
            ["git", "diff", "--name-only", f"{base_sha}...{ref_head}"],
            cwd=root,
            capture_output=True,
            text=True,
            check=True,
        )
    except subprocess.CalledProcessError:
        try:
            proc = subprocess.run(
                ["git", "diff", "--name-only", base_sha, ref_head],
                cwd=root,
                capture_output=True,
                text=True,
                check=True,
            )
        except subprocess.CalledProcessError:
            return None
    return [line.strip() for line in proc.stdout.splitlines() if line.strip()]


def plan_ci(
    *,
    root: Path = ROOT,
    event_name: str,
    changed_files: list[str] | None,
    collection_complete: bool = True,
    labels: set[str] | None = None,
    mode: str = "auto",
    max_shards: int = 4,
) -> dict:
    """Compute CI lanes, affected Lean modules, parallel shards, and execution context."""
    labels = labels or set()
    graph = ModuleGraph(root)
    force_single_shard = mode == "single-shard"

    fallback = False
    full_checkpoint = False
    reasons: list[str] = []

    if event_name == "schedule":
        full_checkpoint = True
        reasons.append("scheduled full checkpoint")
    elif event_name == "push":
        full_checkpoint = True
        reasons.append("default-branch push runs full checkpoint")
    elif event_name == "workflow_dispatch":
        if mode in ("full", "single-shard"):
            full_checkpoint = True
            reasons.append(f"manual dispatch ({mode})")
        else:
            reasons.append("manual dispatch (auto)")
    elif "test:full" in labels:
        full_checkpoint = True
        reasons.append("PR has `test:full` label")

    if event_name == "pull_request" and not collection_complete:
        fallback = True
        full_checkpoint = True
        reasons.append("PR change collection was incomplete; falling back to full validation")
    elif changed_files is None and not full_checkpoint:
        fallback = True
        full_checkpoint = True
        reasons.append("changed file list unavailable; falling back to full validation")

    files = sorted(set(changed_files or ()))

    # Statement-freeze only applies to pull requests touching Problems/ (or fallback).
    statement_freeze = event_name == "pull_request" and (
        fallback or any(f.startswith(("Problems/", "tools/mathlib/MathlibProblems/")) for f in files)
    )

    catalog = full_checkpoint or any(
        _matches_any(f, CATALOG_INPUT_PREFIXES, CATALOG_INPUT_FILES) for f in files
    )
    ci_tests = full_checkpoint or any(
        _matches_any(f, CI_TEST_INPUT_PREFIXES, CI_TEST_INPUT_FILES) for f in files
    )

    # Determine affected Lean modules.
    lean_mode = "none"
    lean_reason = "No Lean-affecting files changed"
    selected_modules: list[str] = []

    if full_checkpoint:
        lean_mode = "full"
        selected_modules = list(graph.modules)
        lean_reason = "; ".join(reasons) or "full checkpoint"
    else:
        global_hits = [f for f in files if f in LEAN_GLOBAL_FILES]
        known_modules = set(graph.paths)
        for agg_file, prefixes in AGGREGATOR_PAIRINGS.items():
            if agg_file in files:
                agg_mod = Path(agg_file).stem
                paired = any(f.startswith(prefixes) for f in files)
                imported_by_others = bool(graph.rev_imports.get(agg_mod))
                if not paired or imported_by_others or not is_pure_import_aggregator(root / agg_file, known_modules):
                    global_hits.append(agg_file)
        deleted_lean = [f for f in files if f.endswith(".lean") and not (root / f).is_file()]
        verify_only = (
            "Verify.lean" in files
            and not any(f.startswith(("catalog/", "Problems/", "Solutions/")) for f in files)
        )

        if global_hits:
            lean_mode = "full"
            selected_modules = list(graph.modules)
            lean_reason = f"Global Lean input changed: {', '.join(global_hits[:3])}"
        elif deleted_lean:
            lean_mode = "full"
            selected_modules = list(graph.modules)
            lean_reason = f"Deleted Lean file requires full check: {', '.join(deleted_lean[:3])}"
        elif verify_only:
            lean_mode = "full"
            selected_modules = list(graph.modules)
            lean_reason = "Verify.lean changed without matching catalog/problem/solution changes"
        else:
            direct_seeds: set[str] = set()
            for f in files:
                mod = lean_module_for_path(f, root)
                if mod and mod not in AGGREGATOR_MODULES and mod in graph.paths:
                    direct_seeds.add(mod)
                elif f.startswith("catalog/") and f.endswith(".toml"):
                    pid = Path(f).relative_to("catalog").with_suffix("").as_posix()
                    for kind in ("Problems", "Solutions"):
                        cand = f"{kind}.{pid.replace('/', '.')}"
                        if cand in graph.paths:
                            direct_seeds.add(cand)

            if direct_seeds:
                selected_modules = graph.reverse_closure(direct_seeds, include_aggregators=False)
                lean_mode = "selective"
                lean_reason = (
                    f"{len(selected_modules)} of {len(graph.modules)} Lean module(s) affected "
                    f"(from {len(direct_seeds)} directly changed module(s))"
                )

    lean_enabled = bool(selected_modules)
    shards = pack_lean_shards(
        graph,
        selected_modules,
        lean_mode=lean_mode,
        max_shards=max_shards,
        force_single_shard=force_single_shard,
    )

    if lean_mode == "full":
        lean_context = "full-single" if len(shards) == 1 else "full:" + ",".join(s["id"] for s in shards)
    elif lean_mode == "selective":
        digest = hashlib.sha256(
            json.dumps([[s["id"], s["modules"]] for s in shards], separators=(",", ":")).encode("utf-8")
        ).hexdigest()[:16]
        lean_context = f"selective:{digest}"
    else:
        lean_context = ""

    # Evidence reuse is disallowed on manual dispatches, schedules, test:full, or fallback.
    allow_reuse = (
        event_name in ("pull_request", "push")
        and not fallback
        and "test:full" not in labels
    )

    planned_lanes = {
        "catalog": catalog,
        "statement_freeze": statement_freeze,
        "ci_tests": ci_tests,
        "lean": lean_enabled,
    }
    lean_evidence_lanes = {s["id"]: f"Lean proofs ({s['id']})" for s in shards}
    lean_lane_keys = {"lean": [s["id"] for s in shards]} if shards else {}

    return {
        "event_name": event_name,
        "changed_files": files,
        "total_lean_modules": len(graph.modules),
        "selected_lean_modules": selected_modules,
        "lean_mode": lean_mode,
        "lean_reason": lean_reason,
        "fallback": fallback,
        "allow_reuse": allow_reuse,
        "planned_lanes": planned_lanes,
        "lean_shards": shards,
        "lean_context": lean_context,
        "lean_evidence_lanes": lean_evidence_lanes,
        "lean_lane_keys": lean_lane_keys,
        "reasons": {
            "catalog": "Catalog/problem/solution or generated files affected" if catalog else "No catalog inputs changed",
            "statement_freeze": (
                "PR modifies Problems/" if statement_freeze
                else ("Not a pull request" if event_name != "pull_request" else "No files under Problems/ changed")
            ),
            "ci_tests": "CI scripts or workflow changed" if ci_tests else "No CI scripts or workflow changed",
            "lean": lean_reason,
        },
    }


def build_work_selection(
    *,
    plan: dict,
    admitted_lanes: dict[str, bool],
    catalog_reused: dict[str, bool],
    catalog_receipt: str,
    ci_tests_reused: dict[str, bool],
    ci_tests_receipt: str,
    lean_reused: dict[str, bool],
    lean_receipt: str,
    run_id: int,
    run_attempt: int,
    head_sha: str,
    input_identity: str,
) -> tuple[dict, list[dict]]:
    """Build CI-esta `ci-esta/work-selection/v1` payload and pending Lean shards."""
    fallback = bool(plan["fallback"])
    planned = plan["planned_lanes"]
    decisions: list[dict] = []

    def add_simple(name: str, lane_key: str, reused_map: dict[str, bool], receipt: str) -> None:
        if fallback:
            decisions.append({"name": name, "decision": "run", "reason": plan["reasons"][lane_key]})
            return
        if not planned.get(lane_key, False):
            decisions.append({"name": name, "decision": "unaffected", "reason": plan["reasons"][lane_key]})
        elif reused_map.get(lane_key) is True and receipt:
            decisions.append({
                "name": name,
                "decision": "reused",
                "reason": "Matching completed validation receipt for unchanged inputs",
                "receipt": receipt,
            })
        else:
            decisions.append({"name": name, "decision": "run", "reason": plan["reasons"][lane_key]})

    add_simple("Catalog", "catalog", catalog_reused, catalog_receipt)
    if plan["event_name"] == "pull_request":
        if fallback or admitted_lanes.get("statement_freeze", False):
            decisions.append({
                "name": "Statement freeze",
                "decision": "run",
                "reason": plan["reasons"]["statement_freeze"],
            })
        else:
            decisions.append({
                "name": "Statement freeze",
                "decision": "unaffected",
                "reason": plan["reasons"]["statement_freeze"],
            })
    add_simple("CI tests", "ci_tests", ci_tests_reused, ci_tests_receipt)

    shards = plan["lean_shards"]
    pending_shards: list[dict] = []
    if not shards:
        decisions.append({
            "name": "Lean proofs",
            "decision": "run" if fallback else "unaffected",
            "reason": plan["lean_reason"],
        })
    else:
        for shard in shards:
            sid = shard["id"]
            label = f"Lean proofs ({sid})"
            if not fallback and lean_reused.get(sid) is True and lean_receipt:
                decisions.append({
                    "name": label,
                    "decision": "reused",
                    "reason": (
                        f"Matching completed receipt for {len(shard['modules'])} module(s) "
                        f"({plan['lean_mode']} mode)"
                    ),
                    "receipt": lean_receipt,
                })
            else:
                pending_shards.append(shard)
                decisions.append({
                    "name": label,
                    "decision": "run",
                    "reason": (
                        f"Selected {len(shard['modules'])}/{plan['total_lean_modules']} Lean module(s) "
                        f"({plan['lean_mode']}): {plan['lean_reason']}"
                    ),
                })

    payload = {
        "schema_version": "ci-esta/work-selection/v1",
        "provider": "lean-lake-dependency-graph",
        "run_id": run_id,
        "run_attempt": run_attempt,
        "head_sha": head_sha,
        "input_identity": input_identity,
        "fallback": fallback,
        "decisions": decisions,
    }
    return payload, pending_shards


def render_summary(plan: dict, admitted_lanes: dict[str, bool], work_selection: dict, pending_shards: list[dict]) -> str:
    icon = {"run": "Run", "unaffected": "Skip (unaffected)", "reused": "Reuse (proven receipt)"}
    lines = [
        "### CI Plan (`lean-lake-dependency-graph`)",
        "",
        f"- **Event**: `{plan['event_name']}` | **Lean mode**: `{plan['lean_mode']}` | "
        f"**Selected Lean modules**: `{len(plan['selected_lean_modules'])} / {plan['total_lean_modules']}` | "
        f"**Active Lean shards**: `{len(pending_shards) if admitted_lanes.get('lean') else 0}`",
        "",
        "| Check | Decision | Reason |",
        "| :--- | :--- | :--- |",
    ]
    for item in work_selection["decisions"]:
        reason = item["reason"].replace("|", "\\|")
        lines.append(f"| {item['name']} | {icon[item['decision']]} | {reason} |")
    if admitted_lanes.get("lean") and pending_shards:
        lines.extend(["", "<details><summary>Selected Lean shard breakdown</summary>", ""])
        for shard in pending_shards:
            preview = ", ".join(f"`{m}`" for m in shard["modules"][:10])
            extra = f" (+{len(shard['modules']) - 10} more)" if len(shard["modules"]) > 10 else ""
            lines.append(f"- **`{shard['id']}`** ({len(shard['modules'])} modules): {preview}{extra}")
        lines.extend(["", "</details>"])
    return "\n".join(lines) + "\n"


def write_github_outputs(output_path: Path, values: dict[str, str]) -> None:
    with output_path.open("a", encoding="utf-8") as fh:
        for key, value in values.items():
            if "\n" in value:
                delim = f"EOF_{hashlib.sha256(value.encode()).hexdigest()[:12]}"
                fh.write(f"{key}<<{delim}\n{value}\n{delim}\n")
            else:
                fh.write(f"{key}={value}\n")


def cmd_plan(args: argparse.Namespace) -> int:
    changed: list[str] | None = None
    collection_complete = args.collection_complete.lower() == "true"
    if args.changed_files_file and Path(args.changed_files_file).is_file():
        raw = Path(args.changed_files_file).read_text(encoding="utf-8")
        changed = [line.strip() for line in raw.splitlines() if line.strip()]
    elif args.event_name != "pull_request" or collection_complete:
        changed = git_changed_files(ROOT, args.base_sha, args.head_sha)

    labels = {s.strip() for s in (args.labels or "").split(",") if s.strip()}
    plan = plan_ci(
        root=ROOT,
        event_name=args.event_name,
        changed_files=changed,
        collection_complete=collection_complete,
        labels=labels,
        mode=args.mode,
        max_shards=args.max_shards,
    )

    if args.plan_out:
        Path(args.plan_out).write_text(json.dumps(plan, indent=2) + "\n", encoding="utf-8")

    if args.github_output:
        write_github_outputs(Path(args.github_output), {
            "planned-lanes": json.dumps(plan["planned_lanes"], separators=(",", ":")),
            "allow-reuse": "true" if plan["allow_reuse"] else "false",
            "lean-enabled": "true" if plan["planned_lanes"]["lean"] else "false",
            "lean-mode": plan["lean_mode"],
            "lean-context": plan["lean_context"],
            "lean-evidence-lanes": json.dumps(plan["lean_evidence_lanes"], separators=(",", ":")),
            "lean-lane-keys": json.dumps(plan["lean_lane_keys"], separators=(",", ":")),
            "fallback": "true" if plan["fallback"] else "false",
        })
    else:
        print(json.dumps(plan, indent=2))
    return 0


def cmd_finalize(args: argparse.Namespace) -> int:
    plan = json.loads(Path(args.plan_in).read_text(encoding="utf-8"))
    admitted = json.loads(args.admitted_lanes) if args.admitted_lanes else dict(plan["planned_lanes"])
    catalog_reused = json.loads(args.catalog_reused or "{}")
    ci_tests_reused = json.loads(args.ci_tests_reused or "{}")
    lean_reused = json.loads(args.lean_reused or "{}")

    work_selection, pending_shards = build_work_selection(
        plan=plan,
        admitted_lanes=admitted,
        catalog_reused=catalog_reused,
        catalog_receipt=args.catalog_receipt or "",
        ci_tests_reused=ci_tests_reused,
        ci_tests_receipt=args.ci_tests_receipt or "",
        lean_reused=lean_reused,
        lean_receipt=args.lean_receipt or "",
        run_id=args.run_id,
        run_attempt=args.run_attempt,
        head_sha=args.head_sha,
        input_identity=args.input_identity,
    )

    # Keep GitHub Actions matrix nonempty even when `lean` is skipped (GitHub requires a nonempty list).
    matrix_shards = pending_shards if pending_shards else (
        plan["lean_shards"] if plan["lean_shards"]
        else [{"id": "none", "modules": [], "verify_full": False, "weight": 0}]
    )
    # Strip weight from matrix payload to keep job expressions compact.
    compact_matrix = [
        {"id": s["id"], "modules": s["modules"], "verify_full": bool(s.get("verify_full", False))}
        for s in matrix_shards
    ]

    if args.work_selection_out:
        Path(args.work_selection_out).write_text(json.dumps(work_selection, indent=2) + "\n", encoding="utf-8")

    summary_md = render_summary(plan, admitted, work_selection, pending_shards)
    if args.summary_out:
        with Path(args.summary_out).open("a", encoding="utf-8") as fh:
            fh.write(summary_md)

    if args.github_output:
        write_github_outputs(Path(args.github_output), {
            "lanes": json.dumps(admitted, separators=(",", ":")),
            "lean-shards": json.dumps(compact_matrix, separators=(",", ":")),
        })
    else:
        print(summary_md)
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_plan = sub.add_parser("plan")
    p_plan.add_argument("--event-name", required=True)
    p_plan.add_argument("--changed-files-file", default="")
    p_plan.add_argument("--collection-complete", default="true")
    p_plan.add_argument("--base-sha", default="")
    p_plan.add_argument("--head-sha", default="")
    p_plan.add_argument("--labels", default="")
    p_plan.add_argument("--mode", default="auto", choices=("auto", "full", "single-shard"))
    p_plan.add_argument("--max-shards", type=int, default=4)
    p_plan.add_argument("--plan-out", default="")
    p_plan.add_argument("--github-output", default=os.environ.get("GITHUB_OUTPUT", ""))

    p_fin = sub.add_parser("finalize")
    p_fin.add_argument("--plan-in", required=True)
    p_fin.add_argument("--admitted-lanes", default="")
    p_fin.add_argument("--catalog-reused", default="{}")
    p_fin.add_argument("--catalog-receipt", default="")
    p_fin.add_argument("--ci-tests-reused", default="{}")
    p_fin.add_argument("--ci-tests-receipt", default="")
    p_fin.add_argument("--lean-reused", default="{}")
    p_fin.add_argument("--lean-receipt", default="")
    p_fin.add_argument("--run-id", type=int, required=True)
    p_fin.add_argument("--run-attempt", type=int, required=True)
    p_fin.add_argument("--head-sha", required=True)
    p_fin.add_argument("--input-identity", required=True)
    p_fin.add_argument("--work-selection-out", default="")
    p_fin.add_argument("--summary-out", default=os.environ.get("GITHUB_STEP_SUMMARY", ""))
    p_fin.add_argument("--github-output", default=os.environ.get("GITHUB_OUTPUT", ""))

    args = ap.parse_args()
    if args.cmd == "plan":
        return cmd_plan(args)
    return cmd_finalize(args)


if __name__ == "__main__":
    sys.exit(main())
