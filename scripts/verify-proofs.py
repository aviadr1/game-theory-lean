#!/usr/bin/env python3
"""Build selected or all Lean targets, then run parallel multi-core kernel replay & axiom audits."""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from ci_plan import ModuleGraph, ROOT  # noqa: E402

AUDIT_STMT_RE = re.compile(r"^#audit_statement\s+(Problems\.[A-Za-z0-9_.]+)\.statement\s*$")
AUDIT_SOL_RE = re.compile(
    r"^#audit_solution\s+(Solutions\.[A-Za-z0-9_.]+)\.(?:proof|disproof)\s+"
    r"(?:proves|disproves)\s+(Problems\.[A-Za-z0-9_.]+)\.statement\s*$"
)
DECL_COUNT_RE = re.compile(r"Kernel replay and axiom audit passed for (\d+) declarations")


def extract_verify_checks(root: Path, selected: set[str]) -> tuple[list[str], list[str]]:
    """Return `(imports, audit_lines)` from `Verify.lean` relevant to `selected` modules."""
    verify_path = root / "Verify.lean"
    if not verify_path.is_file():
        return [], []
    imports: list[str] = []
    seen_imports: set[str] = set()
    lines: list[str] = []

    def add_import(mod: str) -> None:
        if mod not in seen_imports:
            seen_imports.add(mod)
            imports.append(mod)

    for raw in verify_path.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        m_stmt = AUDIT_STMT_RE.match(line)
        if m_stmt:
            prob_mod = m_stmt.group(1)
            if prob_mod in selected:
                add_import(prob_mod)
                lines.append(line)
            continue
        m_sol = AUDIT_SOL_RE.match(line)
        if m_sol:
            sol_mod, prob_mod = m_sol.group(1), m_sol.group(2)
            if sol_mod in selected or prob_mod in selected:
                add_import(prob_mod)
                add_import(sol_mod)
                lines.append(line)
    return imports, lines


def run_verify_audit_snippet(root: Path, imports: list[str], lines: list[str]) -> float:
    """Execute the exact `GameTheory.Audit` `#audit_statement`/`#audit_solution` lines for a shard."""
    if not lines:
        return 0.0
    t0 = time.monotonic()
    snippet = ["import GameTheory.Audit"]
    snippet.extend(f"import {mod}" for mod in imports)
    snippet.append("")
    snippet.extend(lines)
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=root,
        input="\n".join(snippet) + "\n",
        text=True,
        capture_output=True,
    )
    if proc.stdout:
        sys.stdout.write(proc.stdout)
    if proc.stderr:
        sys.stderr.write(proc.stderr)
    if proc.returncode != 0:
        raise subprocess.CalledProcessError(proc.returncode, proc.args, proc.stdout, proc.stderr)
    return time.monotonic() - t0


def run_replay_batch(root: Path, audit_src: str, batch: list[str]) -> dict:
    """Audit and kernel-replay a single DAG-convex batch of modules."""
    t0 = time.monotonic()
    imports = "".join(f"import {name}\n" for name in batch)
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=root,
        input=imports + audit_src,
        text=True,
        capture_output=True,
    )
    elapsed = time.monotonic() - t0
    if proc.returncode != 0:
        detail = "\n".join(part for part in (proc.stdout.strip(), proc.stderr.strip()) if part)
        raise RuntimeError(
            f"Kernel replay audit failed for batch [{', '.join(batch)}] "
            f"(exit {proc.returncode}, {elapsed:.1f}s):\n{detail}"
        )
    decl_count = 0
    m = DECL_COUNT_RE.search(proc.stdout)
    if m:
        decl_count = int(m.group(1))
    return {
        "modules": batch,
        "declarations": decl_count,
        "seconds": round(elapsed, 3),
        "stdout": proc.stdout.strip(),
    }


def resolve_selected_modules(graph: ModuleGraph, args: argparse.Namespace) -> tuple[list[str], bool]:
    """Return `(selected_modules, include_default_targets)` from CLI arguments."""
    explicit: list[str] = []
    if args.modules:
        explicit.extend(m.strip() for m in args.modules.split(",") if m.strip())
    if args.modules_json:
        loaded = json.loads(args.modules_json)
        if not isinstance(loaded, list) or not all(isinstance(m, str) for m in loaded):
            raise ValueError("--modules-json must be a JSON list of module names")
        explicit.extend(m.strip() for m in loaded if m.strip())
    if args.modules_file:
        raw = Path(args.modules_file).read_text(encoding="utf-8")
        loaded = json.loads(raw) if args.modules_file.endswith(".json") else raw.splitlines()
        explicit.extend(m.strip() for m in loaded if m.strip())

    if not explicit:
        return list(graph.modules), True

    unknown = [m for m in explicit if m not in graph.paths]
    if unknown:
        raise ValueError(f"Unknown Lean module(s): {', '.join(unknown)}")
    return sorted(dict.fromkeys(explicit)), bool(args.include_default_targets)


def verify(args: argparse.Namespace) -> int:
    graph = ModuleGraph(ROOT)
    sources, include_defaults = resolve_selected_modules(graph, args)
    if not sources:
        print("No Lean modules selected; nothing to verify.")
        return 0

    selected_set = set(sources)
    verify_imports, verify_lines = (
        ([], []) if include_defaults else extract_verify_checks(ROOT, selected_set)
    )

    build_seconds = 0.0
    if not args.audit_only:
        targets: list[str] = []
        if include_defaults:
            targets.append("@game-theory-lean")
        else:
            extra_build = set(sources) | set(verify_imports)
            if verify_lines:
                extra_build.add("GameTheory.Audit")
            targets.extend("+" + name for name in sorted(extra_build))
        if include_defaults:
            targets.extend("+" + name for name in sources)

        t_build = time.monotonic()
        print(
            f"Building {len(sources)} module(s)"
            + (" (+ @game-theory-lean)" if include_defaults else "")
            + "...",
            flush=True,
        )
        subprocess.run(["lake", "--wfail", "build", *targets], cwd=ROOT, check=True)
        build_seconds = time.monotonic() - t_build

    verify_audit_seconds = 0.0
    if verify_lines:
        print(f"Running {len(verify_lines)} GameTheory.Audit check(s) for selected catalog entries...", flush=True)
        verify_audit_seconds = run_verify_audit_snippet(ROOT, verify_imports, verify_lines)

    workers = max(1, args.jobs or (os.cpu_count() or 1))
    batches = graph.convex_replay_batches(sources, workers=workers)
    audit_src = (ROOT / "scripts" / "audit-proofs.lean").read_text(encoding="utf-8")

    t_replay = time.monotonic()
    print(
        f"Running kernel replay and axiom audit across {len(sources)} module(s) "
        f"in {len(batches)} convex batch(es) with {min(workers, len(batches))} worker(s)...",
        flush=True,
    )
    results: list[dict] = []
    errors: list[str] = []
    with ThreadPoolExecutor(max_workers=min(workers, len(batches))) as pool:
        futures = {pool.submit(run_replay_batch, ROOT, audit_src, batch): batch for batch in batches}
        for fut in as_completed(futures):
            try:
                res = fut.result()
                results.append(res)
                label = res["modules"][0] if len(res["modules"]) == 1 else f"{len(res['modules'])} modules"
                print(
                    f"  ✔ replayed {label} ({res['declarations']} decls, {res['seconds']:.1f}s)",
                    flush=True,
                )
            except Exception as exc:  # noqa: BLE001
                errors.append(str(exc))

    replay_seconds = time.monotonic() - t_replay
    if errors:
        for err in errors:
            print(err, file=sys.stderr)
        return 1

    total_decls = sum(r["declarations"] for r in results)
    print(
        f"Kernel replay and axiom audit passed for {total_decls} declarations "
        f"across {len(sources)} module(s) "
        f"(build {build_seconds:.1f}s, replay {replay_seconds:.1f}s, "
        f"{len(batches)} batches, {min(workers, len(batches))} workers)."
    )

    if args.timings_out:
        summary = {
            "modules": sources,
            "include_default_targets": include_defaults,
            "build_seconds": round(build_seconds, 3),
            "verify_audit_seconds": round(verify_audit_seconds, 3),
            "replay_seconds": round(replay_seconds, 3),
            "workers": min(workers, len(batches)),
            "declarations": total_decls,
            "batches": sorted(results, key=lambda r: -r["seconds"]),
        }
        Path(args.timings_out).write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--modules", default="", help="Comma-separated Lean module names to build & audit.")
    ap.add_argument("--modules-json", default="", help="JSON array of Lean module names to build & audit.")
    ap.add_argument("--modules-file", default="", help="Path to JSON or newline-delimited module list.")
    ap.add_argument(
        "--include-default-targets",
        action="store_true",
        help="Also build `@game-theory-lean` (default when no explicit modules are given).",
    )
    ap.add_argument("-j", "--jobs", type=int, default=0, help="Parallel kernel replay workers (default: CPU count).")
    ap.add_argument("--audit-only", action="store_true", help="Skip `lake build` and only run kernel replay/audit.")
    ap.add_argument("--timings-out", default="", help="Optional path to write JSON timing breakdown.")
    args = ap.parse_args()
    try:
        return verify(args)
    except subprocess.CalledProcessError as error:
        return error.returncode
    except ValueError as error:
        print(f"error: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
