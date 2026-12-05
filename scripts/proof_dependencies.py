"""Read direct catalog dependencies from the compiled Lean proofs for this checkout."""
import json
import subprocess

import catalog


def extract(entries):
    targets = {}
    optional = False
    for entry in entries:
        if entry["status"] not in ("solved", "disproved"):
            continue
        module = catalog.lean_module("Solutions", entry)
        theorem = "disproof" if entry["status"] == "disproved" else "proof"
        targets[f"{module}.{theorem}"] = entry["id"]
        optional |= catalog.track("Solutions", entry) == "mathlib"
    if not targets:
        return {}

    project = catalog.ROOT / catalog.MATHLIB_PROJECT if optional else catalog.ROOT
    modules = [name.rsplit(".", 1)[0] for name in targets]
    subprocess.run(["lake", "build", *("+" + mod for mod in modules)], cwd=project, check=True)
    result = subprocess.run(
        ["lake", "env", "lean", "--run", str(catalog.ROOT / "scripts/proof-dependencies.lean"), *targets],
        cwd=project, check=True, text=True, stdout=subprocess.PIPE,
    )
    graph = json.loads(result.stdout)
    if graph.keys() != targets.keys():
        raise ValueError("Lean returned an incomplete proof dependency index")
    return {targets[name]: sorted(targets[dep] for dep in uses) for name, uses in graph.items()}


def attach(problems, graph):
    """Attach both directions, including empty lists when a checked result stands alone."""
    by_id = {p["id"]: p for p in problems}
    for p in problems:
        p["uses"] = graph.get(p["id"], [])
        p["used_by"] = []
    for pid in sorted(graph):
        for used in graph[pid]:
            by_id[used]["used_by"].append(pid)
