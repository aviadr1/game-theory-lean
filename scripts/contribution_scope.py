"""Check one pull request against its merge base without executing contributor code."""
import argparse
from collections import Counter
import json
import re
import subprocess
import sys
import tomllib

from catalog import BUILT, GENERATED, ID_RE, source_path

KINDS = ("formalization", "solution", "golf", "tooling", "video", "seed")
SEED_DIRS = ("Games/", "Problems/", "Solutions/", "catalog/")
# Reader-facing guide fields: where to play the challenge, its starting position, what it
# teaches, and how to explain it. A seed may fill or revise these on existing entries, because they change no
# statement or credit.
GUIDE_FIELDS = {"play", "plain", "math", "setup", "purpose"}


def git(*args):
    return subprocess.check_output(["git", *args])


def content(rev, path):
    return git("show", f"{rev}:{path}").decode()


def changes(base, head):
    fields = git("diff", "--no-renames", "--name-status", "-z", base, head).decode().split("\0")
    return dict(zip(fields[1::2], fields[0:-1:2], strict=True))


def proof_helpers(rev, root):
    """Game-specific modules imported by a target, excluding shared foundations."""
    found = set()
    todo = [root]
    while todo:
        path = todo.pop()
        if path in found:
            continue
        found.add(path)
        for mod in re.findall(r"^\s*(?:public\s+)?import\s+(Games\.[\w.]+)\s*$",
                              content(rev, path), flags=re.MULTILINE):
            todo.append(mod.replace(".", "/") + ".lean")
    return found - {root}


def videos(entries):
    return Counter(json.dumps(entry, sort_keys=True) for entry in entries)


def check_seed(goal, base, head, diff, paths):
    """A maintainer-approved batch of new games, statements, solutions and proposals.

    A seed may only add files, so it cannot rewrite an accepted statement, change the
    rules under an existing statement, edit credits or videos, or carry tooling. The one
    exception: it may fill the guide fields (GUIDE_FIELDS) of existing catalog entries.
    """
    extra = {p for p in paths if not (p.startswith(SEED_DIRS) or p == "Games.lean")}
    if extra:
        raise ValueError("A seed adds games and problems only; send these separately: " +
                         ", ".join(sorted(extra)))
    def guide_only(path):
        if not (path.startswith("catalog/") and path.endswith(".toml") and diff[path] == "M"):
            return False
        old, new = tomllib.loads(content(base, path)), tomllib.loads(content(head, path))
        return {k for k in old.keys() | new.keys() if old.get(k) != new.get(k)} <= GUIDE_FIELDS

    changed = {p for p in paths if p != "Games.lean" and diff[p] != "A" and not guide_only(p)}
    if changed:
        raise ValueError("A seed only adds new files; it changes " + ", ".join(sorted(changed)))
    if "Games.lean" in paths:
        old = Counter(content(base, "Games.lean").splitlines())
        new = Counter(content(head, "Games.lean").splitlines())
        if (old - new) or not all(not line.strip() or re.fullmatch(r"import Games\.[\w.]+", line)
                                  for line in new - old):
            raise ValueError("A seed may only add import lines to Games.lean.")
    # A new entry may not arrive with a film; an existing one keeps its films unchanged
    # (guide_only above), so guide fields stay editable on challenges that have been filmed.
    for path in paths:
        if (path.startswith("catalog/") and path.endswith(".toml") and diff[path] == "A"
                and tomllib.loads(content(head, path)).get("videos")):
            raise ValueError("Submit the video separately.")
    return f"seed {goal}"


def check(title, base, head):
    match = re.fullmatch(r"\[(\w+)\] (.+)", title.strip())
    if not match or match[1] not in KINDS:
        raise ValueError("Start the PR title with one of " + ", ".join(f"[{k}]" for k in KINDS))
    kind, goal = match.groups()
    if any(f"[{other}]" in goal for other in KINDS):
        raise ValueError("Choose exactly one category in the PR title.")
    base = git("merge-base", base, head).decode().strip()
    diff = changes(base, head)
    paths = set(diff) - GENERATED.keys() - BUILT.keys()
    if not paths:
        raise ValueError("Generated outputs alone do not describe a contribution.")
    if kind == "tooling":
        tooling_dirs = (".github/", "scripts/", "tools/", "tests/", "site/", "assets/", "GameTheory/", "docs/")
        tooling_files = {"GameTheory.lean", "lakefile.toml", "lakefile.lean", "lake-manifest.json", "lean-toolchain",
                         "LICENSE", "NOTICE"}
        extra = {p for p in paths if not (p.startswith(tooling_dirs) or p in tooling_files
                 or ("/" not in p and (p.endswith(".md") or p.startswith("."))))}
        extra.update(p for p in paths if p.startswith(("tools/mathlib/MathlibSolutions/", "tools/mathlib/MathlibProblems/")))
        if extra:
            raise ValueError("Outside repository tooling: " + ", ".join(sorted(extra)))
        website = any(p.startswith("site/") for p in paths)
        intake = any(p.startswith((".github/ISSUE_TEMPLATE/", ".github/review/")) or
                     p in {".github/pull_request_template.md", ".github/CODEOWNERS",
                           ".github/workflows/review-triage.yml", ".github/workflows/contribution-scope.yml"}
                     for p in paths)
        if website and intake:
            raise ValueError("Split the website change from the PR or issue intake change.")
        return kind

    if kind == "seed":
        return check_seed(goal, base, head, diff, paths)

    target = goal.split()[0]
    game_only = kind == "formalization" and re.fullmatch(r"[A-Z][A-Za-z0-9]*", target)
    if not game_only and not ID_RE.fullmatch(target):
        raise ValueError(f"After [{kind}], name one Game/Problem" +
                         (" or one Game." if kind == "formalization" else "."))
    statement = f"Problems/{target}.lean"
    solution = f"Solutions/{target}.lean"
    catalog = f"catalog/{target}.toml"
    if not game_only:
        metadata_file = subprocess.run(
            ["git", "cat-file", "-e", f"{head}:{catalog}"], stderr=subprocess.DEVNULL).returncode == 0
        if metadata_file:
            entry = {**tomllib.loads(content(head, catalog)), "id": target}
            statement, solution = (source_path(k, entry) for k in ("Problems", "Solutions"))
    allowed = set()
    if game_only:
        allowed = {p for p in paths if p.startswith(f"Games/{target}/")}
        if paths == allowed and all(p.endswith(".md") for p in allowed):
            return f"formalization {target} guide"
        if not any(p.endswith(".lean") and diff[p] != "D" for p in allowed):
            raise ValueError("A game formalization needs Lean rules or results for the named game.")
        if "Games.lean" in paths:
            old = Counter(content(base, "Games.lean").splitlines())
            new = Counter(content(head, "Games.lean").splitlines())
            if all(not line.strip() or re.fullmatch(rf"import Games\.{target}\.[\w.]+", line)
                   for line in (old - new) + (new - old)):
                allowed.add("Games.lean")
    elif kind == "formalization":
        allowed = {statement, catalog, f"catalog/{target}.svg"}
        if not (paths & allowed) or any(diff[p] not in ("A", "M") for p in paths & allowed):
            raise ValueError("A problem PR must propose or formalize the named target.")
    elif kind in ("solution", "golf"):
        allowed = {solution, catalog}
        if kind == "solution" and diff.get(solution) != "A":
            raise ValueError("A new solution must add the named solution file.")
        if kind == "golf" and (diff.get(solution, "M") != "M" or
                               subprocess.run(["git", "cat-file", "-e", f"{base}:{solution}"],
                                              stderr=subprocess.DEVNULL).returncode):
            raise ValueError("Golf must simplify a solution that already exists on the base branch.")
        if any(p.startswith("Games/") for p in paths):
            helpers = proof_helpers(head, solution)
            if kind == "golf":
                helpers |= proof_helpers(base, solution)
            allowed |= {p for p in helpers - proof_helpers(base, statement) if not p.endswith("/Rules.lean")}
        if not (paths & (allowed - {catalog})):
            raise ValueError("The PR must change the proof or its certificate.")
    else:
        allowed = {catalog}
        if diff.get(catalog) != "M":
            raise ValueError("Add or revise one video on an existing catalog entry.")

    unexpected = paths - allowed
    if unexpected:
        raise ValueError(f"Outside the {kind} target {target}: " + ", ".join(sorted(unexpected)))
    if catalog in paths:
        old = {} if diff[catalog] == "A" else tomllib.loads(content(base, catalog))
        new = tomllib.loads(content(head, catalog))
        fields = {k for k in old.keys() | new.keys() if old.get(k) != new.get(k)}
        if kind == "video":
            before, after = videos(old.get("videos", [])), videos(new.get("videos", []))
            if fields != {"videos"} or (after - before).total() != 1 or (before - after).total() > 1:
                raise ValueError("Change exactly one video entry and leave all other catalog fields intact.")
        elif "videos" in fields and (old.get("videos") or new.get("videos")):
            raise ValueError("Submit the video separately.")
        if kind in ("solution", "golf"):
            permitted = {"solved_by", "ai_assisted"}
            if kind == "solution":
                permitted.update(("status", "proof_track"))
            if fields - permitted:
                raise ValueError("Only matching solution status and attribution belong with the proof.")
        if kind == "formalization" and (old.get("solved_by", []) != new.get("solved_by", []) or
                (old.get("status") != new.get("status") and new.get("status") in ("solved", "disproved"))):
            raise ValueError("Submit solution status and credits with the solution.")
    return f"{kind} {target}"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base")
    parser.add_argument("head")
    parser.add_argument("title")
    args = parser.parse_args()
    try:
        print(check(args.title, args.base, args.head))
    except (ValueError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
