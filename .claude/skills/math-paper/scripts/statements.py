#!/usr/bin/env python3
"""Print every numbered statement of a paper (theorems, definitions, examples, remarks)
in a normal form, for diffing.

    python3 statements.py paper.tex > before.txt     # before a restyle or rewrite
    python3 statements.py paper.tex > after.txt      # after it
    diff before.txt after.txt                        # must show only intended changes

A restyle must not change what is claimed. Whitespace, line breaks and comments are
removed, so the diff is empty unless the text of a statement changed.
"""
import re
import sys
from pathlib import Path

ENVS = ("theorem|proposition|lemma|corollary|definition|conjecture|question|claim|"
        "example|remark|assumption|hypothesis|problem")


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    text = re.sub(r"(?<!\\)%.*", "", Path(sys.argv[1]).read_text())
    for m in re.finditer(r"\\begin\{(" + ENVS + r")\}(.*?)\\end\{\1\}", text, flags=re.S):
        label = re.search(r"\\label\{([^}]+)\}", m.group(2))
        body = " ".join(re.sub(r"\\label\{[^}]+\}", "", m.group(2)).split())
        print(f"[{m.group(1)} {label.group(1) if label else '?'}] {body}\n")


if __name__ == "__main__":
    main()
