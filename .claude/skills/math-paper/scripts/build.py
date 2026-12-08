#!/usr/bin/env python3
"""Compile a LaTeX paper and report only what a reader would see as a defect.

    python3 build.py path/to/paper.tex

Uses the first engine found: tectonic, latexmk, xelatex, pdflatex. Set TEX_ENGINE to
choose one (for example TEX_ENGINE=/tmp/tectonic). Exit status is 1 if the build fails
or the PDF has unresolved references; overfull lines are reported but do not fail it.
"""
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path


def engine():
    chosen = os.environ.get("TEX_ENGINE")
    for name in ([chosen] if chosen else []) + ["tectonic", "/tmp/tectonic", "latexmk", "xelatex", "pdflatex"]:
        path = shutil.which(name) or (name if Path(name).is_file() else None)
        if path:
            return path
    sys.exit("No TeX engine found. Install Tectonic (one binary, fetches packages on demand):\n"
             "  https://tectonic-typesetting.github.io/en-US/install.html\n"
             "or set TEX_ENGINE to an engine.")


def compile_paper(tex):
    exe = engine()
    kind = Path(exe).name
    if kind == "tectonic":
        runs = [[exe, "--keep-logs", tex.name]]
    elif kind == "latexmk":
        runs = [[exe, "-pdf", "-interaction=nonstopmode", "-halt-on-error", tex.name]]
    else:
        runs = [[exe, "-interaction=nonstopmode", "-halt-on-error", tex.name]] * 3
    for run in runs:
        done = subprocess.run(run, cwd=tex.parent, capture_output=True, text=True)
        if done.returncode:
            tail = (done.stdout + done.stderr).strip().splitlines()[-25:]
            sys.exit("Build failed:\n" + "\n".join(tail))
    return kind


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    tex = Path(sys.argv[1]).resolve()
    kind = compile_paper(tex)
    log = tex.with_suffix(".log").read_text(errors="replace")
    # TeX wraps log lines at 79 columns; undo that before matching.
    log = re.sub(r"(?<=.{79})\n", "", log)

    overfull = {}
    for width, where in re.findall(r"Overfull \\hbox \(([\d.]+)pt too wide\) (.*?lines? [\d-]+)", log):
        if float(width) >= 1.0:
            overfull[where] = max(float(width), overfull.get(where, 0))
    unresolved = sorted(set(re.findall(r"(?:Reference|Citation) `([^']+)' on page", log)))
    duplicate = sorted(set(re.findall(r"Label `([^']+)' multiply defined", log)))
    missing = sorted(set(re.findall(r"Missing character: There is no (\S+)", log)))

    print(f"built {tex.with_suffix('.pdf')} with {kind}")
    for where, width in sorted(overfull.items(), key=lambda kv: -kv[1]):
        print(f"  overfull by {width:.1f}pt  {where}")
    for name in unresolved:
        print(f"  unresolved reference or citation: {name}")
    for name in duplicate:
        print(f"  label defined twice: {name}")
    for glyph in missing:
        print(f"  glyph missing from the font: {glyph}")
    if not (overfull or unresolved or duplicate or missing):
        print("  no overfull lines, unresolved references or missing glyphs")
    if kind == "tectonic":
        for extra in (".log", ".aux", ".out"):
            tex.with_suffix(extra).unlink(missing_ok=True)
    sys.exit(1 if unresolved or duplicate or missing else 0)


if __name__ == "__main__":
    main()
