#!/usr/bin/env python3
"""Find the habits that make a correct mathematics paper hard to read.

    python3 lint.py path/to/paper.tex          # report, most valuable findings first
    python3 lint.py path/to/paper.tex --all    # list every location, not the first few
    python3 lint.py path/to/paper.tex --fix-ties   # rewrite the file: a tie before every
                                                   # \\cite and between "Theorem" and \\ref

Every finding is a suggestion with a line number. None is a rule without exceptions:
read the line before changing it. The checks work on the LaTeX source, so they miss
anything hidden inside macros.
"""
import re
import sys
from collections import defaultdict
from pathlib import Path

DISPLAY_ENVS = r"equation\*?|align\*?|gather\*?|multline\*?|alignat\*?|flalign\*?|displaymath"
TALL = re.compile(r"\\(?:d?frac|sum|prod|int|bigcup|bigcap|binom|substack|sqrt\b.*\\frac)|\\\\")
FILLER = re.compile(r"\b(clearly|obviously|trivially|it is easy to see|it is easily seen|"
                    r"it is well[- ]known that|needless to say|of course)\b", re.I)


def strip_comments(text):
    return re.sub(r"(?<!\\)%.*", "", text)


def line_of(text, pos):
    return text.count("\n", 0, pos) + 1


def inline_math(text):
    """Yield (start, body) for every $...$ and \\(...\\) outside display mathematics."""
    blank = lambda m: " " * len(m.group(0)) if "\n" not in m.group(0) else \
        re.sub(r"[^\n]", " ", m.group(0))
    masked = re.sub(r"\\begin\{(" + DISPLAY_ENVS + r")\}.*?\\end\{\1\}", blank, text, flags=re.S)
    masked = re.sub(r"\\\[.*?\\\]", blank, masked, flags=re.S)
    masked = re.sub(r"\\begin\{(verbatim|lstlisting|tikzpicture)\}.*?\\end\{\1\}", blank, masked, flags=re.S)
    masked = masked.replace(r"\$", "  ")
    for m in re.finditer(r"\$([^$]+)\$|\\\((.+?)\\\)", masked, flags=re.S):
        yield m.start(), (m.group(1) or m.group(2))


KINDS = (r"Theorem|Lemma|Proposition|Corollar(?:y|ies)|Section|Definition|Remark|Figure|"
         r"Table|Example|Step|Appendix|Conjecture|Question|Claim")


def fix_ties(path):
    """Replace the breakable space before \\cite, and between a word like Theorem and
    \\ref, by a tie. This is the one repair that is safe to make without reading."""
    raw = path.read_text()
    new, cites = re.subn(r"(?<=[A-Za-z,;:)}])[ \n](?=\\cite\b)", "~", raw)
    new, refs = re.subn(r"\b((?:" + KINDS + r")s?)[ \n](?=\\(?:eq)?ref\{)", r"\1~", new)
    path.write_text(new)
    print(f"lint: {cites} ties before \\cite and {refs} before \\ref written to {path}")
    print("      (a paragraph may now break differently: build again and look)")


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    if len(args) != 1:
        sys.exit(__doc__)
    if "--fix-ties" in sys.argv:
        return fix_ties(Path(args[0]))
    show_all = "--all" in sys.argv
    raw = Path(args[0]).read_text()
    text = strip_comments(raw)
    raw_with_pictures = text
    # Pictures and verbatim text are not prose: blank them, keeping line numbers.
    text = re.sub(r"\\begin\{(tikzpicture|verbatim|lstlisting)\}.*?\\end\{\1\}",
                  lambda m: re.sub(r"[^\n]", " ", m.group(0)), text, flags=re.S)
    body_start = text.find(r"\begin{document}")
    found = defaultdict(list)          # check -> [(line, detail)]

    def add(check, pos, detail=""):
        if pos >= body_start:
            found[check].append((line_of(text, pos), detail))

    # ---- structure of the paper ---------------------------------------------------
    pages_guess = max(1, len(re.findall(r"\S+", text[body_start:])) // 520)
    figures = len(re.findall(r"\\begin\{figure\*?\}", text))
    if pages_guess >= 6 and figures == 0:
        found["no figure in a paper of about %d pages" % pages_guess].append((0, ""))
    abstract = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", text, flags=re.S)
    if abstract:
        words = len(re.findall(r"[A-Za-z]{2,}", abstract.group(1)))
        if words > 200:
            add("abstract longer than 200 words", abstract.start(), f"{words} words")
        if r"\cite" in abstract.group(1):
            add("citation inside the abstract", abstract.start())
    for m in re.finditer(r"\\begin\{proof\}(.*?)\\end\{proof\}", text, flags=re.S):
        lines = m.group(1).count("\n")
        marked = len(re.findall(r"\\step\b|\\emph\{(?:Step|Case|Claim)|\\textit\{(?:Step|Case|Claim)|"
                                r"\\begin\{(?:claim|enumerate|itemize)\}|\\medskip|\\smallskip", m.group(1)))
        if lines > 45 and marked < lines // 30:
            add("long proof with no visible steps", m.start(), f"{lines} source lines")
        if re.search(r"(\\\]|\\end\{(?:" + DISPLAY_ENVS + r")\})\s*$", m.group(1)) \
                and r"\qedhere" not in m.group(1)[-400:]:
            add(r"proof ends in a display without \qedhere", m.end())

    # ---- inline mathematics -------------------------------------------------------
    for pos, body in inline_math(text):
        flat = " ".join(body.split())
        if TALL.search(body):
            add("tall formula set inline (fraction, sum, product)", pos, flat[:70])
        elif len(flat) > 75:
            add("long formula set inline", pos, flat[:70])
        if re.search(r"\\left\b", body):
            add(r"\left ... \right inside inline mathematics", pos, flat[:70])
    for m in re.finditer(r"(?:(?<=\.)|(?<=\.\})|\n\n)\s*\$(?=\\?[A-Za-z])", text):
        add("sentence begins with a symbol", m.end())
    for m in re.finditer(r"\$\s*[,;]?\s*\$", text.replace("$$", "  ")):
        add("two formulas with no word between them", m.start())
    for para in re.finditer(r"(?:[^\n]+\n)+", text[body_start:]):
        chunk = para.group(0)
        if chunk.lstrip().startswith("\\begin") or len(chunk) < 500:
            continue
        maths = sum(len(m) for m in re.findall(r"\$[^$]+\$", chunk))
        if maths / len(chunk) > 0.45:
            add("paragraph that is more than 45% formulas", body_start + para.start(),
                f"{100 * maths // len(chunk)}% of {len(chunk)} characters")

    # ---- displays and references --------------------------------------------------
    labels = set(re.findall(r"\\label\{([^}]+)\}", text))
    used = set()
    # References made inside pictures count: a diagram of results cites them.
    for group in re.findall(r"\\(?:eq|c|C|auto|page)?ref\*?\{([^}]+)\}", raw_with_pictures):
        used.update(name.strip() for name in group.split(","))
    for m in re.finditer(r"\\begin\{(equation|align|gather|multline)\}(.*?)\\end\{\1\}", text, flags=re.S):
        own = re.findall(r"\\label\{([^}]+)\}", m.group(2))
        if not own:
            add("numbered display with no label (number it only if it is cited)", m.start())
        for name in own:
            if name not in used:
                add("numbered display that is never cited", m.start(), name)
    for name in sorted(labels - used):
        if not name.startswith(("eq:", "sec:")):
            pos = text.find(r"\label{" + name + "}")
            add("label that is never cited", pos, name)
    for m in re.finditer(r"\b(Theorem|Lemma|Proposition|Corollary|Section|Definition|Remark|Figure|Table)"
                         r"s?[ ~]\(?\d+(\.\d+)*\b", text[body_start:]):
        at = body_start + m.start()
        before, after = text[max(0, at - 160): at], text[at: at + 120]
        in_cite = before.rfind(r"\cite[") > before.rfind("]")
        quoted = before.rfind("``") > before.rfind("''")
        if not (in_cite or quoted or r"\cite" in after):
            add(r"number typed by hand where \ref or \cref belongs", body_start + m.start(), m.group(0))
    for m in re.finditer(r"\b(?:Theorem|Lemma|Proposition|Corollar(?:y|ies)|Section|Definition|"
                         r"Remark|Figure|Table|Example|Step)s?\s+\\(?:eq)?ref\{", text):
        add(r"breakable space before \ref (write Theorem~\ref{...})", m.start())
    for m in re.finditer(r"[A-Za-z,;:)}][ \n]\\cite\b", text):
        add(r"breakable space before \cite (--fix-ties repairs these)", m.start())

    # ---- structure typed by hand --------------------------------------------------
    for m in re.finditer(r"\\(?:emph|textit|textbf|underline)\{\s*(?:Step\s*\d|First\b|Second\b|Third\b)"
                         r"|\{\\(?:em|it|bf)\s+Step\s*\d", text):
        add(r"step marker typed by hand (use \step{What the step achieves.})", m.start())
    for m in re.finditer(r"\\qed\b(?!here)|\\(?:Box|blacksquare)\s*\$?\s*\n\s*\n", text):
        add(r"end-of-proof mark typed by hand (use the proof environment)", m.start())
    for m in re.finditer(r"\\\[(.*?)\\\]|\\begin\{(" + DISPLAY_ENVS + r")\}(.*?)\\end\{\2\}", text, flags=re.S):
        arrows = len(re.findall(r"\\(?:x?Rightarrow|Longrightarrow|implies)\b", m.group(0)))
        if arrows >= 3:
            add("chain of implications in a display (draw it as a diagram of boxes and arrows)",
                m.start(), f"{arrows} arrows")
    for m in re.finditer(r"\\begin\{figure\*?\}(.*?)\\end\{figure\*?\}", raw_with_pictures, flags=re.S):
        caption = re.search(r"\\caption\{", m.group(1))
        if not caption:
            add("figure without a caption", m.start())
        elif len(re.findall(r"[A-Za-z]{2,}", m.group(1)[caption.end():])) < 12:
            add("caption too short to be read without the text", m.start())

    # ---- old or fragile markup ----------------------------------------------------
    for m in re.finditer(r"\$\$", text):
        add(r"$$ ... $$ (use \[ ... \]; $$ breaks spacing and fleqn)", m.start())
    for m in re.finditer(r"\\begin\{eqnarray", text):
        add("eqnarray (use align; eqnarray spaces relations wrongly)", m.start())
    for m in re.finditer(r"\\(?:bf|it|rm|sc)\b(?![a-zA-Z])|\{\\em\b", text):
        add(r"plain-TeX font switch (\bf, \it, {\em ...})", m.start())
    for m in re.finditer(r"(?<!\\)\.\.\.", text):
        add(r"three typed dots (use \dots)", m.start())
    for a, b in (("epsilon", "varepsilon"), ("phi", "varphi")):
        if re.search(r"\\%s\b" % a, text) and re.search(r"\\%s\b" % b, text):
            found[rf"both \{a} and \{b} are used"].append((0, ""))
    for m in FILLER.finditer(text[body_start:]):
        add("word that asserts ease instead of giving the reason", body_start + m.start(), m.group(0))

    # ---- report -------------------------------------------------------------------
    if not found:
        print("lint: nothing to report")
        return
    order = sorted(found, key=lambda check: (found[check][0][0] != 0, -len(found[check])))
    for check in order:
        hits = sorted(set(found[check]))
        print(f"\n{check}" + (f"  [{len(hits)}]" if hits[0][0] else ""))
        for line, detail in hits if show_all else hits[:6]:
            if line:
                print(f"    line {line}" + (f":  {detail}" if detail else ""))
        if not show_all and len(hits) > 6:
            print(f"    ... and {len(hits) - 6} more (--all lists them)")


if __name__ == "__main__":
    main()
