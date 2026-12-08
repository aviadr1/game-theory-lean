---
name: math-paper
description: Write, restyle or review a mathematics research paper in LaTeX so that the PDF is beautiful and easy to read, and build it. Use this whenever a task touches a paper, preprint, note or manuscript under docs/research or any .tex file with theorems and proofs - "make the paper look better", "improve readability", "typeset this proof", "add a figure", "prepare for arXiv", "turn the Lean proof into a paper", "the PDF looks terrible", "format for a journal" - even if the user only says "paper" or "PDF" and never mentions LaTeX or typography.
---

# Mathematics papers that are a pleasure to read

A correct paper can still be unreadable. Readers decide in two pages whether to trust
and finish it, and referees are readers. This skill covers the part of the work that
is not mathematics: the order of ideas, the look of the page, and the checks that keep
both honest.

Three things make a result paper good, in this order:

1. **The reader can find the result and believe it matters** within the first two pages.
2. **Every page gives the eye somewhere to land**: a heading, a displayed formula, a
   figure, a labelled step. A page of unbroken prose with formulas inside the lines is
   where readers stop.
3. **The typography is quiet**: one text face with matching mathematics, a line of
   about 75 characters, consistent spacing, no line running into the margin.

## Workflow

Work in this order. Each stage has a check that looks at the result instead of
assuming it.

### 1. Look before changing anything

```bash
SK=.claude/skills/math-paper
python3 $SK/scripts/build.py   docs/research/X/paper.tex     # compile, list visible defects
uv run  $SK/scripts/pages.py   docs/research/X/paper.pdf /tmp/pages    # contact sheets
python3 $SK/scripts/lint.py    docs/research/X/paper.tex     # habits that hurt readability
python3 $SK/scripts/statements.py docs/research/X/paper.tex > /tmp/before.txt
```

Open the contact sheets with the Read tool and look at the whole paper as texture.
Which pages are grey slabs? Where is the first figure? Does the main theorem appear on
page 1 or 2? Then read the first two pages at full size
(`pages.py paper.pdf out 1 2`) as a referee would.

`build.py` needs a TeX engine. This machine often has only Tectonic at `/tmp/tectonic`;
the script finds it, or set `TEX_ENGINE`. `pages.py` needs `pymupdf`, which `uv run`
installs on the fly.

### 2. Fix the structure (the largest gain)

Read `references/writing.md`, and `references/field.md` for what readers and coauthors
in combinatorics and discrete probability expect of a paper's shape. The usual repairs,
most valuable first:

- Move the main theorem forward and state it with the least notation that makes it true.
- Add an "idea of the proof" passage that a reader can stop after.
- Add figures. A paper about a combinatorial or probabilistic object with no picture of
  that object is missing its best paragraph. Aim for a figure of the model in the
  introduction, one for each construction the proof depends on, and a diagram of which
  result gives which. `references/figures.md` has a recipe for each kind and the checks
  a figure must pass; a figure with a wrong number in it is worse than none.
- Break long proofs into steps with `\step{What this step achieves.}` (defined in the
  preamble), or into claims with the `claim` environment.
- Display the formulas the argument turns on; leave short ones in the line.
- End with a section of final remarks and open problems, then acknowledgements; move
  tables and dictionaries a reader need not read into an appendix.
- Mark each term where it is defined with `\defn{...}`.

### 3. Apply the page design

Copy `assets/preamble.tex` next to the paper and replace the paper's own package and
theorem set-up with `\input{preamble}`; keep the paper's notation macros.
`assets/skeleton.tex` is a complete small paper that uses it, with a TikZ figure in the
house style; build it once to see the target. Read `references/typesetting.md` for the
conventions the preamble assumes (displays, delimiters, references, tables, figures).

A narrower line makes some displays too wide. `build.py` lists them, with the last
words of each offending line so that it can be found in the source. Fix each by
breaking the display at a relation with `align` or `multline`, or by rewording the
paragraph. A reworded paragraph breaks differently, so build again after every few
repairs: fixing one line can push the next one out. Never fix one with `\small`, `\resizebox`, negative space or `\sloppy`: the
reader sees those.

If the paper is going to a journal that requires its own class, read
`references/venues.md` first; the structure and the source-level habits carry over,
the fonts and headings do not.

### 4. Check that nothing mathematical moved

```bash
python3 $SK/scripts/statements.py docs/research/X/paper.tex > /tmp/after.txt
diff /tmp/before.txt /tmp/after.txt
```

The diff must contain only changes you meant to make. A restyle that silently drops a
hypothesis is worse than an ugly paper. If the paper has a numerical check script or a
formal counterpart, run it again, and if statement numbers changed, update every place
outside the paper that cites them (README, PR description, Lean docstrings).

### 5. Look again

Rebuild, re-render, and read every page image, not a sample. Look for: lines in the
margin, a heading at the foot of a page, a figure far from its first mention, a display
split badly across pages, a page that is still a slab. `build.py` must report no
overfull lines and no unresolved references before the work is called done. Run
`lint.py` again; its counts should have fallen, and what remains should be deliberate.

## What the lint findings mean

`lint.py` is a list of places to look, not a score. In rough order of value:

| Finding | Why it matters | Usual repair |
| --- | --- | --- |
| no figure | readers build the picture themselves, or leave | draw the object |
| long proof with no visible steps | the reader cannot tell where they are | `\step{...}` or claims |
| tall formula set inline | fractions and sums in a line push lines apart and are hard to read | display it, or write `a/b` |
| paragraph that is mostly formulas | reads as a wall of symbols | display the key relation, say the rest in words |
| two formulas with no word between them | `$i\le j$, $k\le l$` reads as one formula | put a word between: "for $i\le j$ and $k\le l$" |
| sentence begins with a symbol | the eye misses the sentence break | start with a word: "The function $f$ ..." |
| numbered display never cited | numbers are for looking things up; unused ones are noise | use `\[ ... \]` |
| word that asserts ease | "clearly" is where referees find the gap | give the one-line reason |
| breakable space before `\ref`, `\cite` | "Theorem" ends a line, "3.2" starts the next | `lint.py paper.tex --fix-ties` rewrites them all |
| step marker or end-of-proof mark typed by hand | spacing and numbering drift from proof to proof | `\step{...}` inside a `proof` environment |
| chain of implications in a display | the reader cannot see what feeds what | a diagram of boxes and arrows (`figures.md`) |
| caption too short | a figure is often read before the text | say in sentences what the reader should see |

## Boundaries

- Do not change what a statement claims while restyling. If a statement reads badly
  because it is badly organized, say so and propose the rewrite separately.
- Do not invent citations, journal data or MSC codes; look them up or leave a marked gap.
- Author order, affiliations, acknowledgements and any statement about who approved the
  manuscript are the authors' decisions. Keep what is there.
- Do not present a paper as joint work that a named coauthor has agreed to unless they
  have. A draft prepared for a prospective coauthor says so on its first page until
  they have read it.
- A PDF checked into the repository must be rebuilt from the committed source in the
  same commit.
