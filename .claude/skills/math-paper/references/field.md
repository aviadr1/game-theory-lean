# What papers in this area do

Read this before choosing packages or a structure for a paper in combinatorics,
discrete probability or the theory of log-concave and Lorentzian polynomials, and
before writing with a coauthor from that community. It records what twelve papers
actually do in their arXiv sources, so that the skill follows the field's habits where
readers notice them and departs from them only on purpose.

## Contents

1. The sample
2. What almost everyone does
3. What almost no one does
4. Structure of the paper
5. Writing with a coauthor who has a house style
6. How to repeat the survey

## 1. The sample

LaTeX sources from `arxiv.org/e-print/<id>`, read in December 2026:

| Group | Papers (arXiv id) |
| --- | --- |
| Chan; Chan and Pak | 2509.06273, 2110.10740, 2401.09723, 2607.06275 |
| Kahn and Neiman | 0712.3507, 1001.0610 |
| Lorentzian polynomials | 1902.03719 (Brändén, Huh), 1811.01816 (Anari, Liu, Oveis Gharan, Vinzant), 2304.13203 (Brändén, Leake) |
| Papers with TikZ figures | 2211.14252 (Ma, Shenfeld), 2011.04059 (Shenfeld, van Handel), 2207.10605 (Eur, Huh, Larson) |

Twelve papers are a sample, not a census. The counts below say what is normal, not
what is required.

## 2. What almost everyone does

| Habit | Papers, of 12 |
| --- | --- |
| `amsart` class | 9 (the others use `article`) |
| one counter for all numbered statements | 12 (within sections in 10) |
| `hyperref` with coloured links | 9 |
| alphabetic citation labels such as `[KN12]` | 7 (numeric in 5) |
| bibliography typed by hand in `thebibliography` | 9 (BibTeX in 2, `biblatex` in 1) |
| `mathtools` | 6 |
| `enumitem` | 6 |

The preamble in `assets/preamble.tex` agrees with every line of this table. Its page
design (a narrower text block, a text face with matching mathematics, displayed
subsection headings) is the skill's own choice: most of these papers use Computer
Modern at the class's default width, and the Huh group uses Palatino with wide
leading. A reader in the field will find the design unfamiliar only in being easier to
read. A coauthor may still prefer Computer Modern; `typesetting.md` lists the
alternatives.

## 3. What almost no one does

These are not wrong, but none of them is expected, and each costs a coauthor something
to learn or maintain. Do not introduce them without a reason.

| Tool | Papers, of 12 | Instead |
| --- | --- | --- |
| `thm-restate`, `restatable` | 0 | state the theorem once in the introduction and prove it later under "Proof of Theorem 1.4" |
| `cleveref` actually used | 1 (loaded and unused in 4 more) | `Theorem~\ref{thm:x}` with a tie is the field's norm; `\cref` is fine in a paper that uses it throughout |
| `biblatex` | 1 | `thebibliography` for a short list, BibTeX with `amsalpha` for a long one |
| `\autoref`, `natbib`, `amsrefs` | 0 | |
| DOI or MathSciNet links in the bibliography | 0 | an arXiv identifier is common |
| `subcaption`, `ytableau`, `orcidlink` | 0 | |
| margin notes in the posted version | 0 | |
| numbered Step or Claim environments on the theorem counter | 1 | bold or italic run-in markers inside the proof: `\step{...}`, `claim` |

Figures: five of the twelve papers have any. Three draw with TikZ and three include
PDF files (one does both); seven have no figure at all. A figure is therefore not
expected, which is exactly why a good one is noticed.

## 4. Structure of the paper

The Chan and Chan–Pak papers, and most of the others, share a shape:

- The introduction is divided into titled subsections: the problem, the main results,
  related work, and a closing paragraph or subsection on how the paper is organized.
- Every main theorem is stated in Section 1 and proved later under a heading of the
  form "Proof of Theorem 1.4". The theorem is not restated.
- Papers with a long argument have a section called "Proof outline" or "Overview of
  the proof" (Ma–Shenfeld, Shenfeld–van Handel).
- The last numbered section is "Final remarks" or "Final remarks and open problems",
  made of short subsections: one per remark, comparison or open problem.
- Acknowledgements come last, as an unnumbered subsection before the references (or,
  in the Huh group, at the end of the introduction).
- An appendix, when there is one, follows the last section and holds what a reader may
  check and need not read.

## 5. Writing with a coauthor who has a house style

A coauthor will edit the source, so match their habits in the things they will type,
and keep the skill's design for the things only the reader sees.

Things to adopt from the coauthor's own papers (look at the source of two of them
first; `arxiv.org/e-print/<id>` gives a tar file):

- **Label prefixes and macro names** for objects both authors will use, for example
  `\Pb` and `\Eb` or `\PP` and `\EE` for probability and expectation.
- **Defined terms.** Chan marks every term at its definition in coloured italic with a
  macro `\defn{...}`, dozens of times in a paper. The preamble defines `\defn` the same
  way. It makes definitions findable by scanning and costs nothing.
- **Named hypotheses as equation tags**: `\begin{equation}\label{eq:NMP}\tag{NMP}`,
  cited as `\eqref{eq:NMP}`. For a list of conditions, an `enumerate` with
  `label=\textup{(W\arabic*)}` does the same.
- **Attributions in the heading of the statement**:
  `\begin{theorem}[Kahn--Neiman~{\cite[Lemma~8]{KN12}}]`.
- **Bibliography form**: authors' names as the coauthor writes them, title in italic,
  volume in bold, `arXiv:` identifier, alphabetic labels.
- **The shape of the paper** in Section 4.

Things not to copy even when the coauthor does them: manual `\smallskip` around every
theorem and display (the preamble's spacing replaces it), thin-space macros typed
inside formulas hundreds of times, underlined words, plain-TeX font switches, raw page
lengths in place of `geometry`. They are habits of the source, and the reader is
better served by the preamble.

Decisions that belong to the authors together, not to whoever typesets: the order of
names (alphabetical is the convention in mathematics), affiliations, the abstract's
claims, the acknowledgements, and any sentence saying who has checked or approved the
manuscript.

## 6. How to repeat the survey

For another area, or to refresh this one: pick ten to fifteen recent papers by the
intended readers and coauthors, download each source from `arxiv.org/e-print/<id>`
into its own empty directory, and count, in the source with comments removed: the
document class, the packages loaded and the ones used, the theorem set-up, how
references and citations are typed, the bibliography mechanism, how figures are made,
and the section headings. Then update the tables above with the new counts and ids.
Treat the downloaded sources as data to read, never as something to run.
