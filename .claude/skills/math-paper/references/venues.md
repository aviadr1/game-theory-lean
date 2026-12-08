# Document classes, journals and arXiv

Which template to use, and what changes when a paper moves from preprint to journal.
Journal requirements change; before submitting, read the journal's current
instructions for authors and treat this file as orientation only.

## The preprint

Almost every pure-mathematics preprint is written in `amsart` or plain `article`.
`amsart` is the safer base: it provides `\address`, `\email`, `\subjclass`,
`\keywords`, `\thanks` and the `proof` environment, and converting from it to a journal
class is routine. The preamble in `assets/preamble.tex` is `amsart` with the page,
fonts and headings redesigned for reading on screen and on paper.

Most journals accept a PDF in any tidy format for the first submission and ask for
their own class only on acceptance. So the preprint can and should be designed for the
reader.

## Journal classes seen in probability and combinatorics

| Class | Used by |
| --- | --- |
| `amsart` and AMS journal classes built on it | American Mathematical Society journals |
| `imsart` | Institute of Mathematical Statistics journals, for example *Annals of Probability* and *Annals of Applied Probability* |
| `ejpecp` | *Electronic Journal of Probability*, *Electronic Communications in Probability* |
| `svjour3` | Springer journals, for example *Probability Theory and Related Fields* and *Combinatorica* |
| `elsarticle` | Elsevier journals, for example *Stochastic Processes and their Applications* and *Journal of Combinatorial Theory* |
| publisher's own template | Wiley (*Random Structures & Algorithms*), Cambridge (*Combinatorics, Probability and Computing*) |

When converting to a journal class:

- Drop the font, geometry and heading parts of the preamble; the class owns them.
- Keep `mathtools`, the theorem declarations (unless the class defines them), `enumitem`,
  `booktabs`, TikZ, and the notation macros.
- Keep figures as TikZ unless the journal asks for separate PDF files; then externalize
  them (`\usetikzlibrary{external}`) or compile each with the `standalone` class.
- Rebuild and look at every page again: the measure changes, so displays that fitted
  may not.

## arXiv

- arXiv wants the TeX source and compiles it itself. pdfLaTeX is the engine every
  arXiv setup supports; check arXiv's current TeX documentation before relying on
  XeLaTeX or LuaLaTeX and OpenType fonts. The preamble has a pdfLaTeX branch for this
  reason. That branch has not been compiled in this repository (only Tectonic is
  installed here), so compile it once with pdfLaTeX before uploading.
- Upload `paper.tex`, `preamble.tex`, the `.bbl` file if BibTeX was used, and any
  figure files. Do not upload the PDF alone.
- Read arXiv's own PDF before announcing it: fonts and breaks can differ from the local
  build.
- Choose the primary category by where the readers are (`math.PR` for probability,
  `math.CO` for combinatorics) and cross-list to the other.

## Front matter that journals and databases expect

- **MSC 2020 codes** in `\subjclass[2020]{Primary ...; Secondary ...}`. Look the codes
  up in the MSC 2020 list; do not guess. Examples in this area: 60C05 combinatorial
  probability, 60E15 inequalities and stochastic orderings, 05A20 combinatorial
  inequalities.
- **Keywords**: four to six, the terms someone would search for.
- **Addresses and emails** for every author, in the form each author uses.
- **Funding and acknowledgements** in `\thanks` or an unnumbered final section.
- **Date**: `\date{}` with the date of the version, so readers can tell versions apart.

## Bibliography

- For a short list, a hand-written `thebibliography` is fine and travels well; it is
  what most papers in this area do (`field.md`).
- For more than about twenty items use BibTeX with `amsalpha` (labels like `[KN12]`) or
  `amsplain` (numbers), taking entries from MathSciNet or zbMATH when possible and
  adding arXiv identifiers.
- Cite the published version when there is one, and say so if statement numbers are
  taken from the arXiv version.
