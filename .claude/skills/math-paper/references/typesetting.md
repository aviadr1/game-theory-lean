# Typesetting conventions

What the preamble in `assets/preamble.tex` sets up, and the source-level habits that
make its output look right. Each rule has its reason; when a rule and readability
disagree, readability wins.

## Contents

1. The page
2. Fonts
3. Displays
4. Symbols and spacing
5. Theorems, proofs, steps
6. References and citations
7. Lists and tables
8. Figures
9. Overfull lines and page breaks
10. Before posting

## 1. The page

- **Measure.** About 70 to 80 characters a line. The preamble sets a 5.5 in text block
  at 11 pt. Wider blocks make the eye lose its line; that, more than the font, is why
  a default full-width page looks grey.
- **Leading.** `\linespread{1.06}` gives lines with subscripts and superscripts room.
- **Headings.** Left-aligned bold for sections and subsections, both displayed. A
  run-in subsection heading (the `amsart` default) is easy to miss when scanning.
- **Paragraphs.** Indented, no space between. Use `\medskip` only to separate parts of
  a proof.

## 2. Fonts

One family for text and mathematics. The preamble uses STIX Two (Times-like, designed
for mathematics, full symbol coverage) on XeTeX, LuaTeX and Tectonic, and the close
match `newtx` on pdfLaTeX. Sound alternatives, if the authors prefer another look:

| Look | XeTeX / LuaTeX / Tectonic | pdfLaTeX |
| --- | --- | --- |
| Classic TeX | New Computer Modern (`NewCM10-Book.otf`, `NewCMMath-Book.otf`) | `lmodern` |
| Times-like (default here) | STIX Two | `newtxtext`, `newtxmath` |
| Palatino-like | TeX Gyre Pagella, Pagella Math | `newpxtext`, `newpxmath` |
| Libertine | Libertinus Serif, Libertinus Math | `libertinus`, `libertinust1math` |

Do not mix a text face with Computer Modern mathematics: the letters in formulas then
differ from the same letters in the text.

## 3. Displays

- Display a formula when it is referred to later, when it is the point of the
  paragraph, when it contains a fraction, a sum or a product with limits, or when it is
  longer than about a third of a line. Leave the rest inline.
- `\[ ... \]` for one unnumbered formula; `equation` when it is cited; `align` for a
  chain or several aligned relations; `multline` for one formula too long for a line.
  Never `$$ ... $$` or `eqnarray`.
- Number only what is cited. `\eqref{eq:name}` gives the parentheses.
- Break a long display before a relation or a binary operation, and align on the
  relation:

  ```latex
  \begin{align*}
    \mu_w(\sigma)\,\mu_w(\tau)
      &= \pi(\varepsilon) \prod_{z} w_z\bigl(h_z+d^+(z)\bigr)\,w_z\bigl(h_z+d^-(z)\bigr) \\
      &= \pi(\varepsilon) \sum_{\lambda\in\Lambda} \delta(\lambda)\,
         \mathbf{1}\bigl\{d^\pm(z)\ge\lambda_z \text{ for all } z\bigr\}.
  \end{align*}
  ```

- Displays are part of the sentence: end them with the comma or full stop the sentence
  needs, preceded by a thin space only if the formula ends in something tall.
- Side conditions go in the display after `\qquad`, in text:
  `\qquad\text{for all } 0\le i\le j.`
- Leave no blank line before a display (it adds a paragraph break and too much space).

## 4. Symbols and spacing

- Delimiters: size by hand with `\bigl( ... \bigr)`, `\Bigl[ ... \Bigr]`. `\left` and
  `\right` choose sizes that are often too big and add unwanted space, and should not
  appear in inline formulas at all.
- Operators are upright: declare `\DeclareMathOperator{\Cov}{Cov}` or
  `\operatorname{Var}`; never type `Cov` as three italic letters.
- Probability: `\mathbb{P}` and `\mathbb{E}`, conditioning bar as `\mid` (or
  `\,\big|\,` when the arguments are tall), indicator as `\mathbf{1}`.
- Functions: `f\colon X\to Y`. Definitions: `\coloneqq` or the words "we put".
- Sets: `\{x : x>0\}` with `:` or `\mid`, consistently.
- Ellipses: `\dots` (LaTeX picks the height), never three typed dots.
- Choose `\varepsilon` or `\epsilon`, `\varphi` or `\phi`, and use one throughout.
- A thin space `\,` between factors that would otherwise read as one symbol, and before
  differentials. No manual space elsewhere.
- Words inside formulas go in `\text{...}`.
- Text in subscripts is upright: `x_{\text{max}}`.

## 5. Theorems, proofs, steps

- One counter for all numbered statements, reset per section (Theorem 1.2,
  Definition 1.3, Theorem 1.4): the reader finds 3.7 by turning pages forward from 3.5.
- Statements in italic; definitions and examples upright; remarks upright with an
  italic head.
- Optional names: `\begin{theorem}[Two-urn inequality]`.
- `\step{Reduction to two urns.}` starts a labelled step inside a proof; the counter
  resets in each proof, and a proof nested inside a step keeps its own count.
- `\begin{claim} ... \end{claim}` followed by `\begin{proof}[Proof of the claim]` for
  an intermediate statement that is used only inside the proof.
- `\defn{admissible}` marks a term at the place where it is defined, in italic and in
  the link colour. Use it once per term, at the definition and nowhere else; ordinary
  emphasis stays `\emph`.
- A proof that is not directly below its statement gets its own subsection headed
  "Proof of Theorem 1.4" and opens with `\begin{proof}[Proof of Theorem~\ref{...}]`.
  Do not end a proof with `\qed` typed by hand.
- A proof that ends in a display puts `\qedhere` at the end of the display, so the
  square is not stranded on a line of its own.
- `\begin{proof}[Proof of \cref{thm:main}]` when the proof is not directly below its
  statement.

## 6. References and citations

- Label by kind: `thm:`, `lem:`, `prop:`, `cor:`, `def:`, `rem:`, `eq:`, `sec:`,
  `fig:`, `tab:`.
- In new text use `\cref{thm:main}`, which supplies the word and keeps it attached. In
  existing text `Theorem~\ref{thm:main}` with the tie is equally correct; do not mix
  styles within a paper without converting all of it.
- Cite with a tie and a precise location: `Kahn and Neiman~\cite[Lemma~8]{KN12}`.
- Bibliography: authors as initials and surname, title in italic, journal, **volume**
  (year), pages; add the arXiv number for preprints and a DOI when there is one. Say in
  the entry if you cite a preprint's numbering and not the journal's.
- Alphabetic labels (`[KN12]`) are usual in combinatorics, numeric in most probability
  journals; follow the venue.

## 7. Lists and tables

- `enumerate` with `(i)`, `(ii)` for conditions (the preamble's default), `(a)`, `(b)`
  for parts of a statement: `\begin{enumerate}[label=\textup{(\alph*)}]`.
- A list item is a sentence or a clause, not a paragraph. Three paragraphs in a list
  should be three paragraphs.
- Tables with `booktabs`: `\toprule`, `\midrule`, `\bottomrule`, no vertical rules,
  text columns left-aligned, numbers right-aligned or aligned on the decimal point.
  Long identifier tables go in an appendix, in `\small`.

## 8. Figures

- TikZ, so that labels use the document's fonts and sizes. The preamble sets line width
  0.6 pt, small labels, arrow tips, and three colours: `ink` for the ordinary object,
  `accent` for the one thing to look at, `quiet` for context. Add a style to
  `\tikzset` when a shape recurs; do not restyle node by node.
- Width at most the text block; most diagrams look best at 60 to 80 percent of it.
- Place with `[ht]`, right after the paragraph that first mentions the figure.
- Caption below, in sentences, readable without the text. Refer to every figure from
  the text.
- Colour must not carry meaning alone: also vary shape, weight or dash pattern, since
  many readers print in grey.
- A commutative diagram or a diagram of implications is a figure too; `tikz-cd` or
  `positioning` nodes with labelled arrows read better than a displayed chain of
  `\Rightarrow`.
- The preamble has styles for the recurring kinds: `urn` and `ball` for the model,
  `\cellrow` for rows of 0/1 cells, `fact`, `quoted` and `gives` for a diagram of which
  result gives which. `figures.md` shows each in use.

## 9. Overfull lines and page breaks

`scripts/build.py` lists every line more than 1 pt too wide. Repairs, in order of
preference:

1. Reword the sentence so that the long formula or identifier falls mid-line, or
   display it.
2. Break a display with `align` or `multline`.
3. For a long identifier in typewriter type, use `\path{...}` or `\nolinkurl{...}`
   (they allow breaks at dots and underscores), or move it to a table.
4. A citation with a location, `\cite[Proposition~2.2]{BH20}`, cannot break. If it
   sticks out at the end of a sentence, start the sentence with it: "By
   `\cite[Proposition~2.2]{BH20}`, every ...".
5. Add a discretionary hyphen `\-` in a word TeX cannot hyphenate.

Not acceptable: `\sloppy`, `\resizebox` on mathematics, `\small` for one formula,
negative `\hspace`. They remove the warning and leave the defect.

Page breaks: a heading must not be the last line of a page, a displayed formula should
not be the first, and a theorem statement should not be split if a small rewording
avoids it. Fix these last, after the text is final, with `\pagebreak[2]` or by moving a
figure; never with `\vspace`.

## 10. Before posting

- `build.py` reports nothing; `lint.py` has been read and what remains is deliberate.
- Every page image has been looked at.
- PDF metadata (title, authors) is set; links are coloured, not boxed.
- The source compiles from a clean checkout with the files that will be uploaded.
- For arXiv: upload the source with `preamble.tex` and any figures, not the PDF; see
  `venues.md`.
