# Figures for a result paper

Which figures to draw, how to draw each kind in TikZ with the styles of
`assets/preamble.tex`, and how to check them. `typesetting.md` has the general rules
(placement, width, captions, colour).

## Contents

1. Which figures a paper needs
2. The model
3. An encoding or a comparison of configurations
4. A small instance of a bijection
5. The structure of the proofs
6. Checking a figure

## 1. Which figures a paper needs

Go through the paper and list every place where the text asks the reader to imagine a
configuration. Four kinds repay drawing in almost every paper:

| Figure | Where | What it replaces |
| --- | --- | --- |
| the model, with one small instance | first page or two, before the main theorem | the paragraph of notation the reader would otherwise decode |
| the encoding or construction the proof turns on | the proof outline | "represent each count by its `$m$` indicators ..." |
| a small instance of each bijection or correspondence | beside the step that uses it | the reader working an example on paper |
| which result gives which | end of the outline | a displayed chain of `\Rightarrow`, or nothing |

A figure must show an instance with actual numbers, small enough to check by eye and
large enough that nothing is degenerate (three urns, not two; five or six balls, not
two). Use the same instance in several figures when it fits: the reader then learns it
once.

Do not draw: a plot of a function everyone knows, a diagram with one box, or a picture
that repeats a displayed formula.

## 2. The model

Objects are drawn with `urn` and `ball`; the one object the text is talking about is
in `accent`; context is in `quiet`. Put the values of the paper's variables under the
picture, so that the figure doubles as an example of the notation.

```latex
\begin{tikzpicture}[x=1.5cm, y=1cm]
  \foreach \j/\k in {1/2, 2/0, 3/3} {
    \node[urn] (u\j) at (\j, 0) {};
    \node[below=2pt of u\j] {$B_{\j}=\k$};
    \ifnum\k>0
      \foreach \t in {1,...,\k} { \node[ball] at ($(u\j.south)+(0, 0.22*\t)$) {}; }
    \fi
  }
  \node[ball, fill=accent] (new) at (2, 1.5) {};
  \foreach \j in {1,2,3} { \draw[->, quiet] (new) -- (u\j.north); }
  \node[right=4pt of new] {ball $e$, with its own law $p_{e,\cdot}$};
\end{tikzpicture}
```

Label arrows one by one, with `node[above left]` or `node[right]`, when each needs its
own label; `sloped` labels on steep arrows are hard to read.

## 3. An encoding or a comparison of configurations

Rows of cells show a 0/1 encoding; two panels side by side show two encodings of the
same data, or the same encoding of two configurations. `\cellrow{y}{n}{list}` draws a
row of `n` cells at height `y` and fills the listed ones. Label rows on one side and
values on the other, and frame the row under discussion in `accent`.

```latex
\begin{tikzpicture}
  \begin{scope}
    \node[anchor=west] at (0.3, 1.75) {(a) thresholds $\mathbf 1\{B_j>t\}$};
    \cellrow{0.84}{6}{1,2,3}  \cellrow{0.42}{6}{1}  \cellrow{0}{6}{1,2}
    \foreach \j/\y in {1/0.84, 2/0.42, 3/0} { \node[anchor=east] at (0.36, \y+0.17) {urn $\j$}; }
  \end{scope}
  \begin{scope}[xshift=7.2cm]
    \node[anchor=west] at (0.3, 1.75) {(b) slots};
    \cellrow{0.84}{6}{2,4,5}  \cellrow{0.42}{6}{3}  \cellrow{0}{6}{1,6}
    \draw[accent, line width=1pt] (0.36, 0.78) rectangle (2.92, 1.24);
  \end{scope}
\end{tikzpicture}
```

Panels are labelled (a), (b) inside the picture and cited as `Figure~\ref{fig:x}(a)`;
this needs no package.

## 4. A small instance of a bijection

Put the two sides next to each other: a small table for the data and a drawing for the
structure it is mapped to. Label every element of the drawing with the name it has in
the table, so the reader can trace each one.

```latex
\begin{tikzpicture}
  \node[anchor=west, inner sep=0pt] at (0, 0.55) {%
    \begin{tabular}{@{}r@{\quad}ccc@{}}
      ball $e$ & $1$ & $2$ & $3$\\ \midrule
      $\sigma(e)$ & $1$ & $2$ & $1$\\
      $\tau(e)$ & $2$ & $1$ & $3$
    \end{tabular}};
  \begin{scope}[xshift=6cm]
    \node[circle, draw, inner sep=2.5pt] (v1) at (0, 1.5) {$1$};
    \node[circle, draw, inner sep=2.5pt] (v2) at (3.2, 1.5) {$2$};
    \node[circle, draw, inner sep=2.5pt] (v3) at (1.6, -0.6) {$3$};
    \draw[->, ink] (v1) to[bend left=18] node[above, text=black] {\footnotesize$e=1$} (v2);
    \draw[->, ink] (v2) to[bend left=18] node[below, text=black] {\footnotesize$e=2$} (v1);
    \draw[->, ink] (v1) -- node[left, text=black] {\footnotesize$e=3$} (v3);
  \end{scope}
\end{tikzpicture}
```

Include one element that the map treats specially (a fixed point, a loop, an element
outside the domain) and say in the caption what happens to it.

## 5. The structure of the proofs

A paper in which several results feed one another should show the dependencies once,
at the end of the outline. Use `fact` for a result of the paper, `quoted` (dashed) for
a result taken from the literature, and `gives` for "is used to prove". Give the main
theorem a heavier frame. A second, alternative route is a dashed arrow.

```latex
\begin{tikzpicture}[x=1cm, y=1cm]
  \node[quoted] (kn) at (0, 0)      {Lemma~\ref{lem:KN}\\ orientations \cite{KN12}};
  \node[fact]   (lay) at (4.5, 0)   {Lemma~\ref{lem:layers}\\ layers of a tilt};
  \node[fact]   (rr) at (2.25, -1.75) {Theorem~\ref{thm:rr2}\\ two-urn inequality};
  \node[fact, line width=1pt] (na) at (2.25, -3.5) {Theorem~\ref{thm:main}\\ negative association};
  \draw[gives] (kn) -- (rr);
  \draw[gives] (lay) -- (rr);
  \draw[gives] (rr) -- (na);
\end{tikzpicture}
```

- Place nodes on a grid by coordinates; rows about 1.75 cm apart, columns 4.5 to 5 cm.
- Each box: the number of the result on the first line, three or four words on the
  second. Break lines with `\\`; a box that wraps by itself hyphenates words.
- Put at most ten boxes in the diagram. Auxiliary lemmas go in a `\scriptsize` third
  line of the box of the result they serve, or are left out.
- Every arrow must be true: the proof of the head cites the tail. Check each arrow
  against the text, and check that no dependency the text relies on is missing.

For commutative diagrams of maps, use `tikz-cd` in the paper itself (add
`\usepackage{tikz-cd}` after the preamble); it is the one extra diagram package this
field uses.

## 6. Checking a figure

A figure is a statement, and a wrong one misleads more than a wrong sentence.

- **Compute every number in it.** If the figure says `$B(\sigma)=(2,2,1)$`, count the
  balls in the table. If the paper has a check script, compute the instance there.
- **Read the caption as a claim.** "Smaller" when the theorem says "at most" is an
  error. Captions use the same inequalities, weak or strict, as the statements.
- **Render it and look at it at full size**, not only in a contact sheet:
  `pages.py paper.pdf out <page>`. Look for hyphenated words in boxes, labels that
  touch lines, arrows that cross a box, and anything in the margin.
- **Read it in grey.** Colour is an aid; filled against empty, solid against dashed,
  and thick against thin must already carry the meaning.
- **Find its first mention.** The figure should appear on the page where the text
  first refers to it, or the next one. Every figure is cited at least once.
