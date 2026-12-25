# Convergence of values in repeated games with a permanent hidden state and private signals

A paper, [`paper.pdf`](paper.pdf), built from [`paper.tex`](paper.tex).

## What it says

A state is drawn once and never announced. At each stage of a zero-sum game the two
players get private signals, independent over time given the state, whose law depends on
the state. Actions are public and do not influence the signals. Do the values `v_T` and
`v_λ` converge as the game gets long?

- **Two states** (Theorem 1.1). Yes, for all finite signals, uniformly over all private
  information the players may have at the start.
- **Any finite number of states** (Theorem 1.2). The same holds if each connected component
  of the "class graph" satisfies one of four conditions: at most two states; one player has
  binary signals; common kernels and images with rank at most 3; common kernels and images
  with a loop group whose closure is amenable. All four are cases of Theorem 5.4.
- **Uniform convergence can fail** (Theorem 1.3). There is an explicit example with four
  states and four signals for each player. This does *not* show that the values diverge from
  any fixed start. The bad starts have uncountably many types, and this is necessary
  (Proposition 9.5).

**What stays open** (Section 10): convergence from each fixed finite start outside the four
conditions; singular signal matrices with three or more states and signals; signals that form
a Markov chain given the state. The paper does not settle the questions of Gensbittel and
Renault or of Ziliotto that motivated it.

## Files

| File | Content |
| --- | --- |
| `paper.tex`, `preamble.tex` | source of the paper |
| `paper.pdf` | built from the source in the same commit |
| `check_paper.py` | exact rational checks of the matrices, constants, figures and algebraic identities |

```bash
python3 check_paper.py            # under a second; ends with "all checks passed"
```

The checks are tests, not proofs. They do not touch the limit arguments.

Build the PDF with the `math-paper` skill:

```bash
python3 .claude/skills/math-paper/scripts/build.py docs/research/PermanentHiddenState/paper.tex
```

## Status

Draft. The proofs were found and written with substantial AI assistance, as the section
"Use of AI tools" says. No human expert has refereed them, and nothing in the paper has been
formalized in Lean.
