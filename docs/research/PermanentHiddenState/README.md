# A signal-size threshold for uniform convergence of values in repeated games with a permanent hidden state

A paper, [`paper.pdf`](paper.pdf), built from [`paper.tex`](paper.tex).

## What it says

A state is drawn once and never announced. At each stage of a zero-sum game the two
players get private signals, independent over time given the state, whose law depends on
the state. Actions are public and do not influence the signals. Do the values `v_T` and
`v_λ` converge as the game gets long?

- **Three signals suffice, four do not** (Theorem 1.1). If one player has at most three
  signals, both converge to the same limit, uniformly over all private information the
  players may have at the start, for any finite number of states and any signal laws. If both
  players have at least four signals, there are *some* signal laws and *some* payoff, with
  four states, for which `v_T` does not converge uniformly. For many other laws with more
  signals it does.
- **Two states** (Theorem 1.2). Uniform convergence holds for all finite signals.
- **General theorem** (Theorem 1.3). Uniform convergence holds if each connected component of
  the "class graph" satisfies one of three conditions: at most two states; signal matrices of
  rank at most 3; common kernels and images with a loop group whose closure is amenable. All
  three are cases of Theorem 5.4.
- **The example** (Theorem 1.4). It does *not* show that the values diverge from any fixed
  start. The bad starts have uncountably many types, and this is necessary (Proposition 9.5).

**What stays open** (Section 10): convergence from each fixed finite start outside the three
conditions; whether uniform convergence can fail with three states; matrices of rank at least
4 without common kernels and images; signals that form a Markov chain given the state. The
paper does not settle the questions of Gensbittel and Renault or of Ziliotto that motivated it.

## Files

| File | Content |
| --- | --- |
| `paper.tex`, `preamble.tex` | source of the paper |
| `paper.pdf` | built from the source in the same commit |
| `check_paper.py` | exact rational checks of the matrices, constants, figures and algebraic identities; exact test of Lemma 7.2 over finite fields |

```bash
python3 check_paper.py            # a few seconds; ends with "all checks passed"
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
