# Negative correlation in determinantal measures conditioned to meet a set

> **Superseded.** This note is now Section 6 of the paper in
> [`../StronglyRayleighGoldman`](../StronglyRayleighGoldman), which proves the
> inequality for any number of conditioning sets and every strongly Rayleigh
> measure. The note is kept for reference.

A short note, [`paper.pdf`](paper.pdf), built from [`paper.tex`](paper.tex).

## What it says

Take a determinantal measure on subsets `S` of a family of vectors and condition it
on `S` meeting a given set `R`. Two elements outside `R` stay negatively correlated,
and their covariance is minus a sum of two nonnegative terms. This theorem and the
formula are due to André Goldman
([arXiv:2005.12824](https://arxiv.org/abs/2005.12824), Theorem 1); his own proof
takes about a page.

The note gives another proof, by matrix identities, and it is the proof that was
formalized in Lean. It uses three facts:

- an identity for `2 × 2` determinants, `det(sU − tV) = (s − t)(s det U − t det V) + st det(U − V)`;
- the fact that `F₀⁻¹ − (F₀ + E)⁻¹` is positive semidefinite;
- the second-order expansion of `det(M + x aaᵀ + y bbᵀ)`.

In this form the two terms of the covariance are a square and a Gram determinant of
`F₀⁻¹ − F⁻¹` (Corollary 1.3 of the note).

**What is new is the proof, not the results.** The block form with a parameter `c`
(Theorem 1.4 of the note) also follows from Goldman's formula. The note does not
treat two or more conditioning sets; Goldman proves the case of two sets, and three
or more are open.

## Files

| File | Content |
| --- | --- |
| `paper.tex`, `preamble.tex` | source of the note |
| `paper.pdf` | built from the source in the same commit |
| `check_paper.py` | exact rational checks of every numbered statement, the figure and the examples |

```bash
python3 check_paper.py            # about a second
python3 check_paper.py --explore  # about a minute; the counts quoted in Section 6
```

Build the PDF with the `math-paper` skill:

```bash
python3 .claude/skills/math-paper/scripts/build.py docs/research/DeterminantalCutoff/paper.tex
```

## Formalization

The results are formalized in Lean 4 in
[`../IntervalUrns/DetAllDegJacobiDefect.lean`](../IntervalUrns/DetAllDegJacobiDefect.lean)
and
[`../IntervalUrns/DetAllDegApplications.lean`](../IntervalUrns/DetAllDegApplications.lean).
Appendix A of the note maps each numbered statement to its declaration and says
where the formal statement differs in form.

## Status

Draft. The note was written with substantial AI assistance, as its last section
says. The author list and the wording of that section are the author's decision.
