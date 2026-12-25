# Negative dependence under block constraints

A paper, [`paper.pdf`](paper.pdf), built from [`paper.tex`](paper.tex).

## What it says

Let `S` be a random subset of a finite set with a strongly Rayleigh law, for example a
uniform spanning tree. Condition on how many elements `S` has in each of several disjoint
blocks. The paper asks which negative dependence survives outside the blocks.

- **Upper bounds (Theorem 1.1).** Given `|S ∩ F_k| ≤ h_k` for all `k`, the elements outside
  the blocks are conditionally negatively associated. The same holds for lower bounds. The
  part on upper bounds is verified in Lean.
- **Consequences (Corollary 4.1).** The law outside has the stochastic covering property,
  and Lipschitz functions of it are concentrated.
- **Two log-concave weights (Theorem 5.1).** Two elements are negatively correlated if the
  law is homogeneous and two weighted blocks contain all other elements.
- **One block not empty, one block not full (Theorem 6.1).** Two elements outside are
  negatively correlated.
- **Two small examples.** A law on four elements is conditionally negatively associated
  under all external fields and has no stochastic covering (Theorem 4.4). A law on five
  elements shows that Gårding polynomials do not suffice for lower bounds (Proposition 6.5).
- **Nested blocks (Theorem 7.3).** Negative association is reduced to negative correlation
  of two elements outside. Whether that holds is open.
- **Forests in complete bipartite graphs (Theorem 8.1).** The forest polynomial of `K_{3,m}`
  is Gårding, a partial answer to Problem 14.17 of Fang and Ma. With an example of Siyuan Li
  it follows that the pivot property can fail for Gårding polynomials (Corollary 8.5).

## Credit

The key step for upper bounds also follows from Fang and Ma,
[arXiv:2604.27755](https://arxiv.org/abs/2604.27755), Theorem 7.2 and Example 13.4. With the
reduction in
[TwoIndicatorReduction.md](https://github.com/aviadr1/open-math-agents/blob/853e2d11745658f3ee821bf37ba67f3b4df78060/research/strongly-rayleigh-sequential-truncation-monotonicity/TwoIndicatorReduction.md)
this gives the full statement on paper. We give a different, direct proof of the key step and
a complete Lean proof. We have not found the full statement stated in the literature. Section
1.5 of the paper credits the other sources, among them Pemantle's theorem for nested blocks
and product measures.

The event in Section 8, its covariances and the thresholds `m = 11` and `m = 20` are due to
Siyuan Li ([note](https://github.com/SatoriYoukai/feder-mihail-uniform-forests)). The paper
adds that the polynomials are Gårding.

## Files

| File | Content |
| --- | --- |
| `paper.tex`, `preamble.tex` | source of the paper |
| `paper.pdf` | built from this source |
| `check_paper.py` | exact rational checks of the examples and of the inequalities on random small laws |

```bash
python3 check_paper.py            # a few seconds; ends with "all checks passed"
```

The checks are tests, not proofs. Build the PDF with the `math-paper` skill:

```bash
python3 .claude/skills/math-paper/scripts/build.py docs/research/BlockCaps/paper.tex
```

## Formalization

Table 1 of the paper says for each main result whether it has a Lean proof or a paper proof
only. Appendix A names the declarations and says where the formal statements differ. They
are in [`../SequentialTruncation`](../SequentialTruncation) and
[`../IntervalUrns`](../IntervalUrns).

## Status

Draft, written with substantial AI assistance, as the section "Use of AI tools" says. No
mathematician has refereed it. The results marked "paper" in Table 1 are not formalized.
