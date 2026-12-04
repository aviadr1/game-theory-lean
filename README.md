# game-theory-lean

Formalizing tabletop & combinatorial games, their symmetry groups, state-space combinatorics, and **100% kernel-verified winning strategies** in **Lean 4** (zero external dependencies, zero `sorry`, zero extra axioms).

Designed as a growing repository for learning Lean 4, game theory, algebra, and proof engineering — using [`ci-esta`](https://github.com/gigaverse-app/ci-esta) and [`dry-lint`](https://github.com/gigaverse-app/dry-lint) to keep CI fast and proofs DRY.

## Structure

- `GameTheory/` — Reusable game-theory foundations shared across games:
  - `FiniteGroup.lean` — Finite symmetry groups (`Square`, `D4`, `Z2`) with verified group & action axioms.
  - `TwoPlayerGame.lean` — Abstract `SymmetricGame`, `WinsIn k s`, Symmetry Invariance Theorem (`WinsIn.act`), and verified AND-OR proof-DAG certificate soundness (`winsIn_of_checkNode`).
- `Games/GobbletGobblers/` — Complete formalization of **Gobblet Gobblers**:
  - `Rules.lean` — Exact 3×3 rules, gobbling, sliding, and the uncover-opponent-win priority rule.
  - `Symmetry.lean` — `D4` equivariance, `D4 × Z2` color-swap commutation, 27 → 9 opening orbit theorem, and `|Aut(lines)| = 8` hypergraph automorphism theorem.
  - `Combinatorics.lean` — Exact Burnside's Lemma (`360,382,485` `D4`-orbits; `180,195,219` `D4 × Z2`-orbits).
  - `Strategy.lean` *(in progress)* — Kernel-verified proof that Player 1 wins in 13 plies opening `Large → Center`.
- Planned games: **Coup!** and more.
