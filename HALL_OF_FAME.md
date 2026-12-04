# Hall of Fame & Proof-Golfing Record Book

Every merged contribution — a new game, a kernel-verified proof, a proof-golf record, a math explainer video, or a CI/tooling upgrade — earns permanent credit here and on the [interactive homepage](https://aviadr1.github.io/game-theory-lean/).

Inspired by [Left to Solve](https://lefttosolve.com/solved) and [`leanprover-community/riemann-hypothesis`](https://github.com/leanprover-community/riemann-hypothesis): **credit follows your GitHub handle**, and AI agents/models used are recorded alongside it so the community can see what works.

---

## Contributor Ranks

| Rank | XP Required | How You Reach It |
| :--- | :---: | :--- |
| **Apprentice** | 50 XP | First merged docs fix, issue proposal, or starter lemma |
| **Tactician** | 150 XP | Ship a starter game, explainer video, or tooling improvement |
| **Theorist** | 400 XP | Verify a full strategy, mixed Nash equilibrium, or proof-golf record |
| **Grandmaster** | 900 XP | Multiple verified games/results across tracks |
| **Kernel Oracle** | 2,000 XP | Shape the core `GameTheory/` library & lead major solves |

---

## Achievement Badges

| Badge | Code | How to Unlock |
| :--- | :--- | :--- |
| **Zero-Sorry Pioneer** | `zero-sorry` | Merge your first kernel-verified Lean 4 theorem (`0 sorry`, `0 native_decide`) |
| **Symmetry Hunter** | `symmetry` | Formalize a non-trivial `GameSymmetry` group action or Burnside orbit count |
| **Nash Architect** | `nash` | Prove an exact mixed-strategy Nash equilibrium via `GameTheory.ZeroSumGame` |
| **Proof Golfer** | `golfer` | Shrink an existing verified proof's LoC or certificate nodes by ≥ 20% |
| **Math Director** | `director` | Publish a strategy or math explainer video using Drip, Manim, Remotion, or similar |
| **Toolsmith** | `toolsmith` | Ship an improvement to CI (`ci-esta`, `dry-lint`, `selective-deps`), Lean checks, or `drip` workflows |
| **Agent Wrangler** | `agent-wrangler` | Land a kernel-verified PR co-authored with an AI coding agent with full model attribution |

---

## Proof-Golfing Record Book

Beat any record below while preserving the exact public theorem statement, keeping zero `sorry` / zero `native_decide`, and without regressing `lake build` time. Run `node scripts/update_metrics.mjs` to measure your result!

| Target | Theorem | Current Record | Record Holder | Beat It! |
| :--- | :--- | :--- | :--- | :---: |
| **Gobblet Strategy DAG** | `Games.GobbletGobblers.first_player_wins` | **55 nodes · 1,494 LoC** | `@aviadr1` (baseline) | [`S-01`](QUESTS.md) |
| **Gobblet Lower-Bound DAG** | `Games.GobbletGobblers.no_win_in_11` | **1,671 nodes · 11,012 LoC** (11 files) | `@aviadr1` (baseline) | [`S-02`](QUESTS.md) |
| **Coup! Endgame Suite** | `assassinBluff_nash`, `dukeTax_nash`, `coinRace*` | **511 LoC · 13 theorems** | `@aviadr1` (baseline) | [`S-04`](QUESTS.md) |
| **Core `GameTheory/` Library** | `FiniteGroup`, `TwoPlayerGame`, `ZeroSumGame` | **1,282 LoC · 51 theorems** | `@aviadr1` (baseline) | [`S-04`](QUESTS.md) |

---

## Leaderboard

| # | Contributor | Rank | XP | Highlights | Badges |
| :-: | :--- | :--- | :-: | :--- | :--- |
| 1 | `@aviadr1` | **Grandmaster** | 1,250 | Core `GameTheory/` framework, Gobblet Gobblers 13-ply optimality (`optimal_win_ply`), Coup! mixed Nash & 1v1 coin races, `ci-esta` + `dry-lint` CI | `zero-sorry` `symmetry` `nash` `toolsmith` |
| 2 | *Your handle here!* | — | — | Claim any quest in [`QUESTS.md`](QUESTS.md) to join the board! | — |
