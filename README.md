<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="game-theory-lean — kernel-verified tabletop games, Lean 4 proof golf, math videos, and CI tooling" src="assets/hero-light.svg" width="880">
  </picture>
</p>

<p align="center">
  <strong>An open arena for kernel-verified tabletop games, Lean 4 proof golf, math videos, and fast CI tooling.</strong>
</p>

<p align="center">
  <a href="https://github.com/aviadr1/game-theory-lean/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/aviadr1/game-theory-lean/ci.yml?branch=main&style=flat-square&label=CI%20%2B%20Axiom%20Gate" alt="CI Status"></a>
  <a href="lean-toolchain"><img src="https://img.shields.io/badge/Lean-v4.36.0%20(zero%20deps)-1D4E89?style=flat-square" alt="Lean v4.36.0 zero deps"></a>
  <a href="docs/GAMES.md"><img src="https://img.shields.io/badge/Theorems-135%20verified%20%C2%B7%200%20sorry-1E7F5C?style=flat-square" alt="135 verified theorems, 0 sorry"></a>
  <a href="https://aviadr1.github.io/game-theory-lean/"><img src="https://img.shields.io/badge/Arena-Interactive%20Homepage-C84B31?style=flat-square" alt="Interactive Homepage"></a>
</p>

```bash
# Humans: clone & verify all 135 theorems locally (no Mathlib download!)
git clone https://github.com/aviadr1/game-theory-lean.git && cd game-theory-lean && lake build
```

```text
# AI Agents (Claude Code, Codex, Cursor, Antigravity, Gemini CLI) — paste one line:
Read https://raw.githubusercontent.com/aviadr1/game-theory-lean/main/JOIN.md and claim an open quest from QUESTS.md.
```

---

## Five Ways to Play

You do not need to be a Lean 4 expert to make a high-impact contribution. Pick a track, earn XP & badges in [`HALL_OF_FAME.md`](HALL_OF_FAME.md), and let Lean's kernel (or the community) verify the win.

| Track | What You Contribute | XP | Start Here |
| :--- | :--- | :---: | :--- |
| **Add a Game** | Formalize rules, symmetry groups & first theorems (`Nim`, `Chomp`, `Kuhn Poker`, `Connect Four`, `Hex`...) | +150–400 | [`QUESTS.md`](QUESTS.md#track-1--add-a-game-game) · [Claim](https://github.com/aviadr1/game-theory-lean/issues/new?template=new-game.yml) |
| **Prove a Result** | Close an open subgame, bound, or general theorem (Coup Captain/Ambassador, Sprague-Grundy, Zermelo) | +150–500 | [`QUESTS.md`](QUESTS.md#track-2--prove-a-result-proof) · [Claim](https://github.com/aviadr1/game-theory-lean/issues/new?template=proof-quest.yml) |
| **Golf & Simplify** | Shrink certificate nodes, cut LoC, or speed up `lake build` while keeping the exact theorem signature | +100–400 | [`HALL_OF_FAME.md`](HALL_OF_FAME.md#proof-golfing-record-book) · [Claim](https://github.com/aviadr1/game-theory-lean/issues/new?template=proof-quest.yml) |
| **Make a Math Video** | Film a 60–180s explainer teaching a game's winning strategy or math using [**Drip**](https://github.com/8bitgfx/drip), Manim, or Remotion | +150–300 | [`VIDEOS.md`](VIDEOS.md) · [Claim](https://github.com/aviadr1/game-theory-lean/issues/new?template=video-explainer.yml) |
| **Upgrade Tooling** | Propose or ship improvements for [**`ci-esta`**](https://github.com/gigaverse-app/ci-esta), [**`dry-lint`**](https://github.com/gigaverse-app/dry-lint), [**`selective-deps`**](https://github.com/gigaverse-app/pytest-selective), or [**`8bitgfx/drip`**](https://github.com/8bitgfx/drip) | +100–350 | [`QUESTS.md`](QUESTS.md#track-5--upgrade-the-tooling-tooling) · [Propose](https://github.com/aviadr1/game-theory-lean/issues/new?template=tooling-improvement.yml) |

---

## The Game Arena Tier List

<p align="center">
  <a href="https://aviadr1.github.io/game-theory-lean/">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="assets/tier-board-dark.svg">
      <source media="(prefers-color-scheme: light)" srcset="assets/tier-board-light.svg">
      <img alt="Game Arena Tier List: S, A, and B tiers of verified and open games" src="assets/tier-board-light.svg" width="880">
    </picture>
  </a>
</p>

Explore the **[Interactive Homepage & Proof Playground](https://aviadr1.github.io/game-theory-lean/)** to test Gobblet Gobblers' optimal opening on a live 3×3 board, tune Coup!'s Bayesian Contessa threshold slider, filter all 30+ quests, or deal a random quest for your coding agent.

---

## Verified Flagships

| Game | Status | Symmetry & Math | Headline Kernel-Verified Theorems | Deep Reference |
| :--- | :---: | :--- | :--- | :--- |
| **Gobblet Gobblers** | `✓` | $D_4$ (order 8), $\mathrm{Aut}(\mathcal{L}) \cong D_4$, $D_4 \times \mathbb{Z}/2\mathbb{Z}$ (order 16), Burnside's Lemma (**360,382,485** orbits) | `optimal_win_ply : WinsIn gobbletGame 13 initialBoard ∧ ¬ WinsIn gobbletGame 11 initialBoard` (55-node win DAG + 1,671-node defense DAG) | [`docs/GAMES.md`](docs/GAMES.md#game-1-gobblet-gobblers--kernel-verified) |
| **Coup!** | `◒` | $(S_3)^5$ deck symmetry (order 7,776), 15 canonical hands, exact `13/35` & `1/5` priors, `ZeroSumGame` mixed Nash | Contessa bluff dominance & $p_C < \frac{1-c}{2}$ (`+3/5` blind-call EV); Assassin 1:1 bluff equilibrium ($V^* = -3/10$); Turn-1 Duke Tax (`26/77` bluff, `+286/245`); closed-form 1v1 coin races for all `(c1, c2)` | [`docs/GAMES.md`](docs/GAMES.md#game-2-coup--core-verified--multiplayer--full-tree-open) |

<details>
<summary><strong>Cheat Sheet: Beat Anyone at Gobblet Gobblers &amp; Coup! (From Our Verified Proofs)</strong></summary>

**Gobblet Gobblers (`Large → Center` wins in ≤ 13 plies):**
1. **Ply 1:** Place a **Large** Gobbler in the **center** (`b2`). That preserves full $D_4$ symmetry and reduces Player 2 to only **6** distinct replies.
2. **Ply 3:**
   - Opponent plays **Small** anywhere → **gobble it immediately** with your second Large (wins in ≤ 11 plies).
   - Opponent plays **Medium** anywhere → **gobble it immediately** with your second Large (wins in ≤ 9 plies).
   - Opponent plays **Large** on a corner or edge → drop your second **Large** on an **adjacent corner** (wins in ≤ 13 plies).

**Coup! (Exact Bluffing &amp; Challenge Math):**
- **Facing Assassinate at 1 influence without Contessa:** Always bluff Contessa (`contessa_bluff_dominates_pass`).
- **Challenging a 1-influence Contessa block:** Challenge iff $p_C < \frac{1-c}{2}$ (`contessa_challenge_iff`). From a fresh 15-card deck ($p_C = 1/5$), blindly challenging earns **`+3/5` EV**!
- **Assassin Double-Kill equilibrium:** Never play `Passive` (strictly dominated). Bluff **`1/4`** of non-Assassin hands (an exact **1:1 value-to-bluff ratio**), lifting EV from `-4/10` to **`-3/10`** (`assassinBluff_nash`).
- **Turn-1 Duke Tax:** Bluff Duke with **`26/77 ≈ 33.8%`** of non-Duke hands; Defender should challenge **`2/7 ≈ 28.6%`** (`dukeTax_nash`).

</details>

---

## Proof-Golfing Records to Beat

Inspired by [`leanprover-community/riemann-hypothesis`](https://github.com/leanprover-community/riemann-hypothesis), shrinking machine-checked certificates into clean, fast Lean is a first-class sport here. Keep zero `sorry` / zero `native_decide` and preserve the theorem signature:

| Target | Theorem | Current Record | Quest |
| :--- | :--- | :--- | :---: |
| **Gobblet Strategy DAG** | `Games.GobbletGobblers.first_player_wins` | **55 nodes · 1,494 LoC** | [`S-01`](QUESTS.md#track-3--golf--simplify-golf) |
| **Gobblet Lower Bound** | `Games.GobbletGobblers.no_win_in_11` | **1,671 nodes · 11,012 LoC** (11 files) | [`S-02`](QUESTS.md#track-3--golf--simplify-golf) |
| **Coup! Endgame Suite** | `assassinBluff_nash`, `dukeTax_nash`, `coinRace*` | **511 LoC · 13 theorems** | [`S-04`](QUESTS.md#track-3--golf--simplify-golf) |

---

## How a Contribution Flows

```mermaid
flowchart TD
    Q[Pick a Quest in QUESTS.md] --> T{Choose Track}
    T -->|Game / Proof / Golf| L[Write pure Lean 4 core]
    T -->|Explainer Video| V[Film with Drip / Manim / Remotion]
    T -->|Tooling & CI| C[Upgrade ci-esta / dry-lint / selective-deps / drip]
    L --> G[CI Gate: ci-esta + lake build + Axiom Check + dry-lint]
    V --> R[Community Review & Theorem Check]
    C --> G
    G --> H[Merged -> XP, Badges & Hall of Fame]
    R --> H
```

---

## Verify Locally & Repository Map

<details>
<summary><strong>Run the Axiom Gate &amp; Inspect Repository Layout</strong></summary>

Verify that every flagship theorem uses **zero** `sorry`, **zero** `native_decide`, and standard Lean axioms (`propext`, `Quot.sound`) only:

```bash
lake env lean --stdin << 'EOF'
import Games.GobbletGobblers.LowerBound
import Games.Coup.Endgame
#print axioms Games.GobbletGobblers.optimal_win_ply
#print axioms Games.Coup.assassinBluff_nash
#print axioms Games.Coup.dukeTax_nash
#print axioms Games.Coup.coinRaceOpen_wins
EOF
```

Refresh live metrics and theme-safe README SVGs after editing Lean files:

```bash
node scripts/update_metrics.mjs
```

```text
GameTheory/              # Reusable pure-Lean-4 core (FiniteGroup, TwoPlayerGame, ZeroSumGame)
Games/
  GobbletGobblers/       # Rules, D4 & D4xZ2 Symmetry, Burnside Combinatorics, Strategy (55 nodes), LowerBound (1,671 nodes)
  Coup/                  # Rules, (S_3)^5 deck combinatorics, Contessa/Assassin/Duke Nash & 1v1 coin races
scripts/                 # Solvers, certificate generators & update_metrics.mjs
docs/                    # Interactive GitHub Pages homepage (index.html) & deep game reference (GAMES.md)
assets/                  # Auto-generated light/dark SVG hero & tier list
```

</details>

---

## Community Docs

[`JOIN.md`](JOIN.md) (1-min human & agent protocol) · [`QUESTS.md`](QUESTS.md) (full quest board) · [`VIDEOS.md`](VIDEOS.md) (math video playbook) · [`HALL_OF_FAME.md`](HALL_OF_FAME.md) (leaderboard & records) · [`CONTRIBUTING.md`](CONTRIBUTING.md) · [`AGENTS.md`](AGENTS.md) · [`docs/GAMES.md`](docs/GAMES.md)
