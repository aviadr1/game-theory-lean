# Contributing to `game-theory-lean`

This project is built to be **genuinely fun to participate in** — whether you want to formalize a classic board game in Lean 4, golf an existing proof down to half its size, produce a visual math explainer video, or sharpen our CI and creative tooling.

Humans and AI coding agents (Claude Code, Codex, Cursor, Antigravity, Gemini CLI) are equally welcome. See [`JOIN.md`](JOIN.md) for the 1-minute onboarding protocol and [`AGENTS.md`](AGENTS.md) for coding-agent rules.

---

## 5 Ways to Participate

### 1. Add a Game (`+150–400 XP`)
Bring your favorite tabletop, card, or combinatorial game into `Games/<GameName>/`!
- **Minimal viable PR:** Faithful `Rules.lean` + basic invariants + at least one verified symmetry or strategic theorem.
- **Reuse `GameTheory/`:** Wire deterministic games into `GameTheory.SymmetricGame` (`WinsIn`) and bluffing/matrix games into `GameTheory.MatrixGame` (`MixedStrat`, `checkNash`).
- **Great starters:** Nim & Bouton's XOR theorem (`G-01`), Chomp strategy-stealing (`G-02`), Kuhn Poker (`G-03`), Liar's Dice (`G-04`).

### 2. Prove a Result (`+150–500 XP`)
Pick an open theorem on an existing game or add a general game-theory theorem to `GameTheory/`:
- Coup! Captain Steal / Ambassador mixed Nash (`P-01`), Turn-1 Foreign Aid (`P-02`), 2-influence endgames (`P-05`).
- General `GameTheory/` theorems: Sprague-Grundy (`P-03`), Zermelo determinacy (`P-04`).

### 3. Golf & Simplify Existing Proofs (`+100–400 XP`)
Inspired by [`leanprover-community/riemann-hypothesis`](https://github.com/leanprover-community/riemann-hypothesis) — turning giant computer-generated certificates into short, readable, fast-compiling Lean is an art form!
- Beat the **55-node / 1,494 LoC** Gobblet Gobblers strategy (`S-01`) or compress the **1,671-node / 11,012 LoC** lower bound (`S-02`).
- Keep the exact public theorem signature and confirm `lake build` does not slow down.
- Report exact **before → after** numbers in your PR to claim a spot in [`HALL_OF_FAME.md`](HALL_OF_FAME.md).

### 4. Create Strategy & Math Explainer Videos (`+150–300 XP`)
Zero Lean experience required! Turn a verified proof into a 60–180s video teaching the winning strategy or the underlying math ($D_4$ symmetries, Burnside's Lemma, Bayes' rule, mixed Nash equilibria).
- Use **[`8bitgfx/drip`](https://github.com/8bitgfx/drip)** (`/drip:motion`, Drip Reel), Manim, Remotion, or any tool you enjoy.
- See [`VIDEOS.md`](VIDEOS.md) for ready-to-film episode briefs and submission guidelines.

### 5. Propose & Build Tooling Improvements (`+100–350 XP`)
We treat this repo as a live playground for faster, smarter verification and content tooling:
- **[`ci-esta`](https://github.com/gigaverse-app/ci-esta):** Lean build caching, `ci-esta-lean compare` (certifying theorem signatures across refactors), `ci-esta-lean retry` (targeted module retries).
- **[`dry-lint`](https://github.com/gigaverse-app/dry-lint):** Tuning `.dry-lint.toml` or proposing Lean-aware duplicate-proof detection.
- **[`selective-deps`](https://github.com/gigaverse-app/pytest-selective):** Declarative file dependency manifests so docs/video-only PRs skip heavy Lean builds safely.
- **[`8bitgfx/drip`](https://github.com/8bitgfx/drip):** Motion presets, `/drip:adapt` math-explainer packs, or workflow improvements for filming game-board math videos.

Even a sharp, well-scoped proposal issue with concrete benchmarks or prototypes counts!

---

## Quality Bar (Fast & Clear)

1. **Pure Lean 4 core:** Zero external Lean dependencies (`lakefile.toml`).
2. **Kernel-checked truth:** Zero `sorry`, zero `native_decide`, zero extra axioms (`#print axioms` passes CI).
3. **DRY modules:** General abstractions belong in `GameTheory/`, not copy-pasted across `Games/` (`dry-lint` checks PRs).
4. **Fresh metrics:** Run `node scripts/update_metrics.mjs` if you changed Lean files so `docs/data/metrics.json` and the README SVGs stay accurate.
5. **Honest attribution:** Declare any AI coding agent and model used in your PR description — credit belongs to you, and transparency helps everyone learn.

---

## Need Inspiration?
- Browse [`QUESTS.md`](QUESTS.md) or the [interactive homepage](https://aviadr1.github.io/game-theory-lean/)
- Open an issue with one of the 4 structured quest forms: **New Game**, **Proof / Golf**, **Explainer Video**, or **Tooling Improvement**
