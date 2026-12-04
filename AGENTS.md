# AGENTS.md — Instructions for Coding & Proving Agents

This repository (`game-theory-lean`) is a community-driven arena of tabletop and combinatorial games formalized in **pure Lean 4 core**, plus math explainer videos and fast CI/tooling experiments.

Read this file before modifying code, opening a PR, or claiming a quest from [`QUESTS.md`](QUESTS.md).

---

## Non-Negotiable Rules

1. **Zero external Lean dependencies.** Do not add Mathlib or third-party Lake packages to `lakefile.toml` unless a maintainer explicitly approved a separate experiment. Pure Lean 4 core (`lean-toolchain`) keeps builds fast and accessible to anyone.
2. **Zero `sorry`, zero `native_decide`, zero extra axioms.** Every theorem must compile cleanly under `lake build` and depend only on standard Lean axioms (`propext`, `Quot.sound`, and `Classical.choice` only when non-constructive). Never use `Lean.ofReduceBool` or `Lean.trustCompiler`.
3. **Stay DRY (`dry-lint` runs on every PR).** Reuse shared abstractions in `GameTheory/`:
   - [`GameTheory/FiniteGroup.lean`](GameTheory/FiniteGroup.lean) — finite symmetry groups (`D4`, `Z2`, group actions)
   - [`GameTheory/TwoPlayerGame.lean`](GameTheory/TwoPlayerGame.lean) — `SymmetricGame`, `WinsIn`, `GameSymmetry`, `WinsIn.act`, `BinTree` tables, AND-OR / defense DAG checkers
   - [`GameTheory/ZeroSumGame.lean`](GameTheory/ZeroSumGame.lean) — finite zero-sum `MatrixGame`, exact rational `MixedStrat`, `nash_of_bounds`, `nash_value_unique`, `strictly_dominated_zero_weight`, `checkNash`
   If a second game needs a new general theorem (e.g. Sprague-Grundy nimbers, impartial games, strategy-stealing, `Finset`-like counting), put the reusable piece in `GameTheory/` instead of duplicating it under `Games/`.
4. **Preserve theorem statements when golfing.** When simplifying or compressing an existing proof (e.g. shrinking `Games/GobbletGobblers/Strategy.lean` or `LowerBound`), keep the public theorem name and type signature identical so downstream imports and axiom checks remain valid.
5. **Keep metrics & README visuals in sync.** After adding, removing, or golfing Lean files, run:
   ```bash
   node scripts/update_metrics.mjs
   ```
   Verify `--check` passes cleanly:
   ```bash
   node scripts/update_metrics.mjs --check
   ```

---

## Repository Map

```text
GameTheory/          # Reusable pure-Lean-4 frameworks (groups, perfect-info, zero-sum Nash)
Games/               # Individual games (Rules.lean, Symmetry.lean, Strategy.lean, Endgame.lean...)
scripts/             # Solver / certificate generators + update_metrics.mjs
assets/              # Auto-generated light/dark SVG visuals for README.md
docs/                # Interactive GitHub Pages homepage + deep game reference (docs/GAMES.md)
.github/workflows/   # CI (ci-esta + lake build + axiom gate) and dry-lint
```

---

## How to Complete Each Quest Type

### Adding a New Game (`Games/<PascalCaseName>/`)
- Create `Games/<Name>/Rules.lean` with clean, faithful rules and basic rule invariants.
- Add `import Games.<Name>.Rules` (and any strategy/endgame modules) to `Games.lean`.
- Wire the game into `GameTheory.SymmetricGame`, `GameTheory.MatrixGame`, or a new general framework module in `GameTheory/`.
- Add your top-level theorems to the `#print axioms` check in `.github/workflows/ci.yml`.
- Add a concise human-readable strategy summary to `docs/GAMES.md` and update `QUESTS.md` / `docs/data/quests.js`.

### Golfing & Simplifying Existing Proofs
- Measure baseline lines, certificate nodes, and build time before editing.
- Keep `lake build` fast (avoid blowups in kernel reduction time just to save 5 lines of syntax!).
- Report exact **before → after** metrics in the PR body.

### Creating Explainer Videos
- Follow [`VIDEOS.md`](VIDEOS.md). You can use **[`8bitgfx/drip`](https://github.com/8bitgfx/drip)** (`/drip:motion` or Drip Reel), Manim, Remotion, or HTML/Canvas frame-capture.
- Every mathematical claim in the script must match a real theorem in `Games/`. Cite the theorem name in the video or description.
- Do not commit giant raw `.mp4` binaries (> 5 MB) directly to git; host full videos on YouTube/Vimeo/GitHub Releases and commit the reproducible source/storyboard + a compact preview thumbnail or ≤ 5 MB clip.

### Proposing Tooling Improvements
- Target areas: [`ci-esta`](https://github.com/gigaverse-app/ci-esta) (caching, `ci-esta-lean compare`, `ci-esta-lean retry`), [`dry-lint`](https://github.com/gigaverse-app/dry-lint), [`selective-deps`](https://github.com/gigaverse-app/pytest-selective), Lean verification harnesses, or [`8bitgfx/drip`](https://github.com/8bitgfx/drip) video/design workflows.
- Include concrete motivation, measurable impact (seconds saved, bugs caught, or workflow unlocked), and a minimal working prototype or issue proposal.

---

## Verification Checklist Before Opening a PR

- [ ] `lake build` passes cleanly
- [ ] `#print axioms <main_theorems>` shows zero `sorryAx`, `ofReduceBool`, or `trustCompiler`
- [ ] `node scripts/update_metrics.mjs --check` passes
- [ ] New code avoids duplicating existing `GameTheory/` helpers (`dry-lint` clean)
- [ ] PR description states the Quest ID (if applicable) and declares any AI agent/model used
