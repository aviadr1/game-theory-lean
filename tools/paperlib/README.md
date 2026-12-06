# Optional PaperLib Research Tier (`tools/paperlib`)

This directory is an isolated, opt-in Lean 4 project layered on top of:

- the core `game-theory-lean` library (`../..`), and
- Google DeepMind's [`PaperLib`](https://github.com/google-deepmind/formal-papers) (`v4.36.0`, Apache-2.0), which transitively provides `Mathlib`, `TauCeti`, `cslib`, and `cslib-frontier`.

It is kept completely separate from both the zero-dependency core (`Verify.lean`) and `tools/mathlib/` so PRs that do not use `PaperLib` pay zero download, cache, or CI cost.

## Usage

From `tools/paperlib/`:

```bash
lake exe PaperLib/cache get   # fetch prebuilt Mathlib, TauCeti, and PaperLib caches
python3 verify.py             # build all PaperLibResearch modules and run kernel replay + axiom audit
```

## Policy & Safety Rules

1. **Zero custom axioms (including PaperLib `@[megatheorem]`s):** `verify.py` runs the repository's standard `scripts/audit-proofs.lean` kernel replay and axiom check, allowing only `propext`, `Classical.choice`, and `Quot.sound`. Any theorem that transitively depends on a PaperLib `@[megatheorem]` axiom fails verification automatically.
2. **Never leak `PaperLib` into statements or `tools/mathlib`:** Catalog problem statements (`Problems/`, `tools/mathlib/MathlibProblems/`) and `docs/research/**/*.lean` companions must **not** import `PaperLib`. Place `PaperLib`-backed proofs and experiments under `tools/paperlib/PaperLibResearch/`.
3. **Verify definitions carefully:** Per DeepMind's `formal-papers` README ("Expect Mistakes"), `PaperLib` is AI-generated and less curated than `Mathlib`; inspect imported definitions and theorem statements before relying on them in claims.
