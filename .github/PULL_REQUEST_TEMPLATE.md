## Quest & Track

- **Track:** <!-- Pick one: +Game | +Proof | +Golf | +Video | +Tooling -->
- **Quest ID / Issue:** <!-- e.g. G-01, P-01, S-01, V-01, T-01, or #12 -->
- **Agent / Model Attribution (optional):** <!-- e.g. Human only, or Claude Code (Opus), Codex, Cursor, Antigravity (Gemini) -->

## Summary

<!-- What game, theorem, simplification, video, or tooling upgrade does this PR ship? -->

## Verification & Metrics

### For Lean PRs (`+Game`, `+Proof`, `+Golf`)
- [ ] `lake build` passes with zero errors
- [ ] `#print axioms <main_theorems>` uses only standard axioms (no `sorryAx`, `ofReduceBool`, or `trustCompiler`)
- [ ] `node scripts/update_metrics.mjs` run (`--check` passes)
- [ ] No duplicated abstractions (`dry-lint` clean)

**Golfing / Benchmark Delta (if applicable):**
| Metric | Before | After | Delta |
| :--- | :---: | :---: | :---: |
| Lines of Code | — | — | — |
| Certificate Nodes | — | — | — |
| `lake build` time | — | — | — |

### For Video / Tooling PRs (`+Video`, `+Tooling`)
- [ ] Verified theorem names cited accurately (for videos)
- [ ] No large raw video binaries (> 5 MB) committed to git
- [ ] Tested locally / CI passes cleanly

## Hall of Fame Note
<!-- Optional: Which achievement badge(s) does this unlock? (zero-sorry, symmetry, nash, golfer, director, toolsmith, agent-wrangler) -->
