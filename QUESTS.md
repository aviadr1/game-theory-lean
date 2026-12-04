# Quest Board & Game Tier List

Pick a quest, claim it in an issue (or just open a PR), and earn XP, badges, and a permanent spot in [`HALL_OF_FAME.md`](HALL_OF_FAME.md).

**Status legend** (inspired by [`evand/open-math-problems`](https://github.com/evand/open-math-problems)):
- `✓` **Kernel-Verified** — headline result proved in Lean 4 with zero `sorry` and standard axioms only
- `◒` **Partially Solved** — core rules & theorems verified; deeper subgames or full-tree solutions open
- `○` **Open Quest** — unclaimed and ready for humans or AI agents

---

## Game Tier List (Mathematical Depth × Table Fun)

### S-Tier — Flagships
| Game | Status | Core Math Taught | Highlight / Open Target |
| :--- | :---: | :--- | :--- |
| **Gobblet Gobblers** | `✓` | Dihedral group $D_4$, Burnside's Lemma, minimax DAGs | `WinsIn 13 ∧ ¬WinsIn 11` verified! Open: golf 55-node DAG & film explainer |
| **Coup!** | `◒` | Bayes' rule, $(S_3)^5$ symmetry, mixed Nash equilibria | 4 subgames + 1v1 coin races verified! Open: Captain/Ambassador & 3-player |
| **Hex** | `○` | Brouwer fixed-point / Hex theorem, strategy-stealing | Prove no draws on $n \times n$ board + P1 wins (non-constructively!) |
| **Connect Four** | `○` | Vertical symmetry $\mathbb{Z}/2\mathbb{Z}$, threat spaces, parity | Formalize rules + small boards ($4\times 4$, $5\times 4$) + parity lemmas |

### A-Tier — Mathematical Gems
| Game | Status | Core Math Taught | Highlight / Open Target |
| :--- | :---: | :--- | :--- |
| **Nim & Misère Nim** | `○` | XOR / $\mathbb{F}_2$-vector spaces, Sprague-Grundy theorem | Best starter! Formalize impartial games + Bouton's XOR theorem |
| **Kuhn Poker** | `○` | Sequential imperfect info, indifference principle | Prove exact unique game value $V^* = -1/18$ via `ZeroSumGame` |
| **Liar's Dice (1v1)** | `○` | Binomial priors, Bayesian bluffing, mixed Nash | Formalize 1-die-each & 2-dice-each bluffing equilibria |
| **Santorini** | `○` | $D_4$ symmetry, height-3 winning graphs, god-power asymmetries | Formalize base $5\times 5$ rules + prove symmetry & classic endgames |

### B-Tier — Fast, Punchy Wins
| Game | Status | Core Math Taught | Highlight / Open Target |
| :--- | :---: | :--- | :--- |
| **Chomp** | `○` | Non-constructive strategy-stealing, posets | Prove P1 wins every $m \times n$ board ($m\cdot n > 1$) in < 100 LoC! |
| **Dots & Boxes** | `○` | Chain parity, double-crossing trick, dual graphs | Formalize $2\times 2$ & $3\times 3$ boards + double-cross optimality |
| **Colonel Blotto** | `○` | Discrete simplexes, mixed allocation equilibria | Solve $(S=5, B=3)$ & $(S=6, B=3)$ via `ZeroSumGame` |
| **Skull** | `○` | Risk thresholds, bluffing push-your-luck | Formalize 2-player & 3-player bidding bluff equilibria |

---

## Open Quests by Track

### Track 1 — Add a Game (`+Game`)
| ID | Quest | Difficulty | XP | Notes |
| :---: | :--- | :---: | :---: | :--- |
| `G-01` | **Nim & Bouton's XOR Theorem** (`Games/Nim/`) | Starter | 150 XP | Add impartial games & XOR nim-sum to `GameTheory/` |
| `G-02` | **Chomp & Strategy-Stealing Proof** (`Games/Chomp/`) | Starter | 175 XP | Prove non-constructive P1 win on any $m \times n > 1$ grid |
| `G-03` | **Kuhn Poker — Exact Value `-1/18`** (`Games/KuhnPoker/`) | Medium | 250 XP | Wire directly into `GameTheory/ZeroSumGame.lean` |
| `G-04` | **Liar's Dice (1v1)** (`Games/LiarsDice/`) | Medium | 275 XP | Formalize dice symmetry + Bayesian challenge threshold |
| `G-05` | **Colonel Blotto** (`Games/Blotto/`) | Medium | 250 XP | Permutation symmetry $S_n$ + mixed Nash allocations |
| `G-06` | **Dots & Boxes (`2×2` & Double-Cross)** (`Games/DotsAndBoxes/`) | Hard | 350 XP | Prove the double-cross strategy beats greedy chain capture |
| `G-07` | **Hex (`n×n` No-Draw + P1 Wins)** (`Games/Hex/`) | Boss | 500 XP | Classical topology + strategy stealing in pure Lean 4 |
| `G-08` | **Your Favorite Tabletop Game** | Any | 150–400 XP | Love Letter, Onitama, Ultimate Tic-Tac-Toe, Tak, Hive... |

### Track 2 — Prove a Result (`+Proof`)
| ID | Quest | Difficulty | XP | Notes |
| :---: | :--- | :---: | :---: | :--- |
| `P-01` | **Coup!: Captain Steal vs. Captain/Ambassador Block** | Starter | 175 XP | Exact mixed Nash equilibrium in `Games/Coup/Endgame.lean` |
| `P-02` | **Coup!: Exact Turn-1 Foreign Aid vs. Duke Bluffing** | Starter | 175 XP | Wire to `13/35` starting-hand Duke probability |
| `P-03` | **Sprague-Grundy Theorem for Finite Impartial Games** | Hard | 350 XP | Reusable theorem in `GameTheory/ImpartialGame.lean` |
| `P-04` | **Zermelo Determinacy for Finite Acyclic `SymmetricGame`** | Medium | 250 XP | Prove P1 wins, P2 wins, or draw in `GameTheory/TwoPlayerGame.lean` |
| `P-05` | **Coup!: 2-Influence Endgame Coin-Race & Coup Thresholds** | Medium | 300 XP | Extend closed-form 1v1 coin race to 2-influence states |
| `P-06` | **Gobblet Gobblers: Exact Reachable-State Bounds** | Hard | 400 XP | Formalize upper bounds tightening 360M Burnside orbits toward 341M |

### Track 3 — Golf & Simplify (`+Golf`)
Inspired by [`leanprover-community/riemann-hypothesis`](https://github.com/leanprover-community/riemann-hypothesis) and `lsernau/grh-lean`! Keep zero `sorry` / zero `native_decide` and preserve the exact public theorem signatures.

| ID | Quest | Current Record | XP | Goal |
| :---: | :--- | :--- | :---: | :--- |
| `S-01` | **Gobblet Strategy DAG Golf** (`Strategy.lean`) | **55 nodes · 1,494 LoC** | 250 XP | Cut nodes (< 55) or shrink LoC by ≥ 25% without slowing build |
| `S-02` | **Gobblet Lower-Bound Compression** (`LowerBound*.lean`) | **1,671 nodes · 11,012 LoC** | 400 XP | Compress defense DAG or replace verbose witnesses (< 6,000 LoC!) |
| `S-03` | **Faster `lake build` Speedrun** | Baseline CI build | 200 XP | Cut CI Lean build time ≥ 25% via tighter kernel reduction / structure |
| `S-04` | **`ZeroSumGame.lean` Ergonomics & Proof Golf** | **570 LoC · 20 theorems** | 150 XP | Add cleaner matrix/Nash builders & shrink `Coup/Endgame.lean` boilerplate |

### Track 4 — Create an Explainer Video (`+Video`)
Make math unforgettable! Use **[`8bitgfx/drip`](https://github.com/8bitgfx/drip)** (`/drip:motion` / Drip Reel), Manim, Remotion, or HTML/Canvas animations. See [`VIDEOS.md`](VIDEOS.md) for starter storyboards!

| ID | Episode Idea | Math Concept Taught | XP | Target Length |
| :---: | :--- | :--- | :---: | :---: |
| `V-01` | **"Why Large → Center Wins Gobblet Gobblers in 13 Plies"** | $D_4$ symmetry, orbit reduction (`27 → 9`), minimax DAGs | 250 XP | 90–150s |
| `V-02` | **"Burnside's Lemma on a 3×3 Kids' Board"** | Group actions, fixed points, 2.88B → 360M states | 250 XP | 90–120s |
| `V-03` | **"The Math of Bluffing in Coup!"** | Bayes' rule, $p_C < (1-c)/2$, 1:1 Assassin bluff ratio | 250 XP | 90–150s |
| `V-04` | **"What Does a Zero-Sorry Lean 4 Proof Actually Check?"** | Proof kernels, `WinsIn`, why `native_decide` is banned | 200 XP | 60–120s |
| `V-05` | **Your Own Game Strategy / Math Lesson Video** | Any verified theorem in `game-theory-lean` | 200 XP | 60–180s |

### Track 5 — Upgrade the Tooling (`+Tooling`)
Help make formal math CI and creative math-video tooling faster, smarter, and more joyful for everyone!

| ID | Quest | Ecosystem Tool | XP | Impact |
| :---: | :--- | :--- | :---: | :--- |
| `T-01` | **Wire `ci-esta-lean compare` into PR CI** | [`ci-esta`](https://github.com/gigaverse-app/ci-esta) | 250 XP | Automatically certify theorem signature preservation on every golf PR! |
| `T-02` | **Add `ci-esta-lean retry` failure helper** | [`ci-esta`](https://github.com/gigaverse-app/ci-esta) | 150 XP | Print exact failing `lake build <Module>` commands on broken PRs |
| `T-03` | **Lean-aware `dry-lint` rules & feedback** | [`dry-lint`](https://github.com/gigaverse-app/dry-lint) | 200 XP | Tune `.dry-lint.toml` or propose Lean-specific DRY patterns upstream |
| `T-04` | **`selective-deps` manifest for multi-language CI** | [`selective-deps`](https://github.com/gigaverse-app/pytest-selective) | 250 XP | Skip heavy `lake build` on pure docs/video PRs using declarative dep edges |
| `T-05` | **Drip math-explainer motion preset / pack** | [`8bitgfx/drip`](https://github.com/8bitgfx/drip) | 300 XP | Create a `/drip:adapt` pack or reusable template for game-board math films |
| `T-06` | **Auto-update Hall of Fame & Golf Leaderboard Action** | GitHub Actions / `scripts/` | 175 XP | Automatically comment before/after LoC & theorem diffs on every PR |

---

Ready to dive in? Copy the one-liner in [`JOIN.md`](JOIN.md) or [open a Quest Issue](https://github.com/aviadr1/game-theory-lean/issues/new/choose)!
