# Explainer Videos & Teaching Math With Games

One of the best ways to contribute to `game-theory-lean` requires **zero Lean code**: take a kernel-verified theorem from `Games/` and turn it into a crisp, memorable **60–180 second video** that teaches either:
1. **How to beat your friends** using the mathematically optimal strategy, or
2. **Real mathematics** (group theory, Burnside's Lemma, minimax trees, Bayes' rule, mixed-strategy Nash equilibria) using a game everyone can learn in 30 seconds.

Every published video earns **+150–300 XP**, the **`Math Director`** achievement badge, and a featured slot on the homepage and in this gallery!

---

## Recommended Tools (Use Whatever You Love)

| Tool | Best For | Quickstart |
| :--- | :--- | :--- |
| **[`8bitgfx/drip`](https://github.com/8bitgfx/drip)** (`/drip:motion` & Drip Reel) | Code-driven motion-design films (HTML/GSAP/Canvas/SVG rendered frame-by-frame to crisp MP4, plus music & voiceover!) | `npx -y github:8bitgfx/drip install` → run `/drip:motion` with one of the episode briefs below |
| **Manim Community** | Classic 3Blue1Brown-style mathematical animations & algebraic transforms | `pip install manim` |
| **Remotion** | React-based interactive board animations & data-driven strategy trees | `npx create-video@latest` |
| **Excalidraw / Screen Capture / Whiteboard** | Fast, approachable strategy breakdowns with voiceover | Record 1080p MP4 + link Lean theorem |

> **Tip for Drip users:** Have an idea to make [`8bitgfx/drip`](https://github.com/8bitgfx/drip) even better for math/game-board explainers (e.g., reusable board transitions, LaTeX equation kinetic typography, or a `/drip:adapt` math-explainer pack)? That counts as **Quest `T-05`** (+300 XP)!

---

## Ready-to-Film Episode Briefs

### Episode `V-01`: "How to Never Lose Gobblet Gobblers (Proved by a Computer in 13 Moves)"
- **Hook (0–10s):** Show a 3×3 Gobblet Gobblers board. "This kids' version of Tic-Tac-Toe has **2.88 billion** board states — yet Player 1 can force a win in *exactly* 13 plies, and we proved it in Lean 4."
- **Math beat 1 (10–40s):** Animate the 8 symmetries of the square ($D_4$: 4 rotations + 4 reflections). Watch 27 opening moves collapse to **9**, and opening `Large → Center (b2)` collapse Player 2's replies to just **6** (`Games.GobbletGobblers.opening_raw_count`, `canonicalOpenings_length`).
- **Strategy beat (40–95s):** Walk through the 3-bullet human-readable winning rule:
  1. Open **Large → Center (`b2`)**.
  2. Opponent plays Small or Medium anywhere? **Gobble it immediately** with your second Large (wins in ≤ 11 or ≤ 9 plies).
  3. Opponent plays Large on corner or edge? Drop your second Large on an **adjacent corner** (wins in ≤ 13 plies).
- **Payoff (95–120s):** Show the 55-node strategy DAG (`first_player_wins`) and the 1,671-node defense DAG proving 11 plies is impossible (`no_win_in_11`).

### Episode `V-02`: "Burnside's Lemma Explained With Nested Plastic Cups"
- **Hook (0–10s):** "How many *actually different* Gobblet Gobblers boards exist?"
- **Math beat (10–70s):** Build one size layer ($1,423$ placements), cube it ($1,423^3 = 2,881,473,967$), then visually count fixed points under identity, 90° rotation ($3^3$), 180° rotation ($31^3$), and reflections ($73^3$).
- **Payoff (70–100s):** Average over $|D_4| = 8$ to land on **360,382,485** orbits (`burnside_d4_orbits`), and with color-swap $D_4 \times \mathbb{Z}/2\mathbb{Z}$ to **180,195,219** (`burnside_d4xz2_orbits`).

### Episode `V-03`: "The Exact Math of Bluffing in Coup!"
- **Hook (0–10s):** "If you're down to 1 card in Coup and someone assassinates you — should you *always* claim Contessa, even if you're bluffing? Lean 4 says: **YES**."
- **Math beat 1 (10–45s):** Animate the 15-card Court Deck and $(S_3)^5$ symmetries (`13/35` 2-card prior, `1/5` 1-card prior). Show `contessa_bluff_dominates_pass` and the exact challenge threshold $p_C < \frac{1-c}{2}$ (`contessa_challenge_iff`) — giving `+3/5` EV for blindly calling a fresh-deck Contessa!
- **Math beat 2 (45–105s):** The **Assassin Double-Kill Paradox** (`assassinBluff_nash`): why honest play loses (`-4/10`), why `Passive` is strictly dominated, and why bluffing **exactly 1/4** of non-Assassin hands produces an exact **1:1 value-to-bluff ratio** and lifts EV to **`-3/10`**.
- **Bonus beat (105–130s):** Turn-1 Duke Tax equilibrium (`dukeTax_nash`): bluff **26/77 (33.8%)**, challenge **2/7 (28.6%)**, gain **+1.17 coins** over safe Income!

---

## Submission Checklist

1. **Keep the math honest:** Every claim should map to a real theorem in `GameTheory/` or `Games/` (cite the theorem name in your credits or video description).
2. **Keep git lean:** Host full 1080p MP4s on YouTube, Vimeo, X, or GitHub Releases (don't commit > 5 MB video binaries into git). You *can* commit your reproducible storyboard/code under `videos/<episode-slug>/` and a crisp thumbnail image!
3. **Open a PR** adding your video to the gallery table below (and `docs/data/quests.js` so it appears on the homepage), or use the **Explainer Video** issue template!

---

## Community Video Gallery

| Episode | Game | Math Concept | Tool Used | Creator | Link |
| :--- | :--- | :--- | :--- | :--- | :--- |
| *First slot open!* | Gobblet Gobblers | $D_4$ Symmetry & 13-Ply Strategy | Drip / Manim / Any | **Claim `V-01`!** | [Claim Quest](https://github.com/aviadr1/game-theory-lean/issues/new?template=video-explainer.yml) |
| *Second slot open!* | Coup! | Bayesian Bluffing & Mixed Nash | Drip / Manim / Any | **Claim `V-03`!** | [Claim Quest](https://github.com/aviadr1/game-theory-lean/issues/new?template=video-explainer.yml) |
