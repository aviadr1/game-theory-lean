# Your first Rubik’s Cube solve

Hold a solved 3×3 with white on the bottom. Pick a front face and keep that center facing you throughout the exercise. Read moves from left to right. `R`, `U`, and `F` mean turn the right, upper, and front face clockwise a quarter-turn **as seen looking straight at that face**. A prime reverses the turn. A 2 means a half-turn. [World Cube Association notation](https://www.worldcubeassociation.org/regulations.htm#article-12-notation)

| Try it | Moves |
| --- | --- |
| Scramble the solved cube | `R U F` |
| Which face needs undoing first? | Front. Play `F'` and the cube looks as it did after `R U`. |
| Finish the solve | `U' R'` |

Lean calls the scramble `firstScramble`. In `firstSolve`, `F.pow 3` means three clockwise turns, the same motion as `F'`. The checker verifies that each submitted move is legal and that all corner and edge positions and orientations match the solved cube at the end. Try replacing the final `R.pow 3` with `R` and see which claim Lean rejects. [Move checker and proofs](Moves.lean)

## When someone else scrambled the cube

Start with the **white cross**. Each edge has two stickers. The white/green edge belongs between the white and green centers. With the yellow center on top and white below, gather the four white edge stickers around the yellow center to form a daisy. For each petal:

1. Look at its other sticker. Rotate the top until this side color matches the center beneath it.
2. Hold that matching center toward you. Turn the front face twice (`F2`). The white sticker lands on the bottom and its side color still matches its center.
3. Pick another petal and repeat. After four transfers, check the four side colors around the white cross.

The theorem `alignedPetal` proves step 2 for **any** modeled cube with that edge aligned, regardless of where the corners are. From the cross, finish the white corners, insert the middle edges, and then solve the last layer. The illustrated guide shows the grips, cases and move sequences for each stage. [Rubik’s official beginner solve guide](https://rubiks.com/solve-guide)

**A first proof to contribute.** Show that transferring the front petal also preserves a white cross edge already solved at down-right. Which entries of the edge permutation and orientation need to stay fixed? [First proof challenge](../../Problems/RubiksCube/PreserveCrossEdge.lean) · [Cubie indices and turn tables](Rules.lean)
