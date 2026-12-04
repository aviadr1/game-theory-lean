# Play a move, then prove it

Draw the board on paper. X and O take turns marking an empty square. Three in a row, column, or diagonal wins immediately. A full board with no line is a draw. The square names in Lean read left to right, top to bottom.

```text
s0 | s1 | s2       X | X | .
---+----+---       --+---+--
s3 | s4 | s5       O | O | .
---+----+---       --+---+--
s6 | s7 | s8       . | . | .
```

X played `s0`, O played `s3`, X played `s1`, then O played `s4`. Where should X play? Cover the rest of the page until you have a move.

X wins at `s2`. Here is the whole play written as a Lean theorem. You can paste it at the end of the example module and try a different last move. [Classic tic-tac-toe](Classic.lean)

```lean
example :
    (Games.TicTacToe.replay [.s0, .s3, .s1, .s4, .s2]).bind
      Games.MNK.ticTacToe.result = some 1 := by decide
```

`replay` checks each move in order. `some 1` is a win for X, `some (-1)` is a win for O, and `some 0` is a draw. The expression returns `none` for an illegal sequence or a legal position still in play. `by decide` asks Lean to compute the two sides and check their equality.

**A first proof to contribute.** Replay `s0, s1, s4, s8`. Find an X move that creates two winning threats. Show why every legal O reply leaves one winning square for X. The Lean target asks for a strategy that wins against every defense. [Corner fork challenge](../../Problems/MNK/CornerFork.lean)


## Why perfect play draws

X can guarantee a win or a draw against every O reply. O can likewise guarantee a draw or an O win. If both use those strategies, the only possible result is a draw. The proof checks those two guarantees separately. At your turn it supplies one legal move. At the other player's turn it supplies a continuation for every legal reply. [Checked draw proof](../../Solutions/MNK/TicTacToeDraw.lean)
