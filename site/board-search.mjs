// Both standard boards alternate seats, including on a Reversi pass.
// Keep terminal scores outside the range of all positional estimates.
export function boardAdvice(game, board, turn, depth) {
  const empties = board.filter((cell) => !cell).length;
  const exact = empties <= game.endgame;
  function search(b, side, remaining, alpha, beta) {
    const winner = game.result(b, side);
    if (winner !== null) return 100000 * winner * side;
    if (!exact && remaining === 0) return game.evaluate(b, side);
    let best = -Infinity;
    for (const move of game.moves(b, side)) {
      const next = game.play(b, move, side);
      best = Math.max(
        best,
        -search(next.board, -side, remaining - 1, -beta, -alpha),
      );
      if (best >= beta) break;
      alpha = Math.max(alpha, best);
    }
    return best;
  }
  let best = -Infinity,
    choice;
  for (const move of game.moves(board, turn)) {
    const next = game.play(board, move, turn);
    if (game.result(next.board, -turn) === turn)
      return { move, score: 1, reason: "This move wins immediately." };
    const value = -search(next.board, -turn, depth - 1, -Infinity, -best);
    if (value > best) {
      best = value;
      choice = move;
    }
  }
  return {
    move: choice,
    score: exact ? Math.sign(best) : undefined,
    reason: exact
      ? "Every continuation was covered by the endgame search."
      : "Suggested move from a " +
        depth +
        "-turn search. " +
        (game.explain?.(board, turn, choice) || game.reason),
  };
}
