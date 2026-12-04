import { test } from "node:test";
import assert from "node:assert/strict";
import { gridGames, standardBoards } from "../site/board-games.mjs";
import { classicBoards } from "../site/classic-boards.mjs";

const games = new Map(
  [...gridGames, ...standardBoards, ...classicBoards].map((g) => [g.id, g]),
);
function replay(g, moves) {
  let board = g.start(),
    turn = 1;
  for (const move of moves) {
    assert.ok(g.moves(board, turn).includes(move));
    ({ board, turn } = g.play(board, move, turn));
  }
  return { board, turn };
}
test("a second Go pass cannot concede while a placement remains available", () => {
  const g = games.get("go");
  const { board, turn } = replay(
    g,
    [
      8, 6, 20, 11, 1, 12, 13, 21, 15, 23, 25, 10, 22, 7, 24, 0, 9, 25, 2, 16,
      4, 14, 17, 5, 20, 18, 19, 25,
    ],
  );
  assert.equal(g.result(g.play(board, 25, turn).board), -turn);
  assert.notEqual(g.advice(board, turn).move, 25);
});
test("standard Reversi has the opening move-tree counts and four initial placements", () => {
  const g = games.get("reversi");
  assert.equal(g.width, 8);
  assert.deepEqual(g.moves(g.start(), 1), [19, 26, 37, 44]);
  function count(b, t, depth) {
    if (!depth) return 1;
    return g.moves(b, t).reduce((sum, m) => {
      const next = g.play(b, m, t);
      return sum + count(next.board, next.turn, depth - 1);
    }, 0);
  }
  assert.deepEqual(
    [1, 2, 3, 4, 5].map((d) => count(g.start(), 1, d)),
    [4, 12, 56, 244, 1396],
  );
});
test("standard gravity board punishes an exposed win and blocks an immediate threat", () => {
  const g = games.get("drop");
  assert.equal(g.width, 7);
  assert.equal(g.start().length, 42);
  for (const [columns, target] of [
    [[0, 6, 1, 6, 2, 5], 3],
    [[6, 0, 6, 1, 5, 2], 3],
  ]) {
    let board = g.start(),
      turn = 1;
    for (const c of columns) {
      const move = g.moves(board, turn).find((i) => i % 7 === c);
      ({ board, turn } = g.play(board, move, turn));
    }
    assert.equal(g.advice(board, turn).move % 7, target);
  }
});
test("a cap-set player can discover and diagnose a forbidden line", () => {
  const g = games.get("cap");
  assert.equal(g.result(replay(g, [0, 4, 8]).board), -1);
  assert.equal(g.result(replay(g, [0, 1, 3, 4]).board), 1);
});

test("standard opponents convert advantages from either seat and certify small endgames", () => {
  for (const id of ["drop", "reversi"]) {
    const g = games.get(id);
    let exactChecks = 0;
    function outcome(b, side) {
      const winner = g.result(b, side);
      if (winner !== null) return winner * side;
      return Math.max(
        ...g
          .moves(b, side)
          .map((m) => -outcome(g.play(b, m, side).board, -side)),
      );
    }
    for (const ai of [1, -1]) {
      let points = 0;
      for (let opening = 0; opening < 3; opening++) {
        let board = g.start(),
          side = 1;
        const first = g.moves(board, side)[opening];
        ({ board, turn: side } = g.play(board, first, side));
        while (g.result(board, side) === null) {
          const moves = g.moves(board, side);
          // A reproducible legal-move baseline, with the same openings for both colors.
          let move = moves[opening % moves.length];
          if (side === ai) {
            const answer = g.advice(board, side);
            assert.ok(moves.includes(answer.move));
            move = answer.move;
            if (board.filter((v) => !v).length <= g.endgame) {
              assert.equal(typeof answer.score, "number");
              assert.equal(answer.score || 0, outcome(board, side) || 0);
              assert.equal(
                answer.score || 0,
                -outcome(g.play(board, move, side).board, -side) || 0,
              );
              exactChecks++;
            }
          }
          ({ board, turn: side } = g.play(board, move, side));
        }
        points += ai * g.result(board, side);
      }
      assert.ok(
        points > 0,
        id + " should outperform the legal-move baseline from seat " + ai,
      );
    }
    if (id === "reversi") assert.ok(exactChecks > 0);
  }
});
