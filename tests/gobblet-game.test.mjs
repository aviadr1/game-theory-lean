import test from "node:test";
import assert from "node:assert/strict";
import { certifiedMove, emptyBoard, legalMoves, outcome, play } from "../site/gobblet-game.mjs";

test("the browser strategy wins against every legal defense within 13 turns", () => {
  const memo = new Map();
  function longest(board, remaining) {
    const key = board.join("/");
    if (memo.has(key)) {
      assert.ok(memo.get(key) <= remaining);
      return memo.get(key);
    }
    assert.ok(remaining > 0, "strategy exceeds its horizon");
    const move = certifiedMove(board);
    assert.ok(move, "missing strategy move for " + key);
    assert.ok(legalMoves(board, true).some((m) => m.source === move.source && m.to === move.to));
    const attack = play(board, true, move);
    assert.notEqual(outcome(attack, true), false);
    let distance = 1;
    if (outcome(attack, true) === null) {
      const replies = legalMoves(attack, false);
      assert.ok(replies.length);
      for (const reply of replies) {
        const next = play(attack, false, reply);
        const winner = outcome(next, false);
        assert.notEqual(winner, false, "defender has a winning reply");
        distance = Math.max(distance, winner === true ? 2 : 2 + longest(next, remaining - 2));
      }
    }
    assert.ok(distance <= remaining);
    memo.set(key, distance);
    return distance;
  }
  assert.equal(legalMoves(emptyBoard(), true).length, 27);
  assert.equal(longest(emptyBoard(), 13), 13);
});

test("covered pieces count against reserves and an exposed opposing line wins first", () => {
  const board = ["sL", "m", "l", "S", "", "S", "", "", ""];
  const moves = legalMoves(board, true);
  assert.ok(moves.every((m) => m.source !== "s"));
  assert.ok(moves.some((m) => m.source === 0 && m.to === 4));
  const next = play(board, true, {source: 0, to: 4});
  assert.equal(outcome(next, true), false);
  assert.equal(board[0], "sL");
});
