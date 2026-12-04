import { test } from "node:test";
import assert from "node:assert/strict";
import { gridGames, solver } from "../site/board-games.mjs";
import { pileGames, stoneAdvice } from "../site/pile-games.mjs";
import { classicBoards } from "../site/classic-boards.mjs";
import { pokerPolicy, pokerResult, handGames } from "../site/hand-games.mjs";

const games = new Map(
  [...gridGames, ...pileGames, ...classicBoards].map((g) => [g.id, g]),
);
test("every reachable tic-tac-toe hint preserves the optimal result", () => {
  const game = games.get("tic-tac-toe"),
    hint = solver(game),
    known = new Map();
  const lines = ["012", "345", "678", "036", "147", "258", "048", "246"];
  function reference(board, side) {
    const key = board.join(",");
    if (known.has(key)) return known.get(key);
    const line = lines.find((l) => [...l].every((i) => board[i] === -side));
    const legal = board.flatMap((v, i) => (v === 0 ? [i] : []));
    const value = line
      ? -1
      : legal.length
        ? Math.max(...legal.map((i) => -reference(board.with(i, side), -side)))
        : 0;
    known.set(key, value);
    const rec = hint(board, side);
    if (line || !legal.length) assert.equal(rec, null);
    else {
      assert.ok(legal.includes(rec.move));
      assert.ok(value === rec.score);
      assert.ok(-reference(board.with(rec.move, side), -side) === value);
    }
    return value;
  }
  assert.ok(reference(game.start(), 1) === 0);
  assert.equal(known.size, 5478);
});
test("small-board hints play legal complete matches and reproduce known opening values", () => {
  const opening = {
    mini: 1,
    wide: 1,
    "drop-practice": 0,
    hex: 1,
    "reversi-practice": -1,
    chomp: 1,
    cap: 1,
    sprouts: -1,
  };
  for (const game of [...gridGames, ...pileGames]) {
    const hint = game.advice ? game.advice.bind(game) : solver(game);
    let board = game.start(),
      turn = 1;
    const start = hint(board, turn).score;
    if (game.id in opening) assert.ok(start === opening[game.id], game.id);
    for (let i = 0; game.result(board, turn) === null; i++) {
      assert.ok(i < 100, game.id);
      const rec = hint(board, turn);
      assert.ok(
        game
          .moves(board, turn)
          .some((m) => JSON.stringify(m) === JSON.stringify(rec.move)),
        game.id,
      );
      ({ board, turn } = game.play(board, rec.move, turn));
    }
    assert.ok(game.result(board, turn) === start, game.id);
  }
  assert.equal(stoneAdvice("nim", [1, 2, 3]).score, -1);
  assert.equal(stoneAdvice("takeaway", [8]).score, -1);
});
test("special turns, forced passes, poison and terminal results", () => {
  const g = games.get("sowing");
  assert.equal(g.play(g.start(), 1, 1).turn, 1);
  const rev = games.get("reversi-practice"),
    board = [1, -1, 0, 1, ...Array(12).fill(1)];
  assert.deepEqual(rev.moves(board, -1), [-1]);
  assert.deepEqual(rev.play(board, -1, -1), { board, turn: 1 });
  assert.equal(rev.result(rev.play(board, 2, 1).board, -1), 1);
  const chomp = games.get("chomp");
  assert.ok(!chomp.moves(chomp.start()).includes(0));
  const hex = games.get("hex");
  assert.equal(hex.result([0, 1, 0, 1, 0, 0, 1, 0, 0], -1), 1);
});
test("Go liberties, surrounded groups, positional superko, area and passes", () => {
  const g = games.get("go");
  assert.equal(g.moves(g.start(), 1).length, 26);
  let board = g.start();
  for (const [i, t] of [
    [0, 1],
    [1, -1],
    [5, -1],
  ])
    board = g.play(board, i, t).board;
  assert.equal(board[0], 0);
  assert.ok(!g.moves(board, 1).includes(0));
  const open = g.start(),
    after = g.play(open, 12, 1).board;
  open[26] = after[26];
  assert.ok(!g.moves(open, 1).includes(12));
  const ended = g.play(g.play(after, 25, -1).board, 25, 1).board;
  assert.equal(g.result(ended, -1), 1);
});
test("checkers enforces multiple jumps and ends a jump at promotion; Gomoku hints finish a line", () => {
  const g = games.get("checkers"),
    board = g.start();
  board.fill(0, 0, 64);
  board[17] = 1;
  board[26] = board[44] = -1;
  assert.deepEqual(g.moves(board, 1), [[17, 35, 53]]);
  assert.equal(g.play(board, [17, 35, 53], 1).board[44], 0);
  board.fill(0, 0, 64);
  board[42] = 1;
  board[51] = board[53] = -1;
  assert.deepEqual(g.moves(board, 1), [[42, 60]]);
  assert.equal(g.play(board, [42, 60], 1).board[60], 2);
  const gomoku = games.get("gomoku"),
    stones = gomoku.start();
  stones.fill(1, 0, 4);
  assert.equal(gomoku.advice(stones, 1).move, 4);
});
test("one-round payoffs and both seats’ Kuhn policies satisfy best-response bounds", () => {
  const g = handGames.find((g) => g.id === "kicks");
  assert.deepEqual(
    [0, 1].map((a) => [0, 1].map((b) => g.payoff(a, b))),
    [
      [0, 1],
      [2, 0],
    ],
  );
  const value = (p1, p2) => {
    function expected(h, dealt, turn) {
      const result = pokerResult(h, dealt);
      if (result !== null) return result;
      const p = turn === 1 ? p1(h, dealt[0]) : p2(h, dealt[1]),
        actions = h.endsWith("b") ? "fc" : "xb";
      return (
        (1 - p) * expected(h + actions[0], dealt, -turn) +
        p * expected(h + actions[1], dealt, -turn)
      );
    }
    let total = 0;
    for (let i = 0; i < 3; i++)
      for (let j = 0; j < 3; j++) if (i !== j) total += expected("", [i, j], 1);
    return total / 6;
  };
  const eq = value(pokerPolicy, pokerPolicy);
  assert.ok(Math.abs(eq + 1 / 18) < 1e-10);
  for (let bits = 0; bits < 64; bits++) {
    const response = (h, c) => (bits >> (c + (h.endsWith("b") ? 3 : 0))) & 1;
    assert.ok(value(response, pokerPolicy) <= eq + 1e-10);
    assert.ok(value(pokerPolicy, response) >= eq - 1e-10);
  }
});

test("Coup bluff deductions hold across every last card compatible with the visible table", async () => {
  const { tables, assessBlock } = await import("../site/coup-lab.mjs");
  const roles = ["Assassin", "Ambassador", "Captain", "Contessa", "Duke"];
  for (const losses of tables) {
    const unseen = roles.flatMap(role => Array(3).fill(role));
    for (const card of ["Assassin", ...losses]) {
      const index = unseen.indexOf(card);
      assert.notEqual(index, -1);
      unseen.splice(index, 1);
    }
    assert.equal(unseen.length, 8);
    const guaranteed = unseen.every(card => card !== "Contessa");
    for (const guess of ["certain", "possible"])
      assert.equal(assessBlock(losses, guess).startsWith("Correct."), (guess === "certain") === guaranteed);
  }
});
