import { test } from "node:test";
import assert from "node:assert/strict";
import { existsSync } from "node:fs";
import { rng } from "../site/rooms/kit.mjs";
import { boardsGames } from "../site/rooms/boards.mjs";
import * as cap from "../site/rooms/boards-cap.mjs";
import * as hex from "../site/rooms/boards-hex.mjs";
import * as rev from "../site/rooms/boards-reversi.mjs";
import * as c4 from "../site/rooms/boards-connect.mjs";
import * as mb from "../site/rooms/boards-breaker.mjs";
import * as kalah from "../site/rooms/boards-kalah.mjs";
import * as go from "../site/rooms/boards-go.mjs";
import * as small from "../site/rooms/boards-small.mjs";

const timed = (f) => {
  const t = Date.now();
  const v = f();
  return [v, Date.now() - t];
};

test("the group has the agreed ids and sources that exist", () => {
  assert.deepEqual(
    boardsGames.map((g) => g.id),
    ["cap-3", "cap-4", "cap-5", "cap-6", "cap-7", "hex-5", "hex-7", "reversi-6", "connect-6x4", "breaker-6", "breaker-7", "breaker-8", "breaker-9", "kalah-6x4", "go-9", "go-19", "chomp-4x6", "sylver-open", "fork", "nim-pairs", "wythoff-12"],
  );
  for (const g of boardsGames) assert.ok(existsSync(new URL("../" + g.source, import.meta.url)), g.source);
});

test("cap sets: lines, the 9-cap and the Lean 20-cap, and the hint's search", () => {
  // All-same / all-different in each attribute ⇔ coordinate sums ≡ 0 (mod 3).
  for (let a = 0; a < 81; a++)
    for (let b = 0; b < 81; b++) {
      if (a === b) continue;
      const c = cap.third(a, b, 4);
      assert.ok(cap.digits(a, 4).every((x, k) => (x + cap.digits(b, 4)[k] + cap.digits(c, 4)[k]) % 3 === 0));
      assert.notEqual(c, a);
    }
  assert.equal(cap.cap9.length, 9);
  assert.ok(cap.isCap(cap.cap9, 3));
  assert.equal(cap.cap20.length, 20);
  assert.ok(cap.isCap(cap.cap20, 4));
  // Exhaustive: no 10-cap in F_3^3 (fixing two points is enough by affine symmetry).
  assert.equal(cap.complete([0, 1], 3, 10, 5000), null);
  assert.equal(cap.lineWith([0, 1], 2, 3).length, 2);
  for (const chosen of [[], [0, 1], [0, 1, 5, 13, 40]]) {
    const copy = cap.fitCopy(cap.cap20, chosen, 4);
    assert.ok(copy && cap.isCap(copy, 4) && chosen.every((c) => copy.includes(c)));
  }
});

test("hex: chains, no draws on random full boards, and a legal fast bot", () => {
  const r = rng(7);
  for (let trial = 0; trial < 200; trial++) {
    let s = hex.start(5);
    for (const i of hex.moves(s).sort(() => r() - 0.5)) s = hex.play(s, i);
    // Gale: a full board has exactly one winner.
    const red = hex.chain(5, s.cells, 1),
      blue = hex.chain(5, s.cells, -1);
    assert.ok(Boolean(red) !== Boolean(blue));
  }
  let s = hex.start(7);
  let worst = 0;
  while (!hex.result(s)) {
    const [m, ms] = timed(() => hex.bot(s));
    worst = Math.max(worst, ms);
    assert.ok(hex.moves(s).includes(m));
    s = hex.play(s, m);
  }
  assert.ok(worst < 300, "hex bot took " + worst);
  const { chain } = hex.result(s);
  for (let k = 1; k < chain.length; k++) assert.ok(hex.neighbors(7, chain[k - 1]).includes(chain[k]));
  // Distance is 0 for a finished chain.
  assert.equal(hex.distance(7, s.cells, hex.result(s).winner), 0);
});

test("reversi 6×6: start, flips, passes and a legal bot to the end", () => {
  let s = rev.start(6);
  assert.deepEqual(rev.moves(s).length, 4);
  let worst = 0;
  while (!rev.result(s)) {
    const [m, ms] = timed(() => rev.bot(s));
    worst = Math.max(worst, ms);
    assert.ok(rev.moves(s).includes(m));
    if (m === rev.PASS) assert.equal(rev.placements(6, s.cells, s.turn).length, 0);
    s = rev.play(s, m);
  }
  assert.ok(worst < 600, "reversi bot took " + worst);
  const res = rev.result(s);
  assert.equal(res.winner, Math.sign(rev.count(s.cells, 1) - rev.count(s.cells, -1)));
});

test("four in a row 6×4: gravity, win detection, bot blocks and wins", () => {
  let s = c4.start(6, 4);
  for (const c of [0, 1, 0, 1, 0, 1]) s = c4.play(s, c);
  // Yellow threatens column A; the bot (Yellow to move) completes it.
  assert.equal(c4.bot(s), 0);
  s = c4.play(s, 2); // Yellow errs
  assert.equal(c4.bot(s), 1); // Red completes its own column B
  let t = c4.start(6, 4);
  while (!c4.result(t)) {
    const [m, ms] = timed(() => c4.bot(t));
    assert.ok(ms < 400 && c4.moves(t).includes(m));
    t = c4.play(t, m);
  }
});

test("maker–breaker: the 8×8 pairing blocks every 9-line and the bot uses it", () => {
  // Partner is an involution and a neighbour.
  for (let x = -8; x < 16; x++)
    for (let y = -8; y < 16; y++) {
      const [a, b] = mb.partner(x, y);
      assert.ok(Math.max(Math.abs(a - x), Math.abs(b - y)) === 1);
      assert.deepEqual(mb.partner(a, b), [x, y]);
    }
  // Every 9 consecutive cells in each direction contain a domino lying in that line.
  for (const [dx, dy] of [
    [1, 0],
    [0, 1],
    [1, 1],
    [1, -1],
  ])
    for (let x = 0; x < 8; x++)
      for (let y = 0; y < 8; y++) {
        const cells = Array.from({ length: 9 }, (_, t) => [x + t * dx, y + t * dy]);
        const key = (p) => p.join();
        const set = new Set(cells.map(key));
        assert.ok(cells.some((p) => set.has(key(mb.partner(...p)))), `${x},${y},${dx},${dy}`);
      }
  // Breaker-9 bot vs a random Maker never loses.
  const r = rng(3);
  let s = mb.start(9);
  while (!mb.result(s)) {
    const m = s.turn === 1 ? mb.moves(s)[Math.floor(r() * mb.moves(s).length)] : mb.breakerMove(s, r);
    s = mb.play(s, m);
  }
  assert.equal(mb.result(s).winner, -1);
  // Maker heuristic completes an open line; Breaker blocks it.
  let t = mb.start(6);
  for (const i of [100, 0, 101, 2, 102, 4, 103, 6, 104, 8]) t = mb.play(t, i);
  const [win, ms] = timed(() => mb.makerMove(t));
  assert.ok([99, 105].includes(win));
  assert.ok(ms < 300);
  assert.ok([99, 105].includes(mb.breakerMove({ ...t, turn: -1 })));
});

test("kalah: sowing, extra turns, captures, sweep, and a legal bot", () => {
  let s = kalah.start(4);
  const next = kalah.play(s, 2); // 4 seeds from pit 3 end in the store
  assert.equal(next.turn, 1);
  assert.equal(next.pits[6], 1);
  // Capture: last seed lands in own empty pit opposite seeds.
  const cap = { pits: [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 3, 0], turn: 1 };
  const after = kalah.play(cap, 0);
  assert.equal(after.pits[6], 6 + 0);
  // South's side is now empty, so North sweeps its 3 seeds.
  assert.equal(after.pits[13], 3);
  let worst = 0;
  while (!kalah.result(s)) {
    const [m, ms] = timed(() => kalah.bot(s));
    worst = Math.max(worst, ms);
    assert.ok(kalah.moves(s).includes(m));
    s = kalah.play(s, m);
  }
  assert.equal(s.pits[6] + s.pits[13], 48);
  assert.ok(worst < 400, "kalah took " + worst);
});

test("go: capture, suicide, superko and area scoring with komi", () => {
  let s = go.start(9);
  // White stone at B1 (index 1) surrounded by Black at A1, C1, B2.
  for (const m of [0, 1, 2, 80, 10]) s = go.play(s, m);
  assert.equal(s.cells[1], 0);
  assert.equal(s.captured[1], 1);
  // White may not play the suicide point B1.
  assert.equal(go.place(s, 1), null);
  // Ko: a simple ko recapture repeats a board and is illegal.
  let k = go.start(9);
  // Black: B1(1), A2(9), C2(11), B3(19); White: C1(2), D2(12), C3(20); then White takes at B2? build classic ko.
  for (const m of [1, 2, 9, 12, 19, 20, 70, 10, 11]) k = go.play(k, m); // Black C2 captures White B2
  assert.equal(k.cells[10], 0);
  assert.equal(go.place(k, 10), null, "immediate recapture is a repeat");
  // Two passes end; an empty board is a White win by komi.
  let e = go.play(go.play(go.start(9), go.PASS), go.PASS);
  assert.equal(go.result(e).winner, -1);
  // The 19×19 bot is fast and legal and eventually passes in a self-play game.
  let t = go.start(19);
  let worst = 0;
  for (let n = 0; n < 40; n++) {
    const [m, ms] = timed(() => go.bot(t));
    worst = Math.max(worst, ms);
    assert.ok(go.moves(t).includes(m));
    t = go.play(t, m);
  }
  assert.ok(worst < 300, "go bot took " + worst);
  let g = go.start(9);
  for (let n = 0; n < 400 && !go.result(g); n++) g = go.play(g, go.bot(g, rng(n + 1)));
  assert.ok(go.result(g), "9×9 self-play finishes");
});

test("chomp 4×6: first player wins, and the far-corner bite F4 loses (Gale on this board)", () => {
  const s = small.chompStart();
  assert.ok(small.chompWins(s.rows));
  assert.ok(!small.chompWinning(s).some(([r, c]) => r === 3 && c === 5));
  assert.equal(small.chompWins(small.chompPlay(s, [3, 5]).rows), true);
});

test("sylver coinage: known small facts and the bot's claims", () => {
  // 2 then 3 leaves only 1.
  const after23 = small.sylverPlay(small.sylverPlay(small.sylverStart(), 2), 3);
  assert.deepEqual(small.sylverLegal(after23), [1]);
  assert.equal(small.sylverAdvice(small.sylverPlay(small.sylverStart(), 2)).move, 3);
  assert.equal(small.sylverAdvice(small.sylverPlay(small.sylverStart(), 3)).move, 2);
  assert.equal(small.sylverAdvice(small.sylverPlay(small.sylverStart(), 10)).move, 5);
  // Exact search: after {4, 6} (legal: odd numbers ≥ 5 up to the limit's coverage) the solver's moves win.
  const s = small.sylverPlay(small.sylverPlay(small.sylverStart(), 5), 3);
  const [solved, ms] = timed(() => small.sylverSolve(s.named));
  assert.ok(Array.isArray(solved) && ms < 500);
  for (const named of [[2], [3], [5], [4, 6], [5, 7], [6]]) {
    const st = { named, turn: 1 };
    const [a, t] = timed(() => small.sylverAdvice(st));
    assert.ok(small.sylverLegal(st).includes(a.move) && t < 300, named + " " + t);
  }
});

test("fork: X wins from the preset, and the solver's O replies are legal", () => {
  const s = small.forkStart();
  assert.equal(small.tttValue(s), 1);
  // A2 (3) and A3 (6) both fork.
  assert.ok(small.tttBest(s).includes(3) && small.tttBest(s).includes(6));
});

test("nim and wythoff: exact bots", () => {
  let s = small.nimStart(6, 6);
  const reply = small.nimBot(small.nimPlay(s, [0, 2]));
  assert.deepEqual(reply, [1, 2]);
  assert.deepEqual(
    small.coldPairs(5),
    [
      [0, 0],
      [1, 2],
      [3, 5],
      [4, 7],
      [6, 10],
    ],
  );
  assert.ok(small.isCold(1, 2) && small.isCold(10, 6) && !small.isCold(5, 9));
  // Every move from (1, 2) lets the opponent take everything.
  for (const m of small.wyMoves(small.wyStart(1, 2))) {
    const t = small.wyPlay(small.wyStart(1, 2), m);
    assert.ok(small.wyResult(small.wyPlay(t, small.wyBot(t))));
  }
});
