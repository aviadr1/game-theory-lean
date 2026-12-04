import { test } from "node:test";
import assert from "node:assert/strict";
import { rng } from "../site/rooms/kit.mjs";
import * as shed from "../site/rooms/tables-shed.mjs";

// Brute force: try every order of the hand.
function bruteCount(hand) {
  let count = 0;
  const used = new Array(hand.length).fill(false);
  (function go(last, k) {
    if (k === hand.length) return void count++;
    hand.forEach((c, i) => {
      if (used[i] || (last && !shed.follows(last, c))) return;
      used[i] = true;
      go(c, k + 1);
      used[i] = false;
    });
  })(null, 0);
  return count;
}
const isPlayout = (hand, order) =>
  order.length === hand.length &&
  new Set(order).size === hand.length &&
  order.every((i, k) => k === 0 || shed.follows(hand[order[k - 1]], hand[i]));

function randomHand(random, size, colours, top) {
  const pool = [];
  for (const c of colours) for (let n = 1; n <= top; n++) pool.push({ c, n });
  // Allow duplicates sometimes to make sure nothing relies on distinct cards.
  return Array.from({ length: size }, () => pool[Math.floor(random() * pool.length)]).map((c) => ({ ...c }));
}

test("the playout solver agrees with brute force and returns valid orders", () => {
  const random = rng(7);
  for (let t = 0; t < 400; t++) {
    const hand = randomHand(random, 1 + Math.floor(random() * 7), [0, 1, 2, 3], 5);
    const order = shed.solvePlayout(hand);
    const count = bruteCount(hand);
    assert.equal(order !== null, count > 0, JSON.stringify(hand));
    if (order) assert.ok(isPlayout(hand, order));
    assert.equal(shed.countPlayouts(hand), count);
  }
});

test("the solver continues correctly from a partial playout", () => {
  const random = rng(11);
  for (let t = 0; t < 200; t++) {
    const hand = randomHand(random, 6, [0, 1, 2], 4);
    const full = shed.solvePlayout(hand);
    if (!full) continue;
    const prefix = full.slice(0, 2);
    const used = prefix.reduce((m, i) => m | (1 << i), 0);
    const rest = shed.solvePlayout(hand, used, hand[prefix[1]]);
    assert.ok(rest && isPlayout(hand, [...prefix, ...rest]));
  }
});

test("generated hard hands are connected, sized 10, and the solver's verdict matches the playout count", () => {
  const random = rng(3);
  let solvable = 0;
  for (let t = 0; t < 12; t++) {
    const hand = shed.hardHand(random);
    assert.equal(hand.length, 10);
    assert.ok(shed.connected(hand));
    const order = shed.solvePlayout(hand);
    assert.equal(order !== null, shed.countPlayouts(hand) > 0);
    if (order) solvable++, assert.ok(isPlayout(hand, order));
  }
  assert.ok(solvable > 0 && solvable < 12, "a mix of solvable and impossible hands");
  assert.ok(shed.hardHand(random, 10, 40, true) && shed.solvePlayout(shed.hardHand(random, 10, 40, true)));
});

test("two-colour characterisation: playable iff one colour or a shared number (exhaustive on small hands)", () => {
  // Every set of distinct cards from colours {0,1} × numbers 1..4 (2^8 hands), plus random multisets.
  const pool = [0, 1].flatMap((c) => [1, 2, 3, 4].map((n) => ({ c, n })));
  for (let mask = 1; mask < 1 << pool.length; mask++) {
    const hand = pool.filter((_, i) => mask & (1 << i));
    const v = shed.twoColourVerdict(hand);
    assert.equal(v.ok, bruteCount(hand) > 0, JSON.stringify(hand));
    const order = shed.twoColourPlayout(hand);
    assert.equal(order !== null, v.ok);
    if (order) assert.ok(isPlayout(hand, order));
  }
  const random = rng(5);
  for (let t = 0; t < 300; t++) {
    const hand = randomHand(random, 1 + Math.floor(random() * 7), [1, 3], 5);
    assert.equal(shed.twoColourVerdict(hand).ok, bruteCount(hand) > 0, JSON.stringify(hand));
  }
});

test("two-colour deals use at most two colours and include both outcomes", () => {
  const random = rng(9);
  const seen = new Set();
  for (let t = 0; t < 60; t++) {
    const hand = shed.twoColourHand(random);
    assert.ok(new Set(hand.map((c) => c.c)).size <= 2);
    assert.equal(shed.twoColourVerdict(hand).ok, shed.solvePlayout(hand) !== null);
    seen.add(shed.twoColourVerdict(hand).ok);
  }
  assert.deepEqual([...seen].sort(), [false, true]);
});

// ---- shedding duel ----
function bruteValue(cards, s, depth = 0) {
  assert.ok(depth < 200, "game must terminate");
  if (s.winner !== null) return s.winner === -1 ? 0 : s.winner === 0 ? 1 : -1;
  const vals = shed.runMoves(cards, s).map((m) => bruteValue(cards, shed.runPlay(cards, s, m), depth + 1));
  return s.turn === 0 ? Math.max(...vals) : Math.min(...vals);
}
const handSize = (mask) => shed.handIds(mask).length;

test("duel moves are legal: matching colour/symbol, runs keep one colour, draw only when stuck", () => {
  const random = rng(21);
  for (let t = 0; t < 200; t++) {
    let { cards, state: s } = shed.runDeal(random);
    let steps = 0;
    while (s.winner === null) {
      const ms = shed.runMoves(cards, s);
      assert.ok(ms.length > 0);
      const plays = ms.filter((m) => m.t === "play");
      for (const m of plays) {
        const x = cards[m.id];
        assert.ok(s.hands[s.turn] & (1 << m.id), "card is in the mover's hand");
        if (s.run >= 0) assert.equal(x.c, s.run);
        else assert.ok(x.k === "wild" || x.c === s.colour || shed.symbol(x) === shed.symbol(cards[s.top]));
      }
      if (ms.some((m) => m.t === "draw" || m.t === "pass")) assert.equal(plays.length, 0);
      const before = handSize(s.hands[0]) + handSize(s.hands[1]) + (s.stock.length - s.drawn);
      const m = ms[Math.floor(random() * ms.length)];
      const next = shed.runPlay(cards, s, m);
      const after = handSize(next.hands[0]) + handSize(next.hands[1]) + (next.stock.length - next.drawn);
      assert.equal(after, before - (m.t === "play" ? 1 : 0), "cards are conserved");
      s = next;
      assert.ok(++steps < 200);
    }
  }
});

test("action cards behave as the rules say", () => {
  const cards = shed.runDeck();
  const find = (c, k, n) => cards.find((x) => x.c === c && x.k === k && (n === undefined || x.n === n)).id;
  const bit = (...ids) => ids.reduce((m, id) => m | (1 << id), 0);
  const base = { drawn: 0, top: find(0, "num", 1), colour: 0, turn: 0, run: -1, passes: 0, winner: null };
  const stock = [find(2, "num", 1), find(2, "num", 2), find(2, "num", 3)];
  // stop: same player again
  let s = shed.runPlay(cards, { ...base, stock, hands: [bit(find(0, "stop"), find(1, "num", 1)), bit(find(1, "num", 2))] }, { t: "play", id: find(0, "stop") });
  assert.equal(s.turn, 0);
  // +2: opponent draws two, same player again
  s = shed.runPlay(cards, { ...base, stock, hands: [bit(find(0, "plus2"), find(1, "num", 1)), bit(find(1, "num", 2))] }, { t: "play", id: find(0, "plus2") });
  assert.equal(s.turn, 0);
  assert.equal(handSize(s.hands[1]), 3);
  // reverse: turn passes (two players)
  s = shed.runPlay(cards, { ...base, stock, hands: [bit(find(0, "reverse"), find(1, "num", 1)), bit(find(1, "num", 2))] }, { t: "play", id: find(0, "reverse") });
  assert.equal(s.turn, 1);
  // run: play the whole colour in one turn and win
  s = { ...base, stock, hands: [bit(find(0, "run"), find(0, "num", 2), find(0, "num", 3)), bit(find(1, "num", 2))] };
  s = shed.runPlay(cards, s, { t: "play", id: find(0, "run") });
  assert.equal(s.run, 0);
  assert.ok(shed.runMoves(cards, s).every((m) => m.t === "close" || cards[m.id].c === 0));
  s = shed.runPlay(cards, s, { t: "play", id: find(0, "num", 2) });
  s = shed.runPlay(cards, s, { t: "play", id: find(0, "num", 3) });
  assert.equal(s.winner, 0);
  // change colour goes on anything and sets the colour
  s = shed.runPlay(cards, { ...base, stock, hands: [bit(cards.find((x) => x.k === "wild").id, find(1, "num", 3)), bit(find(1, "num", 2))] }, { t: "play", id: cards.find((x) => x.k === "wild").id, colour: 2 });
  assert.equal(s.colour, 2);
  assert.equal(s.turn, 1);
});

test("the duel bot is exact: memoised minimax equals plain game-tree search, and its moves achieve the value", () => {
  const random = rng(42);
  for (let t = 0; t < 40; t++) {
    const { cards, state } = shed.runDeal(random, 3, 3);
    const solver = shed.runSolver(cards);
    assert.equal(solver.value(state), bruteValue(cards, state));
    // Play bot vs bot; each best move keeps the value, and every move is legal.
    let s = state;
    while (s.winner === null) {
      const { move, value } = solver.bestMove(s);
      assert.ok(shed.runMoves(cards, s).some((m) => JSON.stringify(m) === JSON.stringify(move)));
      assert.equal(value, solver.value(s));
      s = shed.runPlay(cards, s, move);
    }
  }
});

test("the duel bot answers within the time budget on full-size deals", () => {
  const random = rng(99);
  for (let t = 0; t < 30; t++) {
    const { cards, state } = shed.runDeal(random);
    const t0 = Date.now();
    shed.runSolver(cards).bestMove(state);
    assert.ok(Date.now() - t0 < 300);
  }
});
