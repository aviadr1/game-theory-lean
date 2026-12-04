import { test } from "node:test";
import assert from "node:assert/strict";
import { rng } from "../site/rooms/kit.mjs";
import * as K from "../site/rooms/poker-kuhn3.mjs";
import * as L from "../site/rooms/poker-leduc.mjs";
import * as C from "../site/rooms/poker-claims.mjs";
import * as S from "../site/rooms/poker-standoff.mjs";
import * as D from "../site/rooms/poker-discs.mjs";

/* ---------- three-player Kuhn ---------- */

const KUHN_HISTORIES = ["", "c", "cc", "b", "bf", "bk", "cb", "cbf", "cbk", "ccb", "ccbf", "ccbk"];

test("Kuhn-3: 24 deals, 16 information sets per seat, zero-sum terminals", () => {
  assert.equal(K.deals().length, 24);
  for (const seat of [0, 1, 2]) assert.equal(KUHN_HISTORIES.filter((h) => K.toAct(h) === seat).length * 4, 16);
  const terminals = [];
  const walk = (h) => (K.toAct(h) < 0 ? terminals.push(h) : K.legal(h).forEach((a) => walk(h + a)));
  walk("");
  assert.equal(terminals.length, 13);
  for (const d of K.deals())
    for (const h of terminals) assert.equal(K.payoff(h, d).reduce((a, b) => a + b, 0), 0, h);
  // P1 bets, both fold: P1 collects the two antes.
  assert.deepEqual(K.payoff("bff", [0, 1, 2]), [2, -1, -1]);
  // All check: the ace takes 2 antes.
  assert.deepEqual(K.payoff("ccc", [0, 3, 1]), [-1, 2, -1]);
});

test("Kuhn-3: the bot's profile is an exact Nash equilibrium (brute-force best responses)", () => {
  const base = K.expected();
  // Values claimed in the hint: −1/32, −1/48, +5/96.
  assert.ok(Math.abs(base[0] + 1 / 32) < 1e-12);
  assert.ok(Math.abs(base[1] + 1 / 48) < 1e-12);
  assert.ok(Math.abs(base[2] - 5 / 96) < 1e-12);
  for (const seat of [0, 1, 2])
    for (const c of [0, 1, 2, 3]) {
      // The seat's payoff is a sum over its own card, each term depending only on the four
      // information sets with that card, and a best response can be taken pure, so trying all
      // 2^4 pure choices per card covers every deviation.
      const keys = KUHN_HISTORIES.filter((h) => K.toAct(h) === seat).map((h) => K.infoKey(seat, c, h));
      for (let m = 0; m < 1 << keys.length; m++) {
        const dev = { ...K.EQUILIBRIUM };
        keys.forEach((k, i) => (dev[k] = (m >> i) & 1));
        const v = K.expected(dev)[seat];
        assert.ok(v <= base[seat] + 1e-12, `seat ${seat + 1} with ${K.RANKS[c]} gains ${v - base[seat]}`);
      }
    }
});

test("Kuhn-3: hint facts about the strategy hold", () => {
  for (const c of [0, 1, 2, 3]) assert.equal(K.aggressive(K.EQUILIBRIUM, 0, c, ""), 0); // seat 1 never opens
  // K calls only after the other player has folded.
  for (const h of ["b", "bk", "cb", "cbk", "ccb", "ccbk"]) assert.equal(K.aggressive(K.EQUILIBRIUM, K.toAct(h), 2, h), 0, h);
  const r = rng(3);
  for (let i = 0; i < 2000; i++) {
    const d = K.deals()[i % 24];
    let h = "";
    while (K.toAct(h) >= 0) {
      const a = K.botAction(K.toAct(h), d[K.toAct(h)], h, r);
      assert.ok(K.legal(h).includes(a));
      h += a;
    }
  }
});

/* ---------- Leduc ---------- */

test("Leduc: round structure matches the Lean model and payoffs are zero-sum", () => {
  const ends = [];
  const walk = (h) => (L.toAct(h) < 0 ? ends.push(h) : L.legal(h).forEach((a) => walk(h + a)));
  walk("");
  assert.deepEqual(ends.filter((h) => !h.endsWith("f")).sort(), ["bk", "brk", "cbk", "cbrk", "cc"]);
  // Stakes after round 1 (R1End.stake): cc 1, bk/cbk 3, brk/cbrk 5.
  const stake = (h) => [...h].reduce((s, a) => L.apply(s, a), L.newHand([0, 1, 2])).put;
  assert.deepEqual(stake("cc"), [1, 1]);
  assert.deepEqual(stake("bk"), [3, 3]);
  assert.deepEqual(stake("cbrk"), [5, 5]);
  // Round 2 bets are 4: bet, raise, call after cc → 9 each.
  assert.deepEqual(stake("ccbrk"), [9, 9]);
  // A pair with the board wins; equal ranks split.
  const s = [..."cccc"].reduce((x, a) => L.apply(x, a), L.newHand([0, 2, 0]));
  assert.ok(s.over);
  assert.deepEqual(L.result(s), [1, -1]);
  const t = [..."cccc"].reduce((x, a) => L.apply(x, a), L.newHand([1, 1, 2]));
  assert.deepEqual(L.result(t), [0, 0]);
  // Fold: the folder loses what they put in.
  const f = [..."brf"].reduce((x, a) => L.apply(x, a), L.newHand([0, 1, 2]));
  assert.deepEqual(L.result(f), [-3, 3]);
});

test("Leduc: a pair with the board cannot lose; the bot only plays legal moves", () => {
  for (const r of [0, 1, 2]) assert.deepEqual(L.odds(r, r), { win: 1, tie: 0 });
  const random = rng(11);
  for (let g = 0; g < 3000; g++) {
    let s = L.newHand([...L.DECK].sort(() => random() - 0.5).slice(0, 3));
    while (L.actor(s) >= 0) {
      const a = L.botAction(s, random);
      assert.ok(L.legal(s.hist[s.round]).includes(a));
      s = L.apply(s, a);
    }
    const r = L.result(s);
    assert.equal(r[0] + r[1], 0);
  }
});

/* ---------- Claim duel ---------- */

test("Claim duel: matrix matches the Lean sanity check and the equilibrium makes both sides indifferent", () => {
  assert.deepEqual(C.claimMatrix({ p: 1, q: 5, gain: 2, penalty: 3 }), [[2, 5], [10, -7]]);
  for (const P of C.PRESETS) {
    const eq = C.claimEquilibrium(P);
    assert.ok(eq.punishable);
    assert.ok(eq.bluff > 0 && eq.bluff < 1);
    const A = C.claimMatrix(P);
    // Claimant indifferent between Honest and Bluff against the challenge rate…
    const row = (i) => (1 - eq.challenge) * A[i][0] + eq.challenge * A[i][1];
    assert.ok(Math.abs(row(0) - row(1)) < 1e-9);
    assert.ok(Math.abs(row(0) - eq.scaledValue) < 1e-9);
    // …and the challenger indifferent between Accept and Challenge against the bluff rate.
    // Behaviourally, Bluff row weight = q/(q−p) · P(bluff | no role) · (q−p)/q, i.e. weight x on Bluff = bluff.
    const col = (j) => (1 - eq.bluff) * A[0][j] + eq.bluff * A[1][j];
    assert.ok(Math.abs(col(0) - col(1)) < 1e-9);
    // Unscaled per-round expectation of the behavioural strategies equals the value.
    const { p, q } = P;
    const exp = (p / q) * ((1 - eq.challenge) * P.gain + eq.challenge * (P.gain + P.penalty)) + (1 - p / q) * eq.bluff * ((1 - eq.challenge) * P.gain - eq.challenge * P.penalty);
    assert.ok(Math.abs(exp - eq.value) < 1e-9);
  }
});

/* ---------- Claim cards ---------- */

test("Claim cards: rules", () => {
  const s = C.newGame(rng(1), 0);
  s.hands = [2, 0];
  const bluff = C.playTurn(s, "claim0", true, rng(2));
  assert.equal(bluff.event, "caught-bluff");
  assert.deepEqual(bluff.state.lives, [1, 2]);
  assert.deepEqual(bluff.state.coins, [0, 0]);
  const t = structuredClone(s);
  t.hands = [0, 2];
  const truth = C.playTurn(t, "claim0", true, rng(2));
  assert.equal(truth.event, "caught-challenger");
  assert.deepEqual(truth.state.lives, [2, 1]);
  assert.deepEqual(truth.state.coins, [3, 0]);
  const u = structuredClone(s);
  u.coins = [0, 1];
  const steal = C.playTurn(u, "claim1", false, rng(2));
  assert.deepEqual(steal.state.coins, [1, 0]);
  assert.equal(steal.state.hands.length, 2);
  assert.equal(steal.state.deck.length + 2, 6);
});

test("Claim cards: the honest bot never bluffs, and the bluffing strategy beats it over many games", () => {
  const r = rng(5);
  for (let i = 0; i < 2000; i++) {
    const s = C.newGame(r, 0);
    s.coins = [Math.floor(r() * 7), Math.floor(r() * 7)];
    const a = C.chooseAction("honest", s, r);
    if (a !== "work") assert.equal(s.hands[0], +a.slice(5));
  }
  const vsHonest = C.simulate("bluffer", "honest", 4000, rng(42));
  const vsMixed = C.simulate("bluffer", "mixed", 4000, rng(43));
  const fair = C.simulate("honest", "honest", 4000, rng(44));
  assert.ok(vsHonest > 0.56, `bluffer vs honest ${vsHonest}`);
  assert.ok(vsMixed < 0.55, `bluffer vs mixed ${vsMixed}`);
  assert.ok(Math.abs(fair - 0.5) < 0.04, `honest mirror ${fair}`);
});

/* ---------- Standoff ---------- */

test("Standoff: payoffs match the Lean model and are zero-sum", () => {
  for (const a of [0, 1, 2]) for (const b of [0, 1, 2]) for (const c of [0, 1, 2]) assert.equal(S.payoffs([a, b, c]).reduce((x, y) => x + y, 0), 0);
  // Player 2 attacks player 1 with attackRight (1); player 3 with attackLeft (0).
  assert.deepEqual(S.survivors([2, 1, 2]), [false, true, true]);
  assert.deepEqual(S.survivors([2, 2, 0]), [false, true, true]);
  assert.deepEqual(S.payoffs([2, 2, 2]), [0, 0, 0]);
  assert.deepEqual(S.payoffs([0, 2, 2]), [1, -2, 1]); // all-hold is not Nash: +1 > 0
});

test("Standoff: the mediator's distribution is a non-product correlated equilibrium worth 0", () => {
  for (const i of [0, 1, 2]) {
    let v = 0;
    for (const m of S.MEDIATOR) v += m.weight * S.payoffs(m.acts)[i];
    assert.equal(v, 0);
    for (const told of new Set(S.MEDIATOR.map((m) => m.acts[i])))
      for (const a of [0, 1, 2]) assert.ok(S.deviationValue(i, told, a) <= S.deviationValue(i, told, told), `${i} ${told} ${a}`);
  }
  // Non-product: (0,0,0) and (1,1,1) are possible but (0,1,…) is not, though each marginal mixes 0 and 1.
  assert.ok(!S.MEDIATOR.some((m) => m.acts[0] !== m.acts[1]));
  const r = rng(9);
  for (let i = 0; i < 500; i++) assert.ok([0, 1, 2].includes(S.botChoice(i % 3, [1, 0, 2], r)));
});

/* ---------- Flowers and a skull ---------- */

const randomStack = (r) => {
  const out = [];
  const n = 1 + Math.floor(r() * 4);
  let skull = false;
  for (let i = 0; i < n; i++) {
    const s = !skull && r() < 0.3;
    skull ||= s;
    out.push(s ? D.SKULL : D.FLOWER);
  }
  return out;
};

test("Discs: forced lines from the hint", () => {
  const r = rng(17);
  for (let i = 0; i < 3000; i++) {
    const own = randomStack(r);
    const other = randomStack(r);
    const bid = 1 + Math.floor(r() * (own.length + other.length));
    const res = D.resolveChallenge(own, other, bid);
    // Skull-free own stack and bid ≤ own stack: always a point.
    if (!own.includes(D.SKULL) && bid <= own.length) assert.ok(res.success);
    // Skull in own stack: always fails.
    if (own.includes(D.SKULL)) assert.ok(!res.success);
  }
});

test("Discs: bot plays only legal moves and games end", () => {
  const r = rng(23);
  const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  for (let g = 0; g < 300; g++) {
    let s = D.newGame(g % 2);
    let steps = 0;
    while (s.winner < 0 && steps++ < 500) {
      if (s.reveal) {
        s = D.nextRound(s);
        continue;
      }
      const m = D.botMove(s, r);
      assert.ok(D.legal(s).some((x) => same(x, m)), JSON.stringify(m));
      s = D.apply(s, m, r);
    }
    assert.ok(s.winner >= 0);
  }
});
