import { test } from "node:test";
import assert from "node:assert/strict";
import { rng } from "../site/rooms/kit.mjs";
import * as T from "../site/rooms/tables-cards.mjs";

const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);

test("blind-stacks: deck, deal and legal actions", () => {
  assert.equal(T.fullDeck().length, 40);
  const s = T.newStacks(rng(1));
  assert.equal(s.deck.length, 40 - 2 * T.HAND);
  assert.equal(s.clues, T.MAX_CLUES);
  const acts = T.legalActions(s);
  assert.ok(!acts.some((a) => a.type === "discard"), "no discards with full clue tokens");
  for (const a of acts.filter((x) => x.type === "clue"))
    assert.ok(s.hands[1].some((c) => (a.kind === "colour" ? c.c === a.x : c.v === a.x)), "clue must touch a card");
});

test("blind-stacks: clues only ever narrow knowledge truthfully", () => {
  for (let seed = 1; seed <= 40; seed++) {
    let s = T.newStacks(rng(seed));
    const r = rng(seed * 31);
    while (!s.over) {
      const acts = T.legalActions(s);
      s = T.apply(s, acts[Math.floor(r() * acts.length)]).state;
      for (const hand of s.hands)
        for (const card of hand) assert.ok(T.possible(card).some(([c, v]) => c === card.c && v === card.v));
      assert.ok(s.mistakes <= T.MAX_MISTAKES && s.clues >= 0 && s.clues <= T.MAX_CLUES);
    }
    assert.ok(T.score(s) >= 0 && T.score(s) <= 25);
  }
});

test("blind-stacks: apply does not mutate, playing scores and mistakes count", () => {
  const s = T.newStacks(rng(5));
  const copy = structuredClone(s);
  const { state } = T.apply(s, { type: "play", slot: 0 });
  assert.ok(same(s, copy));
  const card = s.hands[0][0];
  if (T.isPlayable(card, s.stacks)) assert.equal(T.score(state), 1);
  else assert.equal(state.mistakes, 1);
  assert.equal(state.turn, 1);
  assert.equal(state.hands[0].length, T.HAND);
});

test("blind-stacks: the heuristic partner is legal, never makes a mistake, and games end", () => {
  let total = 0;
  for (let seed = 1; seed <= 150; seed++) {
    let s = T.newStacks(rng(seed));
    let turns = 0;
    while (!s.over) {
      const a = T.botAction(s);
      assert.ok(T.legalActions(s).some((x) => same(x, a)), "illegal bot action " + JSON.stringify(a));
      s = T.apply(s, a).state;
      assert.equal(s.mistakes, 0);
      assert.ok(++turns < 200);
    }
    total += T.score(s);
  }
  assert.ok(total / 150 > 8, "average " + total / 150);
});

test("word-race: outcome probabilities sum to 1 and safe clues never miss", () => {
  for (let a = 1; a <= 9; a++)
    for (let c = 1; c <= 9; c++)
      for (const risky of [false, true]) {
        const outs = T.clueOutcomes(a, 8, c, risky);
        assert.ok(Math.abs(outs.reduce((s, o) => s + o.p, 0) - 1) < 1e-12);
        if (!risky) assert.equal(outs.length, 1);
        if (c <= T.SAFE) assert.equal(outs.length, 1);
      }
});

test("word-race: safe-clue threshold ceil(a/k) ≤ ceil(b/k) matches the exact solver", () => {
  for (let k = 1; k <= 10; k++)
    for (let a = 1; a <= 12; a++)
      for (let b = 1; b <= 12; b++) assert.equal(T.solveRace(a, b, k, false).p, T.safeWins(a, b, k) ? 1 : 0, `${a},${b},${k}`);
  const wins = T.thresholdTable(false).filter((r) => r.p === 1).map((r) => r.k);
  assert.deepEqual(wins, [3, 5, 6, 7, 9]); // the hint's claim for 9 against 8
});

test("word-race: risky values are probabilities and the best strength attains them", () => {
  for (const { k, p } of T.thresholdTable(true)) {
    assert.ok(p >= 0 && p <= 1, `${k}`);
    if (k <= T.SAFE) assert.equal(p, 0); // with k ≤ 2 risk never applies: same as safe clues
  }
  // From 9 vs 8, small bounds stay lost; risk-taking gives real comebacks for k ≥ 3.
  assert.ok(T.thresholdTable(true).filter((r) => r.k >= 3).every((r) => r.p > 0.5));
});

test("gem-race: moves are legal, tokens are conserved, beam lines replay", () => {
  for (let seed = 1; seed <= 6; seed++) {
    const { market, plan } = T.deal(rng(seed));
    assert.equal(market.length, T.MARKET);
    let s = T.newRace(market);
    for (const m of plan.line) {
      assert.ok(T.raceMoves(s).some((x) => same(x, m)));
      s = T.racePlay(s, m);
      for (const g of [0, 1, 2]) assert.ok(s.tokens[g] >= 0 && s.tokens[g] <= T.BANK);
      assert.ok(s.tokens.reduce((a, b) => a + b) <= T.CAP);
    }
    assert.ok(s.points >= T.GOAL);
    assert.equal(s.turns, plan.turns);
    const lb = T.lowerBound(T.newRace(market));
    assert.ok(lb <= plan.turns, `${lb} > ${plan.turns}`);
  }
});

test("gem-race: buying pays the discounted price and adds a discount", () => {
  let s = T.newRace([0, 6]);
  s = T.racePlay(s, { type: "take3" });
  assert.ok(T.canBuy(s, 0));
  s = T.racePlay(s, { type: "buy", id: 0 });
  assert.deepEqual(s.tokens, [0, 0, 0]);
  assert.deepEqual(s.disc, [1, 0, 0]);
  assert.deepEqual(T.price(s, 6), [0, 0, 4]);
  assert.equal(s.turns, 2);
  assert.ok(!T.raceMoves(s).some((m) => m.type === "buy" && m.id === 0));
});

test("gem-race: the counting lower bound is sound on random play", () => {
  // Any actual finish from a state takes at least lowerBound(state) further turns.
  for (let seed = 1; seed <= 30; seed++) {
    const r = rng(seed);
    const { market } = T.deal(rng(seed + 100));
    let s = T.newRace(market);
    const states = [s];
    while (s.points < T.GOAL && s.turns < 400) {
      const ms = T.raceMoves(s);
      const buys = ms.filter((m) => m.type === "buy");
      s = T.racePlay(s, buys.length && r() < 0.7 ? buys[0] : ms[Math.floor(r() * ms.length)]);
      states.push(s);
    }
    if (s.points < T.GOAL) continue;
    for (const x of states) assert.ok(T.lowerBound(x) <= s.turns - x.turns);
  }
});
