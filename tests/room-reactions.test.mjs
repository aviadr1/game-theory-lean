import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { rng, range } from "../site/rooms/kit.mjs";
import { roomGroups } from "../site/rooms/index.mjs";
import * as bluff from "../site/rooms/reactions-bluff.mjs";
import * as war from "../site/rooms/reactions-counter.mjs";
import * as bomb from "../site/rooms/reactions-bomb.mjs";

const group = roomGroups.find(([name]) => name === "Bluffs, counters and bombs");

test("the group registers all seven games with existing sources", () => {
  assert.ok(group);
  assert.deepEqual(group[1].map((g) => g.id), [
    "bluff-pass", "bluff-chain", "counter-war", "counter-war-super", "counter-stack", "bomb-draw", "bomb-skip",
  ]);
  for (const g of group[1]) {
    assert.ok(readFileSync(new URL("../" + g.source, import.meta.url)));
    // original presentation: no commercial card names
    assert.doesNotMatch(g.name + g.rules, /neigh|kitten|nope|defuse|cockroach|unicorn/i, g.id);
  }
});

// ---------- one pass ----------

test("one pass: payoffs match Games/CockroachPoker/Rules.lean", () => {
  // rows truth/lie, columns call true/false
  assert.equal(bluff.passerPayoff(false, true), -1);
  assert.equal(bluff.passerPayoff(false, false), 1);
  assert.equal(bluff.passerPayoff(true, true), 1);
  assert.equal(bluff.passerPayoff(true, false), -1);
});

test("one pass: 50/50 is worth 0 whatever the other side does, and no pure strategy is safe", () => {
  for (const x of [0, 0.2, 0.5, 0.9, 1]) {
    assert.equal(Math.abs(bluff.expectedPayoff(0.5, x)), 0);
    assert.equal(Math.abs(bluff.expectedPayoff(x, 0.5)), 0);
  }
  // expectedPayoff agrees with the payoff matrix
  for (const p of [0, 0.3, 1])
    for (const q of [0, 0.6, 1]) {
      const e = (1 - p) * q * bluff.passerPayoff(false, true) + (1 - p) * (1 - q) * bluff.passerPayoff(false, false) +
        p * q * bluff.passerPayoff(true, true) + p * (1 - q) * bluff.passerPayoff(true, false);
      assert.ok(Math.abs(e - bluff.expectedPayoff(p, q)) < 1e-12);
    }
  // any other lie rate p loses |1 − 2p| to the best response (hint claim)
  for (const p of [0, 0.25, 0.4, 0.6, 1]) {
    const best = Math.min(bluff.expectedPayoff(p, 0), bluff.expectedPayoff(p, 1));
    assert.ok(Math.abs(-best - bluff.exploitGain(p)) < 1e-12);
    assert.ok(bluff.exploitGain(p) > 0);
  }
});

test("one pass: the exploiting computer best-responds to a clear bias and mixes otherwise", () => {
  const r = rng(7);
  // you lie 9 of 10 times: the computer calls "false"
  assert.equal(bluff.computerCallsTrue({ exploit: true, passes: 10, lies: 9 }, r), false);
  assert.equal(bluff.computerCallsTrue({ exploit: true, passes: 10, lies: 1 }, r), true);
  // you call "true" too often: the computer lies
  assert.equal(bluff.computerLies({ exploit: true, calls: 10, trueCalls: 9 }, r), true);
  assert.equal(bluff.computerLies({ exploit: true, calls: 10, trueCalls: 2 }, r), false);
  // without exploit, or without evidence, it mixes about 50/50
  let lies = 0;
  for (let i = 0; i < 4000; i++) if (bluff.computerLies({ exploit: false, calls: 10, trueCalls: 10 }, r)) lies++;
  assert.ok(Math.abs(lies / 4000 - 0.5) < 0.03, String(lies));
  assert.equal(bluff.bias(5, 5), 0); // fewer than 6 rounds: no evidence
});

// ---------- chain ----------

test("chain: passes only go to players who have not seen the card, and the last must call", () => {
  let r = bluff.newRound(0, "Beetle");
  assert.deepEqual(bluff.passTargets(r), [1, 2]);
  r = bluff.pass(r, 2, "Moth");
  assert.equal(r.receiver, 2);
  assert.deepEqual(bluff.passTargets(r), [1]);
  assert.ok(bluff.canPassOn(r));
  r = bluff.pass(r, 1, "Beetle");
  assert.equal(r.passer, 2);
  assert.deepEqual(r.seen, [0, 2]);
  assert.ok(!bluff.canPassOn(r));
  const right = bluff.call(r, true); // claim Beetle is true
  assert.deepEqual(right.over, { callTrue: true, right: true, taker: 2 });
  const wrong = bluff.call(r, false);
  assert.equal(wrong.over.taker, 1);
});

test("chain: bots play legal rounds to the end", () => {
  const r = rng(3);
  for (let i = 0; i < 500; i++) {
    let round = bluff.newRound(i % 3, r() < 0.5 ? "Beetle" : "Moth");
    round = bluff.pass(round, bluff.chainBot.target(round, r), bluff.chainBot.claim(round.card, r));
    let steps = 0;
    while (!round.over) {
      assert.ok(++steps < 5);
      if (bluff.chainBot.passOn(round, { Beetle: 0, Moth: 0 }, r)) {
        const to = bluff.chainBot.target(round, r);
        assert.ok(bluff.passTargets(round).includes(to));
        round = bluff.pass(round, to, bluff.chainBot.claim(round.card, r));
      } else round = bluff.call(round, bluff.chainBot.callTrue(r));
    }
    assert.ok([round.passer, round.receiver].includes(round.over.taker));
  }
  assert.equal(bluff.loser([{ Beetle: 2, Moth: 2 }, { Beetle: 0, Moth: 3 }, { Beetle: 0, Moth: 0 }]), 1);
  assert.equal(bluff.loser([{ Beetle: 2, Moth: 2 }, { Beetle: 0, Moth: 0 }, { Beetle: 0, Moth: 0 }]), -1);
});

// ---------- counter wars ----------

test("counter war: minimax agrees with the proved rule b ≤ a", () => {
  for (const a of range(7))
    for (const b of range(7)) assert.equal(war.ownerWins(war.warStart(a, b)), war.counterWarRule(a, b), `${a},${b}`);
  // sanity values from Games/UnstableUnicorns/NeighWar.lean
  assert.equal(war.ownerWins(war.warStart(0, 0)), true);
  assert.equal(war.ownerWins(war.warStart(0, 1)), false);
  assert.equal(war.ownerWins(war.warStart(2, 2)), true);
  assert.equal(war.ownerWins(war.warStart(3, 1, 0, 1)), false);
});

test("counter war with final counters: minimax agrees with the catalog condition", () => {
  for (const a of range(6))
    for (const b of range(6))
      for (const sa of range(3))
        for (const sb of range(3))
          assert.equal(war.ownerWins(war.warStart(a, b, sa, sb)), war.finalWarRule(a, b, sa, sb), `${a},${b},${sa},${sb}`);
});

test("counter wars: the mid-exchange rule in the hint matches minimax, and the bot is legal and optimal", () => {
  const seen = new Set();
  function walk(s) {
    const key = JSON.stringify([s.a, s.b, s.sa, s.sb, s.turn, s.over]);
    if (seen.has(key)) return;
    seen.add(key);
    if (s.over !== null) {
      assert.deepEqual(war.warMoves(s), []);
      return;
    }
    const meFirst = s.turn === "first";
    assert.equal(war.ownerWins(s) === meFirst, war.answererWins(s), key);
    const m = war.warBest(s);
    assert.ok(war.warMoves(s).includes(m));
    if (war.answererWins(s)) assert.equal(war.ownerWins(war.warPlay(s, m)) === meFirst, true, key);
    for (const mv of war.warMoves(s)) walk(war.warPlay(s, mv));
  }
  for (const a of range(5)) for (const b of range(5)) for (const sa of range(3)) for (const sb of range(3)) walk(war.warStart(a, b, sa, sb));
  assert.throws(() => war.warPlay(war.warStart(0, 0), "counter"));
});

// ---------- reaction stack ----------

function explore(config, cap = 400) {
  // Every sequence of choices; returns the set of end phases/outcomes reached.
  const ends = new Set();
  let nodes = 0;
  function go(s, depth) {
    assert.ok(depth < cap, "chain too long for " + JSON.stringify(config));
    assert.ok(++nodes < 200000);
    if (s.phase === "done") return ends.add(s.outcome ? "resolves" : "cancelled");
    if (s.phase === "loop") return ends.add("loop");
    if (war.asking(s) !== null) {
      go(war.chainStep(s, "counter"), depth + 1);
      go(war.chainStep(s, "pass"), depth + 1);
    } else go(war.chainStep(s), depth + 1);
  }
  go(war.newChain(config), 0);
  return ends;
}
const subsets = [[], ["Echo"], ["Tax"], ["Mirror"], ["Echo", "Tax"], ["Echo", "Mirror"], ["Tax", "Mirror"], ["Echo", "Tax", "Mirror"]];

test("reaction stack: with Mirrors on at most one side, every choice sequence terminates (hands up to 2)", () => {
  let configs = 0,
    loops = 0;
  for (const p0 of subsets)
    for (const p1 of subsets)
      for (const p2 of subsets)
        for (const h of range(27).map((i) => [i % 3, Math.floor(i / 3) % 3, Math.floor(i / 9)])) {
          const config = { hands: h, passives: [p0, p1, p2] };
          const ends = explore(config);
          const mirrorA = p0.includes("Mirror"),
            mirrorB = p1.includes("Mirror") || p2.includes("Mirror");
          if (!(mirrorA && mirrorB)) assert.ok(!ends.has("loop"), JSON.stringify(config));
          if (ends.has("loop")) loops++;
          configs++;
        }
  assert.equal(configs, 512 * 27);
  assert.ok(loops > 0);
});

test("reaction stack: the two-Mirror preset loops and the others resolve; same choices, same outcome", () => {
  const run = (config) => {
    let s = war.newChain(config);
    for (let i = 0; i < 500 && (s.phase === "react" || s.phase === "triggers"); i++)
      s = war.chainStep(s, war.asking(s) === null ? undefined : war.stackBot(s));
    return s;
  };
  assert.equal(run(war.PRESETS.loop).phase, "loop");
  for (const k of ["quiet", "mirror"]) {
    const a = run(war.PRESETS[k]),
      b = run(war.PRESETS[k]);
    assert.equal(a.phase, "done");
    assert.deepEqual(a, b);
  }
  // the Mirror owner always gets their card through when everyone always counters
  assert.equal(run(war.PRESETS.mirror).outcome, true);
});

// ---------- bomb deck ----------

test("draw only: the first player draws the bomb with probability ⌈n/2⌉/n", () => {
  for (let n = 1; n <= 20; n++) {
    const exact = range(n).filter(bomb.firstDrawsBomb).length / n;
    assert.equal(exact, bomb.firstPlayerBombOdds(n));
    assert.equal(bomb.firstPlayerBombOdds(n), Math.ceil(n / 2) / n);
  }
  const hits = bomb.simulateDraws(5, 20000, rng(11));
  assert.ok(Math.abs(hits / 20000 - 0.6) < 0.02, String(hits));
});

test("skips: the DP value is consistent and reduces to the draw-only odds without skips", () => {
  for (let k = 1; k <= 12; k++) {
    // without skips, the mover wins iff the bomb is at an odd (0-based) position
    const v = bomb.skipValue(k, 0, 0).value;
    assert.ok(Math.abs(v - (1 - bomb.firstPlayerBombOdds(k))) < 1e-12, String(k));
    for (let s = 0; s <= 3; s++)
      for (let t = 0; t <= 3; t++) {
        const x = bomb.skipValue(k, s, t);
        assert.ok(x.value >= 0 && x.value <= 1);
        assert.equal(x.value, Math.max(x.draw, x.skip ?? -1));
        if (s === 0) assert.equal(bomb.bestAction(k, s, t), "draw");
        // more skips never hurt the mover
        if (s < 3) assert.ok(bomb.skipValue(k, s + 1, t).value >= x.value - 1e-12);
      }
  }
});

test("skips: the pattern stated in the hint holds on the computed range", () => {
  for (let k = 1; k <= 10; k++)
    for (let s = 0; s <= 3; s++)
      for (let t = 0; t <= 3; t++)
        assert.equal(bomb.bestAction(k, s, t) === "skip", s > t && k <= s - t, `${k},${s},${t}`);
});

test("skips: simulated optimal play matches the DP value", () => {
  const r = rng(5);
  const [n, s0, s1] = [6, 2, 1];
  let wins = 0;
  const N = 20000;
  for (let i = 0; i < N; i++) {
    const bombAt = Math.floor(r() * n);
    let drawn = 0, turn = 0;
    const skips = [s0, s1];
    for (;;) {
      const m = bomb.bestAction(n - drawn, skips[turn], skips[1 - turn]);
      if (m === "skip") { skips[turn]--; turn = 1 - turn; continue; }
      if (drawn++ === bombAt) { if (turn === 1) wins++; break; }
      turn = 1 - turn;
    }
  }
  assert.ok(Math.abs(wins / N - bomb.skipValue(n, s0, s1).value) < 0.015);
});
