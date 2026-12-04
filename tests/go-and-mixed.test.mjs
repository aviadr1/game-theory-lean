import assert from "node:assert/strict";
import { classicBoards } from "../site/classic-boards.mjs";
import {
  handGames,
  pokerPolicy,
  pokerResult,
  randomChoice,
} from "../site/hand-games.mjs";
const ids = (n) => Array.from({ length: n }, (_, i) => i);
let seed = 1709;
const rng = () => {
  seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
  return seed / 2 ** 32;
};
const around = ids(25).map((i) =>
  ids(25).filter(
    (j) =>
      Math.abs((i % 5) - (j % 5)) + Math.abs(((i / 5) | 0) - ((j / 5) | 0)) ===
      1,
  ),
);
function blob(c, i) {
  const seen = new Set([i]),
    touch = new Set();
  for (const at of seen)
    for (const j of around[at]) {
      if (c[j] === c[i]) seen.add(j);
      else touch.add(c[j]);
    }
  return [seen, touch];
}
function area(b) {
  let score = 0,
    done = new Set();
  for (let i = 0; i < 25; i++) {
    if (b[i]) score += b[i];
    else if (!done.has(i)) {
      const [region, colors] = blob(b, i);
      for (const j of region) done.add(j);
      if (colors.size === 1) score += region.size * [...colors][0];
    }
  }
  return score;
}
function goOptions(c, t, history) {
  const moves = new Map();
  for (let m = 0; m < 25; m++) {
    if (c[m]) continue;
    const trial = c.with(m, t);
    for (const i of around[m].filter((i) => trial[i] === -t)) {
      const [stones, colors] = blob(trial, i);
      if (!colors.has(0)) for (const j of stones) trial[j] = 0;
    }
    if (blob(trial, m)[1].has(0) && !history.has(trial.join(",")))
      moves.set(m, trial);
  }
  moves.set(25, c);
  return moves;
}
const go = classicBoards.find((g) => g.id === "go");
let checked = 0;
for (let run = 0; run < 180; run++) {
  let b = go.start(),
    c = b.slice(0, 25),
    seen = new Set([c.join(",")]),
    t = 1,
    passes = 0;
  for (let ply = 0; ply < 85; ply++) {
    assert.ok(go.result(b, t) === (passes === 2 ? Math.sign(area(c)) : null));
    if (passes === 2) break;
    const ref = goOptions(c, t, seen),
      moves = go.moves(b, t);
    assert.deepEqual(moves, [...ref.keys()]);
    const choice = go.advice(b, t);
    assert.ok(ref.has(choice.move));
    checked++;
    if (passes === 1 && area(c) * t < 0 && ref.size > 1)
      assert.notEqual(choice.move, 25);
    const action = moves[Math.floor(rng() * moves.length)];
    const next = go.play(b, action, t);
    c = ref.get(action);
    assert.deepEqual(next.board.slice(0, 25), c);
    if (action !== 25) seen.add(c.join(","));
    passes = action === 25 ? passes + 1 : 0;
    b = next.board;
    t = -t;
  }
}
console.log(
  "Go legal moves, captures, superko and pass decisions checked in",
  checked,
  "positions",
);
for (const [id, n] of [
  ["rps", 3],
  ["pennies", 2],
  ["kicks", 2],
  ["five", 5],
]) {
  const g = handGames.find((g) => g.id === id);
  const p = id === "kicks" ? [2 / 3, 1 / 3] : ids(n).map(() => 1 / n);
  const q = id === "kicks" ? [1 / 3, 2 / 3] : p;
  const target = id === "kicks" ? 2 / 3 : 0;
  for (let i = 0; i < n; i++)
    for (let j = 0; j < n; j++) {
      let v;
      if (id === "rps")
        v = [
          [0, -1, 1],
          [1, 0, -1],
          [-1, 1, 0],
        ][i][j];
      if (id === "pennies") v = i === j ? 1 : -1;
      if (id === "kicks")
        v = [
          [0, 1],
          [2, 0],
        ][i][j];
      if (id === "five")
        v = i === j ? 0 : [1, 3].includes((i - j + 5) % 5) ? 1 : -1;
      assert.equal(g.payoff(i, j), v);
    }
  for (let i = 0; i < n; i++)
    assert.ok(
      Math.abs(q.reduce((s, v, j) => s + v * g.payoff(i, j), 0) - target) <
        1e-8,
    );
  for (let j = 0; j < n; j++)
    assert.ok(
      Math.abs(p.reduce((s, v, i) => s + v * g.payoff(i, j), 0) - target) <
        1e-8,
    );
  // Integrate the actual sampler over the full unit interval using midpoint bins; all thresholds align.
  const original = Math.random;
  try {
    for (const t of [1, -1]) {
      const sample = ids(n).fill(0);
      for (let z = 0; z < 60; z++) {
        Math.random = () => (z + 0.5) / 60;
        sample[randomChoice(g, t)]++;
      }
      assert.deepEqual(
        sample,
        (t === 1 ? p : q).map((x) => x * 60),
      );
    }
  } finally {
    Math.random = original;
  }
  console.log(
    id,
    "payoffs, computer mixing and both best-response bounds pass",
  );
}
function pokerReference(h, a, b) {
  if (h === "bf") return 1;
  if (h === "xbf") return -1;
  if (["xx", "bc", "xbc"].includes(h))
    return (a > b ? 1 : -1) * (h === "xx" ? 1 : 2);
  return null;
}
function expected(p1, p2) {
  let total = 0;
  for (const a of ids(3))
    for (const b of ids(3))
      if (a !== b) {
        function visit(h, t) {
          const payoff = pokerReference(h, a, b);
          assert.equal(pokerResult(h, [a, b]), payoff);
          if (payoff !== null) return payoff;
          const opts = h.endsWith("b") ? "fc" : "xb",
            p = t === 1 ? p1(h, a) : p2(h, b);
          return (1 - p) * visit(h + opts[0], -t) + p * visit(h + opts[1], -t);
        }
        total += visit("", 1);
      }
  return total / 6;
}
const ev = expected(pokerPolicy, pokerPolicy);
assert.ok(Math.abs(ev + 1 / 18) < 1e-10);
for (const bits of ids(64)) {
  const pure = (h, c) => (bits >> (c + (h.endsWith("b") ? 3 : 0))) & 1;
  assert.ok(expected(pure, pokerPolicy) <= ev + 1e-10);
  assert.ok(expected(pokerPolicy, pure) >= ev - 1e-10);
}
console.log(
  "Kuhn: all six deals, all terminal payoffs, both seats against 64 pure policies each; value = -1/18",
);
