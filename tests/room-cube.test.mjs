import { test } from "node:test";
import assert from "node:assert/strict";
import * as C from "../site/rooms/cube-core.mjs";
import { rng } from "../site/rooms/kit.mjs";
import { cubeGames } from "../site/rooms/cube.mjs";

const seq = (text) => C.applyAll(C.solved(), C.parse(text));

test("move orders match the sanity checks in Games/RubiksCube/Rules.lean", () => {
  for (const f of C.FACES) assert.equal(C.order(C.quarter[f]), 4, f);
  assert.equal(C.order(seq("R U")), 105);
  assert.equal(C.order(seq("R U R' U'")), 6);
  assert.equal(C.order(seq("R U2 D' B D'")), 1260);
  assert.equal(C.MOVES.length, 18);
});

test("every move followed by its inverse is the identity", () => {
  for (const m of C.MOVES) {
    assert.ok(C.isSolved(C.apply(C.moveCube(m), C.inverseMove(m))), m);
    assert.ok(C.isSolved(C.applyAll(C.solved(), [m, m, m, m])), m + " four times");
  }
  const scramble = C.scramble(40, rng(7));
  assert.ok(C.isSolved(C.applyAll(C.applyAll(C.solved(), scramble), C.invert(scramble))));
});

test("every move preserves the three invariants, from any reachable state", () => {
  let s = C.applyAll(C.solved(), C.scramble(30, rng(3)));
  for (const start of [C.solved(), s, C.singleEdgeFlip(), C.singleCornerTwist(), C.twoEdgeSwap()])
    for (const m of C.MOVES) {
      const t = C.apply(start, m);
      assert.equal(C.edgeFlipSum(t), C.edgeFlipSum(start), m);
      assert.equal(C.cornerTwistSum(t), C.cornerTwistSum(start), m);
      assert.equal(C.parity(t.cp) ^ C.parity(t.ep), C.parity(start.cp) ^ C.parity(start.ep), m);
    }
  // Quarter turns flip both permutation parities together (the TwoEdgeSwap hint).
  for (const f of C.FACES) {
    assert.equal(C.parity(C.quarter[f].cp), 1);
    assert.equal(C.parity(C.quarter[f].ep), 1);
  }
  // The edge-flip and corner-twist hints: which turns flip edges, and the twist sums.
  for (const f of C.FACES) {
    assert.equal(C.quarter[f].eo.filter(Boolean).length, "FB".includes(f) ? 4 : 0, f);
    assert.equal(C.quarter[f].co.reduce((a, b) => a + b, 0), "UD".includes(f) ? 0 : 6, f);
  }
});

test("the impossible starts really have the wrong invariant", () => {
  assert.ok(C.legal(C.solved()) && C.legal(C.superflip()));
  assert.equal(C.edgeFlipSum(C.singleEdgeFlip()), 1);
  assert.equal(C.cornerTwistSum(C.singleCornerTwist()), 1);
  const s = C.twoEdgeSwap();
  assert.notEqual(C.parity(s.ep), C.parity(s.cp));
  for (const bad of [C.singleEdgeFlip(), C.singleCornerTwist(), C.twoEdgeSwap()]) assert.ok(!C.legal(bad));
  // They match the Lean definitions: one change in slot UF / URF / UF↔UR.
  assert.deepEqual(C.singleEdgeFlip().eo, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
  assert.deepEqual(C.singleCornerTwist().co, [1, 0, 0, 0, 0, 0, 0, 0]);
  assert.deepEqual(C.twoEdgeSwap().ep, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]);
  // Each "re-stick" cheat button turns the start into a legal (solvable) cube.
  const scrambled = (s) => C.applyAll(s, C.scramble(30, rng(9)));
  for (const [start, fix] of [
    [C.singleEdgeFlip, C.restick.flipUF],
    [C.singleCornerTwist, C.restick.untwistURF],
    [C.twoEdgeSwap, C.restick.swapUFUR],
  ]) {
    assert.ok(C.isSolved(fix(start())));
    assert.ok(C.legal(fix(scrambled(start()))));
  }
  assert.deepEqual(cubeGames.map((g) => g.id), ["cube", "cube-2", "cube-superflip", "cube-edge-flip", "cube-corner-twist", "cube-edge-swap", "cube-cross"]);
  assert.ok(cubeGames.every((g) => g.solo));
});

test("superflip: every edge flipped in place, and the 20-turn sequence in the hint solves it", () => {
  const s = C.superflip();
  assert.deepEqual(s.eo, new Array(12).fill(1));
  assert.deepEqual(s.ep, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]);
  assert.deepEqual(s.cp, [0, 1, 2, 3, 4, 5, 6, 7]);
  assert.equal(C.SUPERFLIP_20.length, 20);
  assert.ok(C.isSolved(C.applyAll(s, C.SUPERFLIP_20)));
  assert.ok(C.same(seq(C.SUPERFLIP_20.join(" ")), s));
  // Superflip commutes with every move (it is central).
  for (const m of C.MOVES) assert.ok(C.same(C.apply(s, m), C.mul(C.moveCube(m), s)), m);
});

test("facelets: solved cube has one colour per face, and turns move the right stickers", () => {
  const f = C.facelets(C.solved());
  for (let i = 0; i < 54; i++) assert.equal(f[i], Math.floor(i / 9));
  const u = C.facelets(C.moveCube("U"));
  assert.deepEqual(u.slice(18, 21), [1, 1, 1]); // front top row now shows the right face's colour
  const r = C.facelets(C.moveCube("R"));
  assert.deepEqual([r[2], r[5], r[8]], [2, 2, 2]); // up face right column now shows the front colour
  // Each colour appears exactly nine times in any state.
  const g = C.facelets(C.applyAll(C.solved(), C.scramble(25, rng(11))));
  for (let c = 0; c < 6; c++) assert.equal(g.filter((x) => x === c).length, 9);
});

test("the cross-edge puzzle: U, F, L, B (and F2) never move the down-right edge; R and D always do", () => {
  for (const m of C.MOVES) {
    const t = C.moveCube(m);
    const kept = t.ep[4] === 4 && t.eo[4] === 0;
    assert.equal(kept, !"RD".includes(m[0]), m);
  }
  // The hint's commutator brings it back.
  const t = seq("R U R' U'");
  assert.ok(t.ep[4] === 4 && t.eo[4] === 0);
  // PreserveCrossEdge statement checked on random states that have the edge home.
  for (let k = 0; k < 50; k++) {
    const s = C.applyAll(C.solved(), C.scramble(20, rng(100 + k), ["U", "F", "L", "B"]));
    assert.ok(s.ep[4] === 4 && s.eo[4] === 0);
    const after = C.apply(s, "F2");
    assert.ok(after.ep[4] === 4 && after.eo[4] === 0);
  }
});

test("simplify merges same-face turns", () => {
  assert.deepEqual(C.simplify(["R", "R"]), ["R2"]);
  assert.deepEqual(C.simplify(["R", "R'"]), []);
  assert.deepEqual(C.simplify(["U", "R", "R'", "U"]), ["U2"]);
  assert.deepEqual(C.invert(["R", "U'"]), ["U", "R'"]);
});

test("2×2×2: exact breadth-first search gives God's number 11 and the known distance counts", () => {
  const d = C.pocketDistances();
  const counts = new Array(12).fill(0);
  for (const x of d) {
    assert.ok(x <= 11);
    counts[x]++;
  }
  assert.deepEqual(counts, [1, 9, 54, 321, 1847, 9992, 50136, 227536, 870072, 1887748, 623800, 2644]);
  // pocketAdvice walks to solved in exactly the advertised number of turns.
  for (let k = 0; k < 20; k++) {
    let s = C.applyAll(C.solved(), C.scramble(18, rng(500 + k), ["U", "R", "F"]));
    let { distance } = C.pocketAdvice(s);
    for (let step = distance; step > 0; step--) {
      const a = C.pocketAdvice(s);
      assert.equal(a.distance, step);
      s = C.apply(s, a.move);
    }
    assert.ok(C.cornersSolved(s));
  }
});
