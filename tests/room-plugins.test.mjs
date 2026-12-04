import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { roomGroups } from "../site/rooms/index.mjs";
import * as grundy from "../site/rooms/grundy.mjs";

const plugins = roomGroups.flatMap(([, list]) => list);

test("every plug-in game follows the room contract", () => {
  const ids = new Set();
  for (const g of plugins) {
    assert.match(g.id, /^[a-z0-9-]+$/, g.id);
    assert.ok(!ids.has(g.id), "duplicate id " + g.id);
    ids.add(g.id);
    for (const key of ["name", "rules", "source", "purpose"]) assert.equal(typeof g[key], "string", `${g.id}.${key}`);
    assert.equal(typeof g.mount, "function", g.id);
    assert.ok(readFileSync(new URL("../" + g.source, import.meta.url)), g.source);
  }
});

test("the Sprague–Grundy bot always restores nim-sum 0 when it can", () => {
  const seen = new Set();
  function walk(piles) {
    const key = piles.join();
    if (seen.has(key)) return;
    seen.add(key);
    const m = grundy.winningMove(piles);
    // A winning move exists exactly when the nim-sum is nonzero (Sprague–Grundy).
    assert.equal(m !== null, grundy.nimSum(piles) !== 0, key);
    for (const next of grundy.moves(piles).map((mv) => grundy.play(piles, mv))) walk(next);
  }
  walk(grundy.start());
  // Brute-force check of the theorem on this table: the player to move wins iff nim-sum ≠ 0.
  const memo = new Map();
  const wins = (p) => {
    const k = p.join();
    if (!memo.has(k)) memo.set(k, grundy.moves(p).some((m) => !wins(grundy.play(p, m))));
    return memo.get(k);
  };
  for (const key of seen) {
    const p = key.split(",").map(Number);
    assert.equal(wins(p), grundy.nimSum(p) !== 0, key);
  }
});
