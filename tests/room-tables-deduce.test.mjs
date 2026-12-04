import { test } from "node:test";
import assert from "node:assert/strict";
import { rng } from "../site/rooms/kit.mjs";
import * as D from "../site/rooms/tables-deduce.mjs";

// ── Tunnel deduction ──
function playTunnel(seed) {
  const s = D.newTunnel(seed);
  while (!D.tunnelOver(s)) {
    const p = s.turn;
    const m = D.tunnelBot(s, p); // the bot also plays your seat (it plays honestly there)
    if (m.kind === "place") {
      const fits = D.legalCells(s.grid, s.hands[p][m.hand]);
      assert.ok(fits.includes(m.cell), "bot placed on an illegal cell");
      assert.ok(!s.broken[p], "broken player placed a tile");
    }
    if (m.kind === "break") assert.ok(m.target !== p && !s.broken[m.target]);
    if (p !== s.sab) assert.ok(!D.honestViolation({ ...m, targetGuilty: m.kind === "break" ? D.guilty(s, m.target) : undefined }), "honest bot broke the honest rule");
    D.applyTunnel(s, p, m);
  }
  return s;
}

test("tunnel: bots move legally and honest bots never lengthen the tunnel", () => {
  for (let seed = 1; seed <= 60; seed++) playTunnel(seed);
});

test("tunnel: consistent worlds match a brute-force replay of the public history", () => {
  for (let seed = 1; seed <= 60; seed++) {
    const s = playTunnel(seed);
    // Replay the history on a fresh grid and recompute each play's effect from scratch.
    const grid = D.emptyGrid();
    const lengthened = new Set(),
      bad = [];
    for (const e of s.history) {
      if (e.kind === "place") {
        const before = D.distance(grid);
        grid[e.cell] = s.grid[e.cell];
        if (D.distance(grid) > before) {
          bad.push(e.player);
          lengthened.add(e.player);
        }
      } else if (e.kind === "break" && !lengthened.has(e.target)) bad.push(e.player);
    }
    const brute = [1, 2, 3].filter((c) => bad.every((p) => p === c));
    const worlds = D.consistentWorlds(s.history, [1, 2, 3]);
    assert.deepEqual(worlds, brute, "seed " + seed);
    assert.ok(worlds.includes(s.sab), "the true world is always consistent");
    // Knowledge: a miner is known honest exactly when no consistent world makes him saboteur.
    for (const p of [1, 2, 3]) assert.equal(!worlds.includes(p), brute.every((c) => c !== p));
  }
});

test("tunnel: distance is COLS − 2 on an empty grid and a dead end in front lengthens it", () => {
  const g = D.emptyGrid();
  assert.equal(D.distance(g), D.COLS - 2);
  g[D.START + 1] = { m: 15, open: false };
  assert.ok(D.distance(g) > D.COLS - 2);
});

// ── Vote deduction ──
const pairsBrute = () => {
  const out = [];
  for (let i = 0; i < 5; i++) for (let j = i + 1; j < 5; j++) out.push((1 << i) | (1 << j));
  return out;
};

test("vote: generated histories are true of the hidden pair and certificates are sound and minimal", () => {
  const random = rng(7);
  for (let k = 0; k < 25; k++) {
    const { bad, facts } = D.generateHistory(random);
    assert.ok(facts.every((f) => D.holds(f, bad)), "history is truthful");
    const consistent = pairsBrute().filter((b) => facts.every((f) => D.holds(f, b)));
    for (let x = 0; x < 5; x++) {
      const proven = consistent.every((b) => (b >> x) & 1);
      assert.equal(D.certifies(facts, x), proven);
      const cert = D.minimalCertificate(facts, x);
      if (!proven) {
        assert.equal(cert, null);
        continue;
      }
      // Soundness: every world satisfying the certificate makes x bad.
      const sat = pairsBrute().filter((b) => cert.every((i) => D.holds(facts[i], b)));
      assert.ok(sat.every((b) => (b >> x) & 1));
      // Minimality: no smaller subset of facts proves it.
      for (let s = 0; s < 1 << facts.length; s++) {
        const chosen = facts.filter((_, i) => (s >> i) & 1);
        if (chosen.length < cert.length) assert.ok(!D.certifies(chosen, x));
      }
    }
    assert.ok(consistent.includes(bad));
  }
});

test("vote: the checker rejects a certificate that leaves a world where x is good", () => {
  const facts = [{ kind: "mission", team: [0, 1], fails: 1 }];
  assert.ok(!D.certifies(facts, 0)); // B alone could be the bad one on that team
  assert.ok(D.certifies([...facts, { kind: "check", by: 2, of: 1, says: "good" }, { kind: "check", by: 3, of: 1, says: "good" }], 0));
});

// ── Night swap ──
const worlds = D.allWorlds();

test("night: the world list is every deal with every night choice", () => {
  assert.equal(D.deals().length, 360);
  for (const w of worlds.slice(0, 200)) assert.deepEqual(D.simulate(w).final, w.final);
  // Each night is a permutation of the deal.
  for (const w of worlds) assert.deepEqual([...w.final].sort(), [...w.deal].sort());
});

test("night: with truthful reports every player's dawn card is determined", () => {
  const seen = new Map();
  for (const w of worlds) seen.set(w.reports.join("|"), w.reports);
  for (const reports of seen.values()) {
    const W = D.consistentNights(worlds, reports, false);
    assert.ok(W.length > 0);
    const known = D.determined(W);
    for (const p of [0, 1, 2]) assert.ok(known[p], "player " + p + " undetermined");
    // Brute force: determined means one value across all consistent worlds.
    for (let i = 0; i < 6; i++) assert.equal(known[i] !== null, new Set(W.map((w) => w.final[i])).size === 1);
  }
});

test("night: liar puzzles keep the true night consistent, and lying can hide cards", () => {
  const random = rng(3);
  let hidden = 0;
  for (let k = 0; k < 40; k++) {
    const pz = D.nightPuzzle(worlds, random, true);
    const W = D.consistentNights(worlds, pz.reports, true);
    assert.ok(W.includes(pz.world));
    if (D.determined(W).slice(0, 3).some((x) => x === null)) hidden++;
  }
  assert.ok(hidden > 0);
});
