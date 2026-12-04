import { test } from "node:test";
import assert from "node:assert/strict";
import { rng, range } from "../site/rooms/kit.mjs";
import * as M from "../site/rooms/tables-maps.mjs";

// ── tile-farms ──
test("tile rotation and edge matching", () => {
  assert.equal(M.rotate("TRFR", 1), "RTRF");
  assert.equal(M.rotate("TRFR", 4), "TRFR");
  const s = M.newTiles(rng(1));
  // The start tile (centre, index 12) has a field on its south edge.
  assert.ok(M.fits(s.board, 17, "FRRF"));
  assert.ok(!M.fits(s.board, 17, "TRRF"));
  assert.ok(!M.fits(s.board, 0, "FFFF"), "must touch the map");
  assert.throws(() => M.placeTile(s, 0, "FFFF", null));
});

function randomGame(seed, check) {
  const random = rng(seed);
  let { state } = M.settle(M.newTiles(random));
  while (state.deck.length) {
    let move;
    if (state.turn === 0) move = M.tileBot(state, random);
    else {
      const opts = M.placements(state.board, state.deck[0]);
      const { cell, rot } = opts[Math.floor(random() * opts.length)];
      const board = state.board.map((t, i) => (i === cell ? M.rotate(state.deck[0], rot) : t));
      const sides = M.markerOptions({ ...state, board }, cell, 1);
      move = { cell, rot, side: random() < 0.5 && sides.length ? sides[0] : null };
    }
    const tile = M.rotate(state.deck[0], move.rot);
    assert.ok(M.fits(state.board, move.cell, tile), "bot placement must be legal");
    const before = state;
    state = M.placeTile(state, move.cell, tile, move.side);
    check(before, state, move);
    state = M.settle(state).state;
  }
  return state;
}

test("tile games end with every marker legal, and new owners enter a feature only by a merge", () => {
  let merges = 0;
  for (let seed = 1; seed <= 60; seed++) {
    const end = randomGame(seed, (before, after, move) => {
      const f0 = M.features(before.board),
        f1 = M.features(after.board);
      // Group old feature pieces by the new feature they ended up in.
      const pieces = new Map();
      before.board.forEach((t, c) => t && range(4).forEach((k) => {
        const f = f1(c * 4 + k);
        if (!pieces.has(f)) pieces.set(f, new Set());
        pieces.get(f).add(f0(c * 4 + k));
      }));
      for (const [f, olds] of pieces) {
        const ownersAfter = new Set(after.markers.filter((m) => f1(m.cell * 4 + m.side) === f).map((m) => m.player));
        for (const old of olds) {
          const ownersOld = new Set(before.markers.filter((m) => f0(m.cell * 4 + m.side) === old).map((m) => m.player));
          for (const p of ownersAfter)
            if (!ownersOld.has(p)) {
              // p is new to this old piece: either a merge joined it to p's piece,
              // or p just marked the whole (previously unclaimed) feature.
              const placedHere = move.side !== null && f1(move.cell * 4 + move.side) === f;
              assert.ok(olds.size >= 2 || (placedHere && ownersOld.size === 0), `seed ${seed}`);
              if (olds.size >= 2) merges++;
            }
        }
      }
      // Each marker of the mover was placed on an unclaimed feature.
      if (move.side !== null) {
        const f = f1(move.cell * 4 + move.side);
        assert.equal(after.markers.filter((m) => f1(m.cell * 4 + m.side) === f).length, 1);
      }
    });
    assert.ok(end.left.every((n) => n >= 0 && n <= M.MARKERS));
    const sc = M.scores(end.board, end.markers);
    assert.ok(sc.every((x) => Number.isInteger(x) && x >= 0));
  }
  assert.ok(merges > 0, "random games should exercise merges");
});

test("tile scoring gives the feature to the majority", () => {
  const board = Array(25).fill(null);
  board[12] = "TFFF";
  board[7] = "FFTF"; // town south meets the start tile's town north
  const markers = [{ cell: 12, side: 0, player: 0 }];
  assert.deepEqual(M.scores(board, markers), [4, 0]);
  assert.deepEqual(M.scores(board, [...markers, { cell: 7, side: 2, player: 1 }]), [4, 4]);
});

// ── route-cut ──
function bruteCut(owner, s, t) {
  const free = range(M.ROUTES.length).filter((i) => owner[i] === null);
  let best = Infinity;
  for (let mask = 0; mask < 1 << free.length; mask++) {
    const o = [...owner];
    let cost = 0;
    free.forEach((i, k) => mask & (1 << k) && ((o[i] = 1), (cost += M.ROUTES[i][2])));
    if (cost < best && M.shortest(o, s, t).cost === Infinity) best = cost;
  }
  return best;
}
test("max-flow min cut equals brute force over all blocking sets", () => {
  const random = rng(7);
  const owner = M.ROUTES.map(() => null);
  // Brute force over 2^19 sets is slow, so fix a few routes first to shrink it.
  for (const [s, t] of [[0, 9], [3, 8], [1, 7]]) {
    const o = owner.map((x, i) => (i < 8 ? (random() < 0.5 ? 0 : 1) : null));
    const mc = M.minCut(o, s, t);
    assert.equal(mc.value, bruteCut(o, s, t), `${s}-${t}`);
    if (mc.value < Infinity) {
      // The reported cut really disconnects and costs exactly the flow.
      const o2 = [...o];
      mc.cut.forEach((i) => (o2[i] = 1));
      assert.equal(M.shortest(o2, s, t).cost, Infinity);
      assert.equal(mc.cut.reduce((x, i) => x + M.ROUTES[i][2], 0), mc.value);
    }
  }
  // Untouched map: cut value equals the sum over the reported cut, and the cut separates.
  for (let s = 0; s < 10; s++)
    for (let t = s + 1; t < 10; t++) {
      const mc = M.minCut(owner, s, t);
      const o2 = [...owner];
      mc.cut.forEach((i) => (o2[i] = 1));
      assert.equal(M.shortest(o2, s, t).cost, Infinity);
      assert.equal(mc.cut.reduce((x, i) => x + M.ROUTES[i][2], 0), mc.value);
    }
});

test("Dijkstra agrees with Floyd–Warshall", () => {
  const n = M.CITIES.length;
  const d = range(n).map((i) => range(n).map((j) => (i === j ? 0 : Infinity)));
  for (const [a, b, l] of M.ROUTES) d[a][b] = d[b][a] = Math.min(d[a][b], l);
  for (let k = 0; k < n; k++) for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) d[i][j] = Math.min(d[i][j], d[i][k] + d[k][j]);
  const free = M.ROUTES.map(() => null);
  for (let s = 0; s < n; s++) for (let t = 0; t < n; t++) assert.equal(M.shortest(free, s, t).cost, d[s][t]);
});

test("route games: blocker bot only claims legal routes and every game ends", () => {
  const wins = [0, 0];
  for (let seed = 1; seed <= 40; seed++) {
    const random = rng(seed);
    let st = M.newRoute(random);
    let guard = 0;
    while (!M.routeOver(st)) {
      const moves = M.routeMoves(st, st.turn);
      // Connector: follow its cheapest path when it can, else any affordable route.
      const path = M.shortest(st.owner, st.s, st.t).path.filter((i) => moves.includes(i));
      const m = st.turn === 1 ? M.blockerMove(st) : random() < 0.8 && path.length ? path[0] : moves[Math.floor(random() * moves.length)];
      assert.ok(moves.includes(m));
      st = M.claim(st, m);
      assert.ok(st.trains.every((x) => x >= 0));
      assert.ok(++guard <= M.ROUTES.length);
    }
    wins[M.routeWinner(st)]++;
  }
  assert.ok(wins[0] > 0 && wins[1] > 0, `both sides can win: ${wins}`);
});

// ── sprouts-draw ──
const line = (a, b, steps = 20) => range(steps + 1).map((k) => ({ x: a.x + ((b.x - a.x) * k) / steps, y: a.y + ((b.y - a.y) * k) / steps }));
test("sprouts: a simple line between two spots is legal and adds a spot", () => {
  const s = M.newSprouts(2);
  const [A, B] = s.spots;
  const r = M.checkCurve(s, [A, { x: A.x + 60, y: (A.y + B.y) / 2 }, B].flatMap((p, i, arr) => (i ? line(arr[i - 1], p).slice(1) : [p])));
  assert.ok(r.ok, r.reason);
  const s2 = M.applyCurve(s, r);
  assert.equal(s2.spots.length, 3);
  assert.deepEqual(s2.spots.map((x) => x.lives), [2, 2, 1]);
  assert.equal(M.totalLives(s2), M.totalLives(s) - 1);
  assert.equal(s2.curves.length, 2);
});

test("sprouts: crossing a line, passing through a spot and a 4th line are rejected", () => {
  let s = M.newSprouts(4); // spots top, right, bottom, left
  const [T, R, Bm, L] = s.spots;
  const r1 = M.checkCurve(s, line(T, Bm, 40)); // straight down through the empty centre
  assert.ok(r1.ok, r1.reason);
  s = M.applyCurve(s, r1);
  // Left → right, bending below the new middle spot: it must cross the vertical line.
  const below = (p) => ({ x: p.x, y: p.y + 30 });
  const r2 = M.checkCurve(s, [...line(L, below(L), 5), ...line(below(L), below(R), 40).slice(1), ...line(below(R), R, 5).slice(1)]);
  assert.equal(r2.ok, false);
  assert.match(r2.reason, /cross/);
  // Through a spot: from left to top passing exactly over the new middle spot.
  const mid = s.spots[4];
  const r3 = M.checkCurve(s, [...line(L, mid, 20), ...line(mid, T, 20).slice(1)]);
  assert.equal(r3.ok, false);
  // Lives: a loop needs 2 lives; the new spot has 1.
  const loop = [mid, { x: mid.x + 40, y: mid.y - 20 }, { x: mid.x + 40, y: mid.y + 20 }, mid].flatMap((p, i, arr) => (i ? line(arr[i - 1], p).slice(1) : [p]));
  assert.match(M.checkCurve(s, loop).reason, /at most 3/);
});

test("sprouts: a loop on a fresh spot is legal and the game-end test is sound", () => {
  const s = M.newSprouts(1 + 1);
  const A = s.spots[0];
  const loop = [A, { x: A.x + 50, y: A.y + 10 }, { x: A.x + 50, y: A.y + 60 }, { x: A.x - 10, y: A.y + 50 }, A].flatMap((p, i, arr) => (i ? line(arr[i - 1], p).slice(1) : [p]));
  const r = M.checkCurve(s, loop);
  assert.ok(r.ok, r.reason);
  const s2 = M.applyCurve(s, r);
  assert.equal(s2.spots[0].lives, 1);
  assert.equal(M.surelyOver(s2), false);
  // Sound: when surelyOver says yes, no spot can loop and no two spots can be joined.
  const dead = { ...s2, spots: s2.spots.map((x, i) => ({ ...x, lives: i === 0 ? 1 : 0 })) };
  assert.equal(M.surelyOver(dead), true);
  assert.equal(M.checkCurve(dead, loop).ok, false);
});

test("sprouts: segment contact test counts touches but not shared endpoints", () => {
  const P = (x, y) => ({ x, y });
  assert.ok(M.crosses(P(0, 0), P(10, 10), P(0, 10), P(10, 0)));
  assert.ok(M.crosses(P(0, 5), P(5, 5), P(5, 0), P(5, 10)), "a vertex touching a line counts");
  assert.ok(!M.crosses(P(0, 0), P(5, 5), P(5, 5), P(10, 0)), "a shared endpoint does not");
  assert.ok(M.crosses(P(0, 0), P(5, 0), P(0, 0), P(9, 0)), "overlap from a shared endpoint counts");
  assert.ok(!M.crosses(P(0, 0), P(1, 1), P(3, 0), P(4, 1)));
});
