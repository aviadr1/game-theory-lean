import assert from "node:assert/strict";
import { gridGames, solver } from "../site/board-games.mjs";
import { pileGames } from "../site/pile-games.mjs";
const variants = new Map([...gridGames, ...pileGames].map((g) => [g.id, g]));
const indices = (n) => Array.from({ length: n }, (_, i) => i);
const result = (winner, edges = []) => ({ winner, edges });
const edge = (m, b, t) => [m, b, t];
const zeros = (n) => Array(n).fill(0);
const legal = (edges, prev) =>
  edges.length ? result(null, edges) : result(prev);
function gridRef(w, h, k, gravity, maker) {
  return (b, t) => {
    let winnable = false;
    // Enumerate segments by their endpoints independently of the website's line list.
    for (let a = 0; a < b.length; a++)
      for (let z = a + 1; z < b.length; z++) {
        const dx = (z % w) - (a % w),
          dy = Math.floor(z / w) - Math.floor(a / w);
        if (
          Math.max(Math.abs(dx), dy) !== k - 1 ||
          (dx && dy && Math.abs(dx) !== dy)
        )
          continue;
        const cells = indices(k).map((j) => b[a + (j * (z - a)) / (k - 1)]);
        if (cells.every((v) => v === 1)) return result(1);
        if (!maker && cells.every((v) => v === -1)) return result(-1);
        winnable ||= !cells.includes(-1);
      }
    if (maker && !winnable) return result(-1);
    const moves = [];
    for (let x = 0; x < w; x++)
      for (let y = h - 1; y >= 0; y--) {
        const i = y * w + x;
        if (b[i]) continue;
        moves.push(edge(i, b.with(i, t), -t));
        if (gravity) break;
      }
    return legal(moves, 0);
  };
}
function flipPlacements(b, t) {
  // Starting from every FRIENDLY anchor, walk outwards to empty landing sites.
  const targets = new Map();
  for (const a of indices(16).filter((i) => b[i] === t)) {
    for (const dx of [-1, 0, 1])
      for (const dy of [-1, 0, 1]) {
        if (!dx && !dy) continue;
        let x = (a % 4) + dx,
          y = (a >> 2) + dy;
        const captured = [];
        while (x >= 0 && x < 4 && y >= 0 && y < 4) {
          const i = 4 * y + x;
          if (b[i] !== -t) {
            if (!b[i] && captured.length)
              targets.set(i, [...(targets.get(i) || []), ...captured]);
            break;
          }
          captured.push(i);
          x += dx;
          y += dy;
        }
      }
  }
  return [...targets].map(([m, flips]) =>
    edge(
      m,
      b.map((v, i) => (i === m || flips.includes(i) ? t : v)),
      -t,
    ),
  );
}
function reversi(b, t) {
  const edges = flipPlacements(b, t);
  if (edges.length) return result(null, edges);
  if (flipPlacements(b, -t).length) return result(null, [edge(-1, b, -t)]);
  return result(
    Math.sign(
      b.filter((v) => v === 1).length - b.filter((v) => v === -1).length,
    ),
  );
}
function hex(b, t) {
  for (const side of [1, -1]) {
    const visited = new Set(),
      pending = indices(9).filter(
        (i) => b[i] === side && (side === 1 ? i < 3 : i % 3 === 0),
      );
    while (pending.length) {
      const a = pending.pop();
      if (visited.has(a)) continue;
      visited.add(a);
      if (side === 1 ? a >= 6 : a % 3 === 2) return result(side);
      for (const j of indices(9).filter(
        (i) => b[i] === side && !visited.has(i),
      )) {
        const x = (j % 3) - (a % 3),
          y = Math.floor(j / 3) - Math.floor(a / 3);
        if (Math.max(Math.abs(x), Math.abs(y), Math.abs(x + y)) === 1)
          pending.push(j);
      }
    }
  }
  return result(
    null,
    indices(9)
      .filter((i) => !b[i])
      .map((i) => edge(i, b.with(i, t), -t)),
  );
}
function cap(b) {
  // Rows, columns and all wrapped diagonals on the affine plane of order three.
  for (let k = 0; k < 3; k++) {
    for (const line of [
      indices(3).map((x) => 3 * k + x),
      indices(3).map((y) => 3 * y + k),
      indices(3).map((y) => 3 * y + ((k + y) % 3)),
      indices(3).map((y) => 3 * y + ((k + 3 - y) % 3)),
    ]) {
      if (line.every((i) => b[i])) return result(-1);
    }
  }
  if (b.filter(Boolean).length === 4) return result(1);
  return result(
    null,
    indices(9)
      .filter((i) => !b[i])
      .map((m) => edge(m, b.with(m, 1), 1)),
  );
}
function chomp(b, t) {
  const actions = [];
  for (let m = 1; m < 15; m++)
    if (b[m]) {
      const next = [...b];
      for (let y = (m / 5) | 0; y < 3; y++)
        for (let x = m % 5; x < 5; x++) next[5 * y + x] = 0;
      actions.push(edge(m, next, -t));
    }
  return legal(actions, -t);
}
function heaps(id) {
  return (b, t) => {
    const edges = [];
    for (const i of indices(b.length))
      for (let fin = 0; fin < b[i]; fin++) {
        const k = b[i] - fin;
        if (k > (id === "takeaway" ? 3 : id === "bachet" ? 4 : Infinity))
          continue;
        edges.push(edge([i, k], b.with(i, fin), -t));
      }
    if (id === "wythoff")
      for (let k = 1; k <= Math.min(...b); k++)
        edges.push(
          edge(
            [-1, k],
            b.map((a) => a - k),
            -t,
          ),
        );
    return legal(edges, -t);
  };
}
function sylver(b, t) {
  const edges = [];
  for (let m = 2; m < 24; m++)
    if (!b[m]) {
      const next = b.map((_, n) =>
        indices(1 + Math.floor(n / m)).some((k) => b[n - k * m]) ? 1 : 0,
      );
      edges.push(edge(m, next, -t));
    }
  return legal(edges, -t);
}
function sowing(b, t) {
  const pits = t === 1 ? [0, 1, 2] : [4, 5, 6],
    store = t === 1 ? 3 : 7;
  const route = indices(8).filter((i) => i !== (store + 4) % 8),
    edges = [];
  for (const m of pits)
    if (b[m]) {
      const n = b[m],
        next = b.with(m, 0),
        start = route.indexOf(m);
      let last;
      for (let j = 1; j <= n; j++) {
        last = route[(start + j) % 7];
        next[last]++;
      }
      if (pits.includes(last) && next[last] === 1 && next[6 - last]) {
        next[store] += next[last] + next[6 - last];
        next[last] = next[6 - last] = 0;
      }
      if (
        [0, 4].some((start) =>
          next.slice(start, start + 3).every((v) => v === 0),
        )
      ) {
        for (const s of [0, 4]) {
          next[s + 3] += next.slice(s, s + 3).reduce((a, c) => a + c, 0);
          next.fill(0, s, s + 3);
        }
      }
      edges.push(edge(m, next, last === store ? t : -t));
    }
  return legal(edges, Math.sign(b[3] - b[7]));
}
const configs = [
  ["tic-tac-toe", zeros(9), gridRef(3, 3, 3)],
  ["mini", zeros(4), gridRef(2, 2, 2)],
  ["wide", zeros(12), gridRef(4, 3, 3)],
  ["drop-practice", zeros(16), gridRef(4, 4, 4, true)],
  ["maker", zeros(9), gridRef(3, 3, 3, false, true)],
  ["hex", zeros(9), hex],
  [
    "reversi-practice",
    [0, 0, 0, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 0, 0, 0],
    reversi,
  ],
  ["chomp", Array(15).fill(1), chomp],
  ["cap", zeros(9), cap],
  ...[
    ["nim", [3, 4, 5]],
    ["takeaway", [13]],
    ["bachet", [17]],
    ["wythoff", [6, 8]],
  ].map(([id, b]) => [id, b, heaps(id)]),
  ["sowing", [2, 2, 2, 0, 2, 2, 2, 0], sowing],
  [
    "sylver",
    indices(24).map((n) =>
      indices(1 + ((n / 5) | 0)).some((k) => (n - 5 * k) % 7 === 0) ? 1 : 0,
    ),
    sylver,
  ],
  [
    "sprouts",
    [0],
    ([s], t) =>
      s === 0
        ? result(null, [edge(0, [1], -t)])
        : s === 1
          ? result(null, [edge(1, [2], -t), edge(2, [3], -t)])
          : result(-t),
  ],
];
const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
const moveKey = (m) => JSON.stringify(m);
function audit([id, initial, reference]) {
  const g = variants.get(id),
    advise = g.advice ? g.advice.bind(g) : solver(g),
    memo = new Map();
  const totals = {
    states: 0,
    decisions: 0,
    transitions: 0,
    forcedPass: 0,
    terminal: { 1: 0, 0: 0, "-1": 0 },
  };

  assert.deepEqual(g.start(), initial);
  function visit(b, t) {
    const key = t + ":" + b.join(",");
    if (memo.has(key)) return memo.get(key);
    totals.states++;
    const { winner, edges } = reference(b, t);
    assert.ok(g.result(b, t) === winner, id + " terminal " + key);
    if (winner !== null) {
      totals.terminal[winner]++;
      memo.set(key, winner);
      return winner;
    }
    totals.decisions++;
    totals.transitions += edges.length;
    const moves = g.moves(b, t);
    assert.equal(moves.length, edges.length);
    assert.equal(new Set(moves.map(moveKey)).size, edges.length);
    const choices = new Map();
    for (const [m, expected, nextT] of edges) {
      const next = g.play(b, m, t);
      assert.ok(
        next.turn === nextT && same(next.board, expected),
        id + " transition " + key,
      );
      choices.set(moveKey(m), visit(expected, nextT));
    }
    assert.ok(moves.every((m) => choices.has(moveKey(m))));
    if (moves.length === 1 && moves[0] === -1) totals.forcedPass++;
    const opt =
      t === 1 ? Math.max(...choices.values()) : Math.min(...choices.values());
    const hint = advise(b, t);
    assert.ok(
      choices.get(moveKey(hint.move)) === opt && hint.score === opt * t,
      id + " suboptimal " + key,
    );
    memo.set(key, opt);
    return opt;
  }
  const opening = visit(initial, 1);
  console.log(JSON.stringify({ id, opening, ...totals }));
}
for (const config of configs) audit(config);
