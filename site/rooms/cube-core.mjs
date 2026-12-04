// Pure model of the 3×3×3 and 2×2×2 cube puzzles, with no DOM.
//
// The state is the cubie model of Games/RubiksCube/Rules.lean (Kociemba's):
// for each of the 8 corner and 12 edge *positions*, which cubie sits there
// (cp, ep) and its twist/flip (co mod 3, eo mod 2).
//   Corners: URF UFL ULB UBR DFR DLF DBL DRB (0–7)
//   Edges:   UR UF UL UB DR DF DL DB FR FL BL BR (0–11)
// mul(a, b) means "do a, then b", exactly as Cube.mul in the Lean file, and the
// six quarter-turn tables below are copied from it.

export const solved = () => ({
  cp: [0, 1, 2, 3, 4, 5, 6, 7],
  co: [0, 0, 0, 0, 0, 0, 0, 0],
  ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
  eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
});

export function mul(a, b) {
  return {
    cp: b.cp.map((i) => a.cp[i]),
    co: b.cp.map((i, k) => (a.co[i] + b.co[k]) % 3),
    ep: b.ep.map((i) => a.ep[i]),
    eo: b.ep.map((i, k) => (a.eo[i] + b.eo[k]) % 2),
  };
}

const z8 = [0, 0, 0, 0, 0, 0, 0, 0],
  z12 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
// Clockwise quarter turns, looking at the face (Games/RubiksCube/Rules.lean).
export const quarter = {
  U: { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: z8, ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: z12 },
  R: { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: z12 },
  F: { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  D: { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: z8, ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: z12 },
  L: { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: z12 },
  B: { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
};
export const FACES = ["U", "R", "F", "D", "L", "B"];

export function power(a, n) {
  let out = solved();
  for (let i = 0; i < n; i++) out = mul(out, a);
  return out;
}

// The 18 half-turn-metric moves: "U", "U2", "U'" and so on.
export const SUFFIX = ["", "2", "'"];
export const MOVES = FACES.flatMap((f) => SUFFIX.map((s) => f + s));
const table = Object.fromEntries(
  FACES.flatMap((f) => SUFFIX.map((s, k) => [f + s, power(quarter[f], k + 1)])),
);
export const moveCube = (name) => table[name];
export const apply = (state, name) => mul(state, table[name]);
export const applyAll = (state, names) => names.reduce(apply, state);
export const parse = (text) => text.trim().split(/\s+/).filter(Boolean).map((m) => m.replace("′", "'"));
export const inverseMove = (m) => (m.endsWith("2") ? m : m.endsWith("'") ? m[0] : m + "'");
export const pretty = (m) => m.replace("'", "′");

export const same = (a, b) =>
  ["cp", "co", "ep", "eo"].every((k) => a[k].every((v, i) => v === b[k][i]));
export const isSolved = (s) => same(s, solved());
// The 2×2×2 cube is the corner part (edges are ignored).
export const cornersSolved = (s) => s.cp.every((v, i) => v === i) && s.co.every((v) => v === 0);

/** Smallest k ≥ 1 with a^k = identity (up to `bound`), or null. */
export function order(a, bound = 2000) {
  let cur = a;
  for (let k = 1; k <= bound; k++) {
    if (isSolved(cur)) return k;
    cur = mul(cur, a);
  }
  return null;
}

// ---- Invariants (every legal turn preserves them) ----
export const edgeFlipSum = (s) => s.eo.reduce((x, y) => x + y, 0) % 2;
export const cornerTwistSum = (s) => s.co.reduce((x, y) => x + y, 0) % 3;
/** Parity of a permutation: 0 even, 1 odd. */
export function parity(p) {
  const seen = new Array(p.length).fill(false);
  let swaps = 0;
  for (let i = 0; i < p.length; i++) {
    if (seen[i]) continue;
    let len = 0;
    for (let j = i; !seen[j]; j = p[j]) (seen[j] = true), len++;
    swaps += len - 1;
  }
  return swaps % 2;
}
/** A state is reachable by face turns iff all three invariants hold (classical). */
export const legal = (s) =>
  edgeFlipSum(s) === 0 && cornerTwistSum(s) === 0 && parity(s.cp) === parity(s.ep);

// ---- The special starting positions of Games/RubiksCube/Rules.lean ----
export const singleEdgeFlip = () => ({ ...solved(), eo: z12.map((_, i) => (i === 1 ? 1 : 0)) });
export const singleCornerTwist = () => ({ ...solved(), co: z8.map((_, i) => (i === 0 ? 1 : 0)) });
export const twoEdgeSwap = () => ({ ...solved(), ep: [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] });
export const superflip = () => ({ ...solved(), eo: z12.map(() => 1) });
// "Peel and re-stick" repairs for the three impossible starts: each changes one invariant.
export const restick = {
  flipUF: (s) => ({ ...s, eo: s.eo.map((v, i) => (i === 1 ? 1 - v : v)) }),
  untwistURF: (s) => ({ ...s, co: s.co.map((v, i) => (i === 0 ? (v + 2) % 3 : v)) }),
  swapUFUR: (s) => {
    const ep = [...s.ep],
      eo = [...s.eo];
    [ep[0], ep[1]] = [ep[1], ep[0]];
    [eo[0], eo[1]] = [eo[1], eo[0]];
    return { ...s, ep, eo };
  },
};
// A 20-move superflip (Reid 1995). Superflip is its own inverse, so it also solves it.
export const SUPERFLIP_20 = parse("U R2 F B R B2 R U2 L B2 R U' D' R2 F R' L B2 U2 F2");

// ---- Scrambles ----
/** n random face turns, never turning the same face twice in a row, nor an opposite face pair back and forth. */
export function scramble(n, random = Math.random, faces = FACES) {
  const out = [];
  const opposite = { U: "D", D: "U", R: "L", L: "R", F: "B", B: "F" };
  while (out.length < n) {
    const f = faces[Math.floor(random() * faces.length)];
    const last = out.at(-1)?.[0],
      before = out.at(-2)?.[0];
    if (f === last || (f === before && opposite[f] === last)) continue;
    out.push(f + SUFFIX[Math.floor(random() * 3)]);
  }
  return out;
}

/** Join consecutive turns of the same face (e.g. R R → R2, R R' → nothing). */
export function simplify(moves) {
  const out = [];
  for (const m of moves) {
    const q = m.endsWith("2") ? 2 : m.endsWith("'") ? 3 : 1;
    const top = out.at(-1);
    if (top && top[0] === m[0]) {
      const sum = (top[1] + q) % 4;
      if (sum) top[1] = sum;
      else out.pop();
    } else out.push([m[0], q]);
  }
  return out.map(([f, q]) => f + SUFFIX[q - 1]);
}
/** Undo a whole sequence: reverse it and invert each turn. */
export const invert = (moves) => simplify([...moves].reverse().map(inverseMove));

// ---- Stickers ----
// Facelets 0–53: U1–U9, R1–R9, F1–F9, D1–D9, L1–L9, B1–B9, each face read row by row
// in the usual cross-shaped net (U above F, L F R B in a row, D below F).
const f = (face, n) => FACES.indexOf(face) * 9 + n - 1;
export const cornerFacelet = [
  [f("U", 9), f("R", 1), f("F", 3)], [f("U", 7), f("F", 1), f("L", 3)],
  [f("U", 1), f("L", 1), f("B", 3)], [f("U", 3), f("B", 1), f("R", 3)],
  [f("D", 3), f("F", 9), f("R", 7)], [f("D", 1), f("L", 9), f("F", 7)],
  [f("D", 7), f("B", 9), f("L", 7)], [f("D", 9), f("R", 9), f("B", 7)],
];
export const edgeFacelet = [
  [f("U", 6), f("R", 2)], [f("U", 8), f("F", 2)], [f("U", 4), f("L", 2)], [f("U", 2), f("B", 2)],
  [f("D", 6), f("R", 8)], [f("D", 2), f("F", 8)], [f("D", 4), f("L", 8)], [f("D", 8), f("B", 8)],
  [f("F", 6), f("R", 4)], [f("F", 4), f("L", 6)], [f("B", 6), f("L", 4)], [f("B", 4), f("R", 6)],
];
const cornerColor = cornerFacelet.map((list) => list.map((x) => Math.floor(x / 9)));
const edgeColor = edgeFacelet.map((list) => list.map((x) => Math.floor(x / 9)));

/** The colour (a face index 0–5, U R F D L B) of each of the 54 stickers. */
export function facelets(s) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[i * 9 + 4] = i;
  for (let i = 0; i < 8; i++)
    for (let n = 0; n < 3; n++) out[cornerFacelet[i][(n + s.co[i]) % 3]] = cornerColor[s.cp[i]][n];
  for (let i = 0; i < 12; i++)
    for (let n = 0; n < 2; n++) out[edgeFacelet[i][(n + s.eo[i]) % 2]] = edgeColor[s.ep[i]][n];
  return out;
}

// ---- Exact 2×2×2 solver: breadth-first search over all 3,674,160 positions ----
// The DBL corner (position 6) never moves under U, R, F, so a position is the
// arrangement of the other 7 corners (7! = 5040) times their twists (3^6 = 729).
export const POCKET_MOVES = ["U", "U2", "U'", "R", "R2", "R'", "F", "F2", "F'"];
const SLOTS = [0, 1, 2, 3, 4, 5, 7];
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040];

function permRank(cp) {
  const p = SLOTS.map((i) => SLOTS.indexOf(cp[i]));
  let r = 0;
  for (let i = 0; i < 7; i++) {
    let smaller = 0;
    for (let j = i + 1; j < 7; j++) if (p[j] < p[i]) smaller++;
    r += smaller * FACT[6 - i];
  }
  return r;
}
function permUnrank(r) {
  const left = [0, 1, 2, 3, 4, 5, 6],
    p = [];
  for (let i = 0; i < 7; i++) {
    const k = Math.floor(r / FACT[6 - i]);
    r %= FACT[6 - i];
    p.push(left.splice(k, 1)[0]);
  }
  const cp = [0, 1, 2, 3, 4, 5, 6, 7];
  SLOTS.forEach((slot, i) => (cp[slot] = SLOTS[p[i]]));
  return cp;
}
function twistRank(co) {
  let r = 0;
  for (let i = 0; i < 6; i++) r = r * 3 + co[SLOTS[i]];
  return r;
}
function twistUnrank(r) {
  const co = [0, 0, 0, 0, 0, 0, 0, 0];
  let sum = 0;
  for (let i = 5; i >= 0; i--) {
    co[SLOTS[i]] = r % 3;
    sum += r % 3;
    r = Math.floor(r / 3);
  }
  co[7] = (3 - (sum % 3)) % 3;
  return co;
}
export const pocketIndex = (s) => permRank(s.cp) * 729 + twistRank(s.co);
export const POCKET_SIZE = 5040 * 729;

let pocketTable = null;
/** Distance to solved for every 2×2×2 position (computed once, about a second). */
export function pocketDistances() {
  if (pocketTable) return pocketTable;
  const permMove = new Int32Array(5040 * 9),
    twistMove = new Int32Array(729 * 9);
  POCKET_MOVES.forEach((m, k) => {
    const c = moveCube(m);
    for (let r = 0; r < 5040; r++) {
      const s = mul({ ...solved(), cp: permUnrank(r) }, c);
      permMove[r * 9 + k] = permRank(s.cp);
    }
    for (let r = 0; r < 729; r++) {
      const s = mul({ ...solved(), co: twistUnrank(r) }, c);
      twistMove[r * 9 + k] = twistRank(s.co);
    }
  });
  const dist = new Uint8Array(POCKET_SIZE).fill(255);
  let frontier = new Int32Array([0]);
  dist[0] = 0;
  for (let d = 0; frontier.length; d++) {
    const next = [];
    for (const x of frontier) {
      const p = Math.floor(x / 729),
        t = x % 729;
      for (let k = 0; k < 9; k++) {
        const y = permMove[p * 9 + k] * 729 + twistMove[t * 9 + k];
        if (dist[y] === 255) {
          dist[y] = d + 1;
          next.push(y);
        }
      }
    }
    frontier = next;
  }
  pocketTable = dist;
  return dist;
}
/** Optimal distance and an optimal next move for a 2×2×2 position (by its corners). */
export function pocketAdvice(s) {
  const dist = pocketDistances(),
    d = dist[pocketIndex(s)];
  const move = d ? POCKET_MOVES.find((m) => dist[pocketIndex(apply(s, m))] === d - 1) : null;
  return { distance: d, move };
}
