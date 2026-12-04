// Generate a 100% kernel-checked Lean 4 lower-bound proof for Gobblet Gobblers:
//   `theorem no_win_in_11 : ¬ WinsIn gobbletGame 11 initialBoard`
//   `theorem optimal_win_ply : WinsIn gobbletGame 13 initialBoard ∧ ¬ WinsIn gobbletGame 11 initialBoard`
//
// Zero `sorry`, zero `native_decide`, zero extra axioms!
// Splits the D4-quotiented defense DAG into parallel-compilable layered BinTree modules
// under `Games/GobbletGobblers/LowerBound/`.

import fs from 'node:fs';
import path from 'node:path';

// EXACT match with Lean `GameTheory.D4.actSq`:
// actBoard(g, b) moves the cell at `sq` to square `D4_ACT[g][sq]`.
const D4_NAMES = ['e', 'r90', 'r180', 'r270', 'fh', 'fv', 'fd1', 'fd2'];
const D4_INV = [0, 3, 2, 1, 4, 5, 6, 7];
const D4_ACT = [
  [0,1,2, 3,4,5, 6,7,8], // e
  [2,5,8, 1,4,7, 0,3,6], // r90
  [8,7,6, 5,4,3, 2,1,0], // r180
  [6,3,0, 7,4,1, 8,5,2], // r270
  [2,1,0, 5,4,3, 8,7,6], // fh
  [6,7,8, 3,4,5, 0,1,2], // fv
  [0,3,6, 1,4,7, 2,5,8], // fd1
  [8,5,2, 7,4,1, 6,3,0], // fd2
];

const D4_LUT0 = Array.from({length: 8}, () => new Int32Array(512));
const D4_LUT1 = Array.from({length: 8}, () => new Int32Array(512));
const D4_LUT2 = Array.from({length: 8}, () => new Int32Array(512));
for (let g = 0; g < 8; g++) {
  const act = D4_ACT[g];
  for (let v = 0; v < 512; v++) {
    const c0 = v & 7, c1 = (v >>> 3) & 7, c2 = (v >>> 6) & 7;
    D4_LUT0[g][v] = (c0 << (3 * act[0])) | (c1 << (3 * act[1])) | (c2 << (3 * act[2]));
    D4_LUT1[g][v] = (c0 << (3 * act[3])) | (c1 << (3 * act[4])) | (c2 << (3 * act[5]));
    D4_LUT2[g][v] = (c0 << (3 * act[6])) | (c1 << (3 * act[7])) | (c2 << (3 * act[8]));
  }
}

function applyD4(g, x) {
  return D4_LUT0[g][x & 511] | D4_LUT1[g][(x >>> 9) & 511] | D4_LUT2[g][(x >>> 18) & 511];
}

function actMoveCode(g, code) {
  const from = code >>> 4;
  const to = code & 15;
  const act = D4_ACT[g];
  if (from >= 9) return (from << 4) | act[to];
  return (act[from] << 4) | act[to];
}

let canonP1 = 0, canonP2 = 0, canonG = 0;
function canonicalize(p1, p2) {
  let bp1 = p1, bp2 = p2, bg = 0;
  for (let g = 1; g < 8; g++) {
    const q1 = applyD4(g, p1);
    if (q1 < bp1) { bp1 = q1; bp2 = applyD4(g, p2); bg = g; }
    else if (q1 === bp1) {
      const q2 = applyD4(g, p2);
      if (q2 < bp2) { bp2 = q2; bg = g; }
    }
  }
  canonP1 = bp1; canonP2 = bp2; canonG = bg;
}

const WIN_MASKS = [0o007, 0o070, 0o700, 0o111, 0o222, 0o444, 0o421, 0o124];
const HAS_WIN = new Uint8Array(512);
const TWO_IN_ROW = new Uint8Array(512);
for (let m = 0; m < 512; m++) {
  let c = 0;
  for (const w of WIN_MASKS) {
    const inter = m & w;
    if (inter === w) HAS_WIN[m] = 1;
    else if (inter && ((inter & (inter - 1)) !== 0)) c++;
  }
  TWO_IN_ROW[m] = c;
}
const TOP_BIT = new Int8Array([0, 1, 2, 2, 4, 4, 4, 4]);
const SQ_BONUS = new Int8Array([10, 5, 10, 5, 15, 5, 10, 5, 10]);

function getTopMasks(p1, p2) {
  let t1 = 0, t2 = 0;
  for (let sq = 0; sq < 9; sq++) {
    const sh = 3 * sq;
    const b1 = (p1 >>> sh) & 7;
    const b2 = (p2 >>> sh) & 7;
    const occ = b1 | b2;
    if (occ !== 0) {
      const tb = TOP_BIT[occ];
      if (b1 & tb) t1 |= (1 << sq);
      else t2 |= (1 << sq);
    }
  }
  return (t2 << 9) | t1;
}

function terminalValue(p1, p2) {
  const tm = getTopMasks(p1, p2);
  if (HAS_WIN[tm & 511]) return 1;
  if (HAS_WIN[tm >>> 9]) return -1;
  return 0;
}

function applyMove(p1, p2, code) {
  const from = code >>> 4;
  const to = code & 15;
  if (from >= 9) return p1 | ((1 << (from - 9)) << (3 * to));
  const shFrom = 3 * from;
  const tb = TOP_BIT[(p1 >>> shFrom) & 7];
  return (p1 ^ (tb << shFrom)) | (tb << (3 * to));
}

function genMoves(p1, p2, outMoves, outScores) {
  let cnt = 0;
  let c0 = 0, c1 = 0, c2 = 0;
  const occArr = new Int8Array(9);
  const topOwner = new Int8Array(9);
  const topBitArr = new Int8Array(9);
  for (let sq = 0; sq < 9; sq++) {
    const sh = 3 * sq;
    const b1 = (p1 >>> sh) & 7;
    const b2 = (p2 >>> sh) & 7;
    if (b1 & 1) c0++;
    if (b1 & 2) c1++;
    if (b1 & 4) c2++;
    const occ = b1 | b2;
    occArr[sq] = occ;
    if (occ) {
      const tb = TOP_BIT[occ];
      topBitArr[sq] = tb;
      topOwner[sq] = (b1 & tb) ? 1 : 2;
    }
  }
  const counts = [c0, c1, c2];
  for (let sz = 2; sz >= 0; sz--) {
    if (counts[sz] < 2) {
      const szBit = 1 << sz;
      const from = 9 + sz;
      for (let to = 0; to < 9; to++) {
        if (szBit > occArr[to]) {
          outMoves[cnt] = (from << 4) | to;
          outScores[cnt] = 30 + sz * 20 + SQ_BONUS[to] + (topOwner[to] === 2 ? 200 : 0);
          cnt++;
        }
      }
    }
  }
  for (let from = 0; from < 9; from++) {
    if (topOwner[from] === 1) {
      const tb = topBitArr[from];
      for (let to = 0; to < 9; to++) {
        if (to !== from && tb > occArr[to]) {
          outMoves[cnt] = (from << 4) | to;
          outScores[cnt] = tb * 10 + SQ_BONUS[to] + (topOwner[to] === 2 ? 220 : 0);
          cnt++;
        }
      }
    }
  }
  return cnt;
}

// Fast exact negamax solver with transposition tables
const TT_BITS = 23;
const TT_SIZE = 1 << TT_BITS;
const TT_MASK = TT_SIZE - 1;
const ttK1 = new Int32Array(TT_SIZE).fill(-1);
const ttK2 = new Int32Array(TT_SIZE);
const ttFail = new Uint8Array(TT_SIZE);
const ttWin = new Uint8Array(TT_SIZE);
const ttBest = new Uint16Array(TT_SIZE);

const tdK1 = new Int32Array(TT_SIZE).fill(-1);
const tdK2 = new Int32Array(TT_SIZE);
const tdDef = new Uint8Array(TT_SIZE);
const tdLose = new Uint8Array(TT_SIZE);
const tdKiller = new Uint16Array(TT_SIZE);

function hashState(p1, p2) {
  let h = (Math.imul(p1, 0x9e3779b1) ^ Math.imul(p2, 0x85ebca77)) | 0;
  h ^= h >>> 16;
  h = Math.imul(h, 0x7feb352d);
  h ^= h >>> 15;
  return h & TT_MASK;
}

function ttProbe(p1, p2) {
  let idx = hashState(p1, p2);
  for (let step = 0; step < 32; step++) {
    const k1 = ttK1[idx];
    if (k1 === -1) return -1;
    if (k1 === p1 && ttK2[idx] === p2) return idx;
    idx = (idx + 1) & TT_MASK;
  }
  return -1;
}

function ttStore(p1, p2, isWin, depth, bestMove) {
  let idx = hashState(p1, p2);
  let replaceIdx = idx;
  for (let step = 0; step < 32; step++) {
    const k1 = ttK1[idx];
    if (k1 === -1 || (k1 === p1 && ttK2[idx] === p2)) { replaceIdx = idx; break; }
    idx = (idx + 1) & TT_MASK;
  }
  if (ttK1[replaceIdx] !== p1 || ttK2[replaceIdx] !== p2) {
    ttK1[replaceIdx] = p1; ttK2[replaceIdx] = p2;
    ttFail[replaceIdx] = 0; ttWin[replaceIdx] = 0; ttBest[replaceIdx] = 0;
  }
  if (isWin) {
    const wv = depth + 1;
    if (ttWin[replaceIdx] === 0 || wv < ttWin[replaceIdx]) { ttWin[replaceIdx] = wv; ttBest[replaceIdx] = bestMove; }
  } else if (depth > ttFail[replaceIdx]) {
    ttFail[replaceIdx] = depth;
  }
}

function tdProbe(p1, p2) {
  let idx = hashState(p1, p2);
  for (let step = 0; step < 32; step++) {
    const k1 = tdK1[idx];
    if (k1 === -1) return -1;
    if (k1 === p1 && tdK2[idx] === p2) return idx;
    idx = (idx + 1) & TT_MASK;
  }
  return -1;
}

function tdStore(p1, p2, canDef, depth, killerMove) {
  let idx = hashState(p1, p2);
  let replaceIdx = idx;
  for (let step = 0; step < 32; step++) {
    const k1 = tdK1[idx];
    if (k1 === -1 || (k1 === p1 && tdK2[idx] === p2)) { replaceIdx = idx; break; }
    idx = (idx + 1) & TT_MASK;
  }
  if (tdK1[replaceIdx] !== p1 || tdK2[replaceIdx] !== p2) {
    tdK1[replaceIdx] = p1; tdK2[replaceIdx] = p2;
    tdDef[replaceIdx] = 0; tdLose[replaceIdx] = 0; tdKiller[replaceIdx] = 0;
  }
  if (canDef) {
    if (depth > tdDef[replaceIdx]) { tdDef[replaceIdx] = depth; tdKiller[replaceIdx] = killerMove; }
  } else {
    const lv = depth + 1;
    if (tdLose[replaceIdx] === 0 || lv < tdLose[replaceIdx]) tdLose[replaceIdx] = lv;
  }
}

const moveBufs = Array.from({length: 24}, () => new Uint16Array(80));
const scoreBufs = Array.from({length: 24}, () => new Int32Array(80));

function canWin(p1, p2, d) {
  canonicalize(p1, p2);
  const cp1 = canonP1, cp2 = canonP2;
  const ti = ttProbe(cp1, cp2);
  let hintMove = 0;
  if (ti !== -1) {
    const wv = ttWin[ti];
    if (wv !== 0 && (wv - 1) <= d) return true;
    if (ttFail[ti] >= d) return false;
    hintMove = ttBest[ti];
  }
  const moves = moveBufs[d];
  const scores = scoreBufs[d];
  const n = genMoves(cp1, cp2, moves, scores);
  let validCount = 0;
  for (let i = 0; i < n; i++) {
    const m = moves[i];
    const np1 = applyMove(cp1, cp2, m);
    const tv = terminalValue(cp2, np1);
    if (tv === -1) { ttStore(cp1, cp2, true, 1, m); return true; }
    if (tv === 1) continue;
    if (d > 1) {
      let sc = scores[i];
      if (m === hintMove) sc += 50000;
      const tm = getTopMasks(np1, cp2);
      sc += TWO_IN_ROW[tm & 511] * 80 - TWO_IN_ROW[tm >>> 9] * 120;
      moves[validCount] = m; scores[validCount] = sc; validCount++;
    }
  }
  if (d <= 1) { ttStore(cp1, cp2, false, 1, 0); return false; }
  for (let i = 1; i < validCount; i++) {
    const mv = moves[i], sc = scores[i];
    let j = i - 1;
    while (j >= 0 && scores[j] < sc) { moves[j + 1] = moves[j]; scores[j + 1] = scores[j]; j--; }
    moves[j + 1] = mv; scores[j + 1] = sc;
  }
  for (let i = 0; i < validCount; i++) {
    const m = moves[i];
    const np1 = applyMove(cp1, cp2, m);
    if (!canDefend(cp2, np1, d - 1)) { ttStore(cp1, cp2, true, d, m); return true; }
  }
  ttStore(cp1, cp2, false, d, 0);
  return false;
}

function canDefend(p1, p2, d) {
  if (d <= 0) return true;
  canonicalize(p1, p2);
  const cp1 = canonP1, cp2 = canonP2;
  const ti = tdProbe(cp1, cp2);
  let killer = 0;
  if (ti !== -1) {
    if (tdDef[ti] >= d) return true;
    const lv = tdLose[ti];
    if (lv !== 0 && (lv - 1) <= d) return false;
    killer = tdKiller[ti];
  }
  const moves = moveBufs[d];
  const scores = scoreBufs[d];
  const n = genMoves(cp1, cp2, moves, scores);
  let validCount = 0;
  for (let i = 0; i < n; i++) {
    const m = moves[i];
    const np1 = applyMove(cp1, cp2, m);
    const tv = terminalValue(cp2, np1);
    if (tv === -1) { tdStore(cp1, cp2, true, 30, m); return true; }
    if (tv === 1) continue;
    let sc = scores[i];
    if (m === killer) sc += 50000;
    const tm = getTopMasks(np1, cp2);
    sc += TWO_IN_ROW[tm & 511] * 100 - TWO_IN_ROW[tm >>> 9] * 150;
    moves[validCount] = m; scores[validCount] = sc; validCount++;
  }
  for (let i = 1; i < validCount; i++) {
    const mv = moves[i], sc = scores[i];
    let j = i - 1;
    while (j >= 0 && scores[j] < sc) { moves[j + 1] = moves[j]; scores[j + 1] = scores[j]; j--; }
    moves[j + 1] = mv; scores[j + 1] = sc;
  }
  for (let i = 0; i < validCount; i++) {
    const m = moves[i];
    const np1 = applyMove(cp1, cp2, m);
    if (!canWin(cp2, np1, d - 1)) { tdStore(cp1, cp2, true, d, m); return true; }
  }
  tdStore(cp1, cp2, false, d, 0);
  return false;
}

// Strict-layered extraction of the D4-quotiented defense DAG for ¬WinsIn 11 initialBoard
const layers = {
  1: new Map(), // key -> { p1, p2 }
  3: new Map(), // key -> { p1, p2, witnesses: Array<{ m1, kind, m2, g?, childKey? }> }
  5: new Map(),
  7: new Map(),
  9: new Map(),
  11: new Map(),
};

// Cache canonical after-P1 defense choices per depth so D4-symmetric P1 moves share identical children!
const canonDefChoice = {
  3: new Map(),
  5: new Map(),
  7: new Map(),
  9: new Map(),
  11: new Map(),
};

function pickSmartDefense(ap2, ap1, d) {
  const mBuf = new Uint16Array(80);
  const sBuf = new Int32Array(80);
  const n = genMoves(ap2, ap1, mBuf, sBuf);

  const candidates = [];
  for (let i = 0; i < n; i++) {
    const m2 = mBuf[i];
    const np2 = applyMove(ap2, ap1, m2);
    const tv2 = terminalValue(ap1, np2);
    if (tv2 === -1) return { m2, immediateP2Win: true };
    if (tv2 === 1) continue;
    canonicalize(ap1, np2);
    const key = `${canonP1},${canonP2}`;
    const already = layers[d - 2].has(key);
    const tm = getTopMasks(ap1, np2);
    const p2Threats = TWO_IN_ROW[tm >>> 9];
    const p1Threats = TWO_IN_ROW[tm & 511];
    const sc = (already ? 100000 : 0) + p2Threats * 500 - p1Threats * 200 + sBuf[i];
    candidates.push({ m2, np2, sc, key, cp1: canonP1, cp2: canonP2 });
  }
  candidates.sort((a, b) => b.sc - a.sc);

  for (const c of candidates) {
    if (!canWin(ap1, c.np2, d - 2)) {
      return { m2: c.m2, immediateP2Win: false, childKey: c.key, cp1: c.cp1, cp2: c.cp2 };
    }
  }
  throw new Error(`No defense found at depth ${d}!`);
}

function extract(p1, p2, d) {
  canonicalize(p1, p2);
  const cp1 = canonP1, cp2 = canonP2;
  const key = `${cp1},${cp2}`;
  if (layers[d].has(key)) return;

  if (d === 1) {
    layers[1].set(key, { p1: cp1, p2: cp2, key });
    return;
  }

  const node = { p1: cp1, p2: cp2, key, witnesses: [] };
  layers[d].set(key, node);

  const mBuf = new Uint16Array(80);
  const sBuf = new Int32Array(80);
  const n1 = genMoves(cp1, cp2, mBuf, sBuf);

  for (let i = 0; i < n1; i++) {
    const m1 = mBuf[i];
    const np1 = applyMove(cp1, cp2, m1);
    const tv1 = terminalValue(cp2, np1);
    if (tv1 === 1) continue; // P1 uncovered P2 win -> auto-safe in checkDefMove
    if (tv1 === -1) throw new Error(`P1 immediate win at depth ${d} on (${cp1},${cp2})!`);

    // Check if P2 already has a cached defense for the D4-canonical after-P1 state
    canonicalize(cp2, np1);
    const ap2 = canonP1, ap1 = canonP2, g1 = canonG;
    const akey = `${ap2},${ap1}`;
    let cdef = canonDefChoice[d].get(akey);
    if (!cdef) {
      cdef = pickSmartDefense(ap2, ap1, d);
      canonDefChoice[d].set(akey, cdef);
    }

    // Pull P2's defense move back from canonical after-P1 frame to actual (cp2, np1)!
    const m2 = actMoveCode(D4_INV[g1], cdef.m2);
    const np2 = applyMove(cp2, np1, m2);
    const tv2 = terminalValue(np1, np2);

    if (cdef.immediateP2Win) {
      if (tv2 !== -1) throw new Error(`Expected immediate P2 win mismatch at depth ${d}!`);
      node.witnesses.push({ m1, kind: 'oppWin', m2 });
    } else {
      if (tv2 === 1) throw new Error(`Unexpected P1 win after P2 reply at depth ${d}!`);
      if (tv2 === -1) {
        node.witnesses.push({ m1, kind: 'oppWin', m2 });
      } else {
        // Find exact symmetry g mapping (np1, np2) -> (cdef.cp1, cdef.cp2)
        let matchG = -1;
        for (let g = 0; g < 8; g++) {
          if (applyD4(g, np1) === cdef.cp1 && applyD4(g, np2) === cdef.cp2) {
            matchG = g;
            break;
          }
        }
        if (matchG === -1) throw new Error(`Symmetry pull-back mismatch at depth ${d}!`);
        extract(cdef.cp1, cdef.cp2, d - 2);
        node.witnesses.push({ m1, kind: 'toChild', m2, g: matchG, childKey: cdef.childKey });
      }
    }
  }
}

const t0 = performance.now();
extract(0, 0, 11);
const counts = Object.fromEntries(Object.entries(layers).map(([d, m]) => [d, m.size]));
const nonLeaf = layers[3].size + layers[5].size + layers[7].size + layers[9].size + layers[11].size;
console.log(`Extracted strict-layered Defense DAG (${((performance.now()-t0)/1000).toFixed(2)}s):`);
console.log('Counts:', counts, 'Non-leaf:', nonLeaf, 'All:', nonLeaf + layers[1].size);

// Also refine oppWin moves per node so that if multiple immediate P2 wins exist for an m1,
// we pick one that maximizes sharing with the node's most frequent oppWin move!
// (Shrinking pattern-match arms dramatically!)
function optimizeDefaultOppWins(node) {
  // Collect all possible oppWin moves for each oppWin witness
  const oppEntries = [];
  const freq = new Map();
  for (const w of node.witnesses) {
    if (w.kind !== 'oppWin') continue;
    const np1 = applyMove(node.p1, node.p2, w.m1);
    const mBuf = new Uint16Array(80), sBuf = new Int32Array(80);
    const n2 = genMoves(node.p2, np1, mBuf, sBuf);
    const wins = [];
    for (let i = 0; i < n2; i++) {
      const m2 = mBuf[i];
      const np2 = applyMove(node.p2, np1, m2);
      if (terminalValue(np1, np2) === -1) {
        wins.push(m2);
        freq.set(m2, (freq.get(m2) || 0) + 1);
      }
    }
    oppEntries.push({ w, wins });
  }
  for (const { w, wins } of oppEntries) {
    let bestM = w.m2, bestF = freq.get(w.m2) || 0;
    for (const m2 of wins) {
      const f = freq.get(m2) || 0;
      if (f > bestF) { bestF = f; bestM = m2; }
    }
    w.m2 = bestM;
  }
}

for (const d of [3, 5, 7, 9, 11]) {
  for (const node of layers[d].values()) optimizeDefaultOppWins(node);
}

// Lean formatting helpers
function cellToLean(b1, b2) {
  const owner = (bit) => (b1 & bit) ? '.p1' : (b2 & bit) ? '.p2' : '.none';
  const s = owner(1), m = owner(2), l = owner(4);
  if (s === '.none' && m === '.none' && l === '.none') return '{}';
  const parts = [];
  if (s !== '.none') parts.push(`s := ${s}`);
  if (m !== '.none') parts.push(`m := ${m}`);
  if (l !== '.none') parts.push(`l := ${l}`);
  return `{ ${parts.join(', ')} }`;
}

function boardToLean(p1, p2) {
  if (p1 === 0 && p2 === 0) return 'initialBoard';
  const parts = [];
  for (let sq = 0; sq < 9; sq++) {
    const b1 = (p1 >>> (3 * sq)) & 7;
    const b2 = (p2 >>> (3 * sq)) & 7;
    if (b1 !== 0 || b2 !== 0) parts.push(`c${sq} := ${cellToLean(b1, b2)}`);
  }
  return `{ ${parts.join(', ')} }`;
}

function moveToLean(code) {
  const from = code >>> 4;
  const to = code & 15;
  if (from === 9) return `.place .small .s${to}`;
  if (from === 10) return `.place .medium .s${to}`;
  if (from === 11) return `.place .large .s${to}`;
  return `.slide .s${from} .s${to}`;
}

function pathToLean(bits) {
  let s = '.stop';
  for (let i = bits.length - 1; i >= 0; i--) {
    s = bits[i] === 'L' ? `(.L ${s})` : `(.R ${s})`;
  }
  // strip outer parens if any
  return s.startsWith('(') ? s.slice(1, -1) : s;
}

// Build balanced binary tree structure over an array of items, recording bit-paths
function buildBinTree(items, prefixBits = '') {
  if (items.length === 0) return { kind: 'empty', paths: new Map() };
  if (items.length === 1) {
    const paths = new Map([[items[0].key, prefixBits]]);
    return { kind: 'leaf', item: items[0], paths };
  }
  const mid = Math.floor(items.length / 2);
  const left = buildBinTree(items.slice(0, mid), prefixBits + 'L');
  const right = buildBinTree(items.slice(mid), prefixBits + 'R');
  const paths = new Map([...left.paths, ...right.paths]);
  return { kind: 'node', left, right, paths };
}

function splitChunks(items, chunkSize) {
  const chunks = [];
  for (let i = 0; i < items.length; i += chunkSize) {
    chunks.push(items.slice(i, i + chunkSize));
  }
  return chunks;
}

// Build a balanced tree of named subtrees (e.g. chunks or submodules)
function combineNamedTrees(entries, prefixBits = '') {
  if (entries.length === 0) return { expr: '.empty', proof: 'trivial', paths: new Map() };
  if (entries.length === 1) {
    const paths = new Map();
    for (const [k, b] of entries[0].paths.entries()) paths.set(k, prefixBits + b);
    return { expr: entries[0].treeName, proof: entries[0].proofName, paths };
  }
  const mid = Math.floor(entries.length / 2);
  const L = combineNamedTrees(entries.slice(0, mid), prefixBits + 'L');
  const R = combineNamedTrees(entries.slice(mid), prefixBits + 'R');
  const paths = new Map([...L.paths, ...R.paths]);
  return {
    expr: `(.node ${L.expr} ${R.expr})`,
    proof: `⟨${L.proof}, ${R.proof}⟩`,
    paths,
  };
}

function renderStateTree(node, indent = '  ') {
  if (node.kind === 'empty') return '.empty';
  if (node.kind === 'leaf') return `.leaf ${boardToLean(node.item.p1, node.item.p2)}`;
  return `.node\n${indent}(${renderStateTree(node.left, indent + '  ')})\n${indent}(${renderStateTree(node.right, indent + '  ')})`;
}

function renderWitFn(node, childPaths) {
  // Format each (m1 -> rhs), choose most frequent rhs as wildcard default!
  const entries = node.witnesses.map(w => {
    const pat = moveToLean(w.m1);
    let rhs;
    if (w.kind === 'oppWin') {
      rhs = `.oppWin (${moveToLean(w.m2)})`;
    } else {
      const pBits = childPaths.get(w.childKey);
      if (pBits === undefined) throw new Error(`Missing child path for ${w.childKey}!`);
      rhs = `.toChild (${moveToLean(w.m2)}) .${D4_NAMES[w.g]} (${pathToLean(pBits)})`;
    }
    return { pat, rhs };
  });

  if (entries.length === 0) {
    return `(fun _ => .oppWin (.place .small .s0))`;
  }

  const freq = new Map();
  for (const e of entries) freq.set(e.rhs, (freq.get(e.rhs) || 0) + 1);
  let defaultRhs = entries[0].rhs, maxF = 0;
  for (const [rhs, f] of freq.entries()) {
    if (f > maxF) { maxF = f; defaultRhs = rhs; }
  }

  const explicit = entries.filter(e => e.rhs !== defaultRhs);
  if (explicit.length === 0) {
    return `(fun _ => ${defaultRhs})`;
  }
  const arms = explicit.map(e => `  | ${e.pat} => ${e.rhs}`);
  arms.push(`  | _ => ${defaultRhs}`);
  return `(fun\n${arms.join('\n')})`;
}

function renderWitTree(treeNode, witNames) {
  if (treeNode.kind === 'empty') return '.empty';
  if (treeNode.kind === 'leaf') return `(.leaf ${witNames.get(treeNode.item.key)})`;
  return `(.node ${renderWitTree(treeNode.left, witNames)} ${renderWitTree(treeNode.right, witNames)})`;
}

const lbDir = path.resolve('Games/GobbletGobblers/LowerBound');
fs.mkdirSync(lbDir, { recursive: true });

// ---------------------------------------------------------------------------
// 1. Emit Layer 1 (`Games/GobbletGobblers/LowerBound/Layer1.lean`)
// ---------------------------------------------------------------------------
const layer1Items = Array.from(layers[1].values());
const l1Chunks = splitChunks(layer1Items, 64);
const l1ChunkTrees = l1Chunks.map((items, ci) => {
  const bt = buildBinTree(items);
  return { ci, bt, treeName: `c${ci}`, proofName: `c${ci}_ok`, paths: bt.paths };
});
const l1Combined = combineNamedTrees(l1ChunkTrees);
const layer1Paths = l1Combined.paths;

{
  const out = [];
  out.push(`/-
# Gobblet Gobblers Lower Bound — Layer 1 (Depth-1 Leaf States)

Verifies \`¬ WinsIn gobbletGame 1 s\` (no immediate 1-ply winning move) for all
${layer1Items.length} canonical leaf positions in the depth-11 defense DAG.
-/

import Games.GobbletGobblers.Symmetry

namespace Games.GobbletGobblers.LowerBound.Layer1

open GameTheory
`);
  for (const { ci, bt } of l1ChunkTrees) {
    out.push(`private def c${ci} : BinTree Board :=\n  ${renderStateTree(bt, '  ')}`);
    out.push(`private theorem c${ci}_ok : c${ci}.Forall (fun s => ¬ WinsIn gobbletGame 1 s) :=`);
    out.push(`  BinTree.forall_of_all (fun _ h => not_winsIn_one_of_checkNoMate1 h) (by decide)`);
    out.push('');
  }
  out.push(`def tree1 : BinTree Board := ${l1Combined.expr}`);
  out.push('');
  out.push(`theorem tree1_ok : tree1.Forall (fun s => ¬ WinsIn gobbletGame 1 s) :=`);
  out.push(`  ${l1Combined.proof}`);
  out.push('');
  out.push(`end Games.GobbletGobblers.LowerBound.Layer1`);
  fs.writeFileSync(path.join(lbDir, 'Layer1.lean'), out.join('\n') + '\n', 'utf8');
  console.log(`Wrote Layer1.lean (${layer1Items.length} states, ${l1Chunks.length} chunks).`);
}

// Helper to emit a defense layer shard (parallel-compilable Lean module!)
function emitDefenseShard({ modName, depth, items, childImport, childTreeExpr, childProofExpr, childPaths, chunkSize, outTreeName, outProofName }) {
  const chunks = splitChunks(items, chunkSize);
  const chunkInfos = chunks.map((cItems, ci) => {
    const bt = buildBinTree(cItems);
    return { ci, cItems, bt, treeName: `s${ci}`, proofName: `s${ci}_ok`, paths: bt.paths };
  });
  const combined = combineNamedTrees(chunkInfos);

  const out = [];
  out.push(`/-
# Gobblet Gobblers Lower Bound — ${modName} (Depth ${depth})

Verifies \`¬ WinsIn gobbletGame ${depth} s\` for ${items.length} canonical positions.
-/

import ${childImport}

namespace Games.GobbletGobblers.LowerBound.${modName}

open GameTheory
`);

  let witIdx = 0;
  for (const { ci, cItems, bt } of chunkInfos) {
    const witNames = new Map();
    for (const item of cItems) {
      const wn = `w${witIdx++}`;
      witNames.set(item.key, wn);
      out.push(`private def ${wn} : Move → DefWitness Move D4 :=\n  ${renderWitFn(item, childPaths)}`);
    }
    out.push(`private def s${ci} : BinTree Board :=\n  ${renderStateTree(bt, '  ')}`);
    out.push(`private def wt${ci} : BinTree (Move → DefWitness Move D4) :=\n  ${renderWitTree(bt, witNames)}`);
    out.push(`private theorem s${ci}_ok : s${ci}.Forall (fun s => ¬ WinsIn gobbletGame ${depth} s) :=`);
    out.push(`  not_winsIn_of_checkDefTree gobbletD4Symmetry ${childTreeExpr} ${childProofExpr} s${ci} wt${ci} (by decide)`);
    out.push('');
  }

  out.push(`def ${outTreeName} : BinTree Board := ${combined.expr}`);
  out.push('');
  out.push(`theorem ${outProofName} : ${outTreeName}.Forall (fun s => ¬ WinsIn gobbletGame ${depth} s) :=`);
  out.push(`  ${combined.proof}`);
  out.push('');
  out.push(`end Games.GobbletGobblers.LowerBound.${modName}`);

  fs.writeFileSync(path.join(lbDir, `${modName}.lean`), out.join('\n') + '\n', 'utf8');
  console.log(`Wrote ${modName}.lean (${items.length} nodes, ${chunks.length} chunks).`);
  return combined.paths;
}

// ---------------------------------------------------------------------------
// 2. Emit Layer 3 shards (4 parallel modules!) + Layer3 combiner
// ---------------------------------------------------------------------------
const layer3Items = Array.from(layers[3].values());
const l3ShardSize = Math.ceil(layer3Items.length / 4);
const l3Shards = ['A', 'B', 'C', 'D'].map((tag, i) => {
  const slice = layer3Items.slice(i * l3ShardSize, (i + 1) * l3ShardSize);
  const paths = emitDefenseShard({
    modName: `Layer3${tag}`,
    depth: 3,
    items: slice,
    childImport: 'Games.GobbletGobblers.LowerBound.Layer1',
    childTreeExpr: 'Layer1.tree1',
    childProofExpr: 'Layer1.tree1_ok',
    childPaths: layer1Paths,
    chunkSize: 16,
    outTreeName: `tree3${tag}`,
    outProofName: `tree3${tag}_ok`,
  });
  return { tag, treeName: `Layer3${tag}.tree3${tag}`, proofName: `Layer3${tag}.tree3${tag}_ok`, paths };
});
const l3Combined = combineNamedTrees(l3Shards);
const layer3Paths = l3Combined.paths;

{
  const out = [
    `import Games.GobbletGobblers.LowerBound.Layer3A`,
    `import Games.GobbletGobblers.LowerBound.Layer3B`,
    `import Games.GobbletGobblers.LowerBound.Layer3C`,
    `import Games.GobbletGobblers.LowerBound.Layer3D`,
    ``,
    `namespace Games.GobbletGobblers.LowerBound.Layer3`,
    `open GameTheory`,
    `def tree3 : BinTree Board := ${l3Combined.expr}`,
    `theorem tree3_ok : tree3.Forall (fun s => ¬ WinsIn gobbletGame 3 s) := ${l3Combined.proof}`,
    `end Games.GobbletGobblers.LowerBound.Layer3`,
  ];
  fs.writeFileSync(path.join(lbDir, 'Layer3.lean'), out.join('\n') + '\n', 'utf8');
}

// ---------------------------------------------------------------------------
// 3. Emit Layer 5 shards (2 parallel modules!) + Layer5 combiner
// ---------------------------------------------------------------------------
const layer5Items = Array.from(layers[5].values());
const l5ShardSize = Math.ceil(layer5Items.length / 2);
const l5Shards = ['A', 'B'].map((tag, i) => {
  const slice = layer5Items.slice(i * l5ShardSize, (i + 1) * l5ShardSize);
  const paths = emitDefenseShard({
    modName: `Layer5${tag}`,
    depth: 5,
    items: slice,
    childImport: 'Games.GobbletGobblers.LowerBound.Layer3',
    childTreeExpr: 'Layer3.tree3',
    childProofExpr: 'Layer3.tree3_ok',
    childPaths: layer3Paths,
    chunkSize: 16,
    outTreeName: `tree5${tag}`,
    outProofName: `tree5${tag}_ok`,
  });
  return { tag, treeName: `Layer5${tag}.tree5${tag}`, proofName: `Layer5${tag}.tree5${tag}_ok`, paths };
});
const l5Combined = combineNamedTrees(l5Shards);
const layer5Paths = l5Combined.paths;

{
  const out = [
    `import Games.GobbletGobblers.LowerBound.Layer5A`,
    `import Games.GobbletGobblers.LowerBound.Layer5B`,
    ``,
    `namespace Games.GobbletGobblers.LowerBound.Layer5`,
    `open GameTheory`,
    `def tree5 : BinTree Board := ${l5Combined.expr}`,
    `theorem tree5_ok : tree5.Forall (fun s => ¬ WinsIn gobbletGame 5 s) := ${l5Combined.proof}`,
    `end Games.GobbletGobblers.LowerBound.Layer5`,
  ];
  fs.writeFileSync(path.join(lbDir, 'Layer5.lean'), out.join('\n') + '\n', 'utf8');
}

// ---------------------------------------------------------------------------
// 4. Emit Layer 7 (`Layer7.lean`)
// ---------------------------------------------------------------------------
const layer7Items = Array.from(layers[7].values());
const layer7Paths = emitDefenseShard({
  modName: 'Layer7',
  depth: 7,
  items: layer7Items,
  childImport: 'Games.GobbletGobblers.LowerBound.Layer5',
  childTreeExpr: 'Layer5.tree5',
  childProofExpr: 'Layer5.tree5_ok',
  childPaths: layer5Paths,
  chunkSize: 16,
  outTreeName: 'tree7',
  outProofName: 'tree7_ok',
});

// ---------------------------------------------------------------------------
// 5. Emit Main `Games/GobbletGobblers/LowerBound.lean` (Layers 9 & 11 + main theorems!)
// ---------------------------------------------------------------------------
const layer9Items = Array.from(layers[9].values());
const l9Tree = buildBinTree(layer9Items);
const layer9Paths = l9Tree.paths;
const rootNode = Array.from(layers[11].values())[0];

{
  const out = [];
  out.push(`/-
# Gobblet Gobblers: Machine-Checked Lower Bound (\`¬ WinsIn gobbletGame 11 initialBoard\`)

This module contains a **100% kernel-verified** proof that Player 1 **cannot** force
a win in 11 or fewer plies from the empty board (\`initialBoard\`).

Combined with \`Games.GobbletGobblers.first_player_wins : WinsIn gobbletGame 13 initialBoard\`,
this proves that **13 plies (7 Player 1 moves, 6 Player 2 moves) is the exact minimum
forced-win length** in Gobblet Gobblers!

## Certificate Summary (Zero \`sorry\`, Zero \`native_decide\`, Zero Extra Axioms)
- Total canonical defense DAG states: **${nonLeaf} non-leaf + ${layers[1].size} depth-1 leaves = ${nonLeaf + layers[1].size} states**
  - Layer 11 (root \`initialBoard\`): ${layers[11].size}
  - Layer 9 (after all 9 canonical openings): ${layers[9].size}
  - Layer 7: ${layers[7].size}
  - Layer 5: ${layers[5].size}
  - Layer 3: ${layers[3].size}
  - Layer 1 (no immediate mate-in-1): ${layers[1].size}
- Every state is stored in a balanced \`GameTheory.BinTree\` for \`O(log n)\` structural
  lookup in Lean's kernel, with parallel-compiled submodules across layers.
-/

import Games.GobbletGobblers.Strategy
import Games.GobbletGobblers.LowerBound.Layer7

namespace Games.GobbletGobblers.LowerBound

open GameTheory
`);

  const l9WitNames = new Map();
  layer9Items.forEach((item, idx) => {
    const wn = `w9_${idx}`;
    l9WitNames.set(item.key, wn);
    out.push(`private def ${wn} : Move → DefWitness Move D4 :=\n  ${renderWitFn(item, layer7Paths)}`);
  });
  out.push('');
  out.push(`private def tree9 : BinTree Board :=\n  ${renderStateTree(l9Tree, '  ')}`);
  out.push(`private def witTree9 : BinTree (Move → DefWitness Move D4) :=\n  ${renderWitTree(l9Tree, l9WitNames)}`);
  out.push('');
  out.push(`private theorem tree9_ok : tree9.Forall (fun s => ¬ WinsIn gobbletGame 9 s) :=`);
  out.push(`  not_winsIn_of_checkDefTree gobbletD4Symmetry Layer7.tree7 Layer7.tree7_ok tree9 witTree9 (by decide)`);
  out.push('');
  out.push(`private def rootWitness : Move → DefWitness Move D4 :=\n  ${renderWitFn(rootNode, layer9Paths)}`);
  out.push('');
  out.push(`end Games.GobbletGobblers.LowerBound`);
  out.push('');
  out.push(`namespace Games.GobbletGobblers`);
  out.push('');
  out.push(`open GameTheory`);
  out.push('');
  out.push(`/-- **Lower Bound Theorem**: Player 1 cannot force a win in 11 (or fewer) plies`);
  out.push(`from the empty 3×3 board in Gobblet Gobblers. -/`);
  out.push(`theorem no_win_in_11 : ¬ WinsIn gobbletGame 11 initialBoard :=`);
  out.push(`  not_winsIn_of_checkDefNode gobbletD4Symmetry initialBoard`);
  out.push(`    LowerBound.tree9 LowerBound.tree9_ok LowerBound.rootWitness (by decide)`);
  out.push('');
  out.push(`/-- **Exact Optimal Game Length Theorem**: 13 plies is the exact minimum forced-win`);
  out.push(`depth for Player 1 in Gobblet Gobblers (win in 13, impossible in 11). -/`);
  out.push(`theorem optimal_win_ply :`);
  out.push(`    WinsIn gobbletGame 13 initialBoard ∧ ¬ WinsIn gobbletGame 11 initialBoard :=`);
  out.push(`  ⟨first_player_wins, no_win_in_11⟩`);
  out.push('');
  out.push(`end Games.GobbletGobblers`);

  fs.writeFileSync(path.resolve('Games/GobbletGobblers/LowerBound.lean'), out.join('\n') + '\n', 'utf8');
  console.log('Wrote Games/GobbletGobblers/LowerBound.lean!');
}
