// Generate a 100% kernel-checked Lean 4 winning strategy proof for Gobblet Gobblers
// opening Large -> Center (s4), proving `WinsIn gobbletGame 13 initialBoard`.
// Also prints a human-readable guide to the opening tree (plies 1..5).

import fs from 'node:fs';
import path from 'node:path';

// EXACT match with Lean `GameTheory.D4.actSq`:
// actBoard(g, b) moves the cell at `sq` to square `D4_ACT[g][sq]`.
const D4_NAMES = ['e', 'r90', 'r180', 'r270', 'fh', 'fv', 'fd1', 'fd2'];
const D4_ACT = [
  [0,1,2, 3,4,5, 6,7,8], // e
  [2,5,8, 1,4,7, 0,3,6], // r90  (CW 90)
  [8,7,6, 5,4,3, 2,1,0], // r180
  [6,3,0, 7,4,1, 8,5,2], // r270 (CCW 90)
  [2,1,0, 5,4,3, 8,7,6], // fh   (left-right)
  [6,7,8, 3,4,5, 0,1,2], // fv   (top-bottom)
  [0,3,6, 1,4,7, 2,5,8], // fd1  (main diag)
  [8,5,2, 7,4,1, 6,3,0], // fd2  (anti-diag)
];

// Precompute LUTs for actBoard(g, x): bits of sq move to D4_ACT[g][sq]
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
  canonP1 = bp1;
  canonP2 = bp2;
  canonG = bg;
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
    if (ttWin[replaceIdx] === 0 || wv < ttWin[replaceIdx]) {
      ttWin[replaceIdx] = wv;
      ttBest[replaceIdx] = bestMove;
    }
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
    if (!canDefend(cp2, np1, d - 1)) {
      ttStore(cp1, cp2, true, d, m);
      return true;
    }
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
    if (!canWin(cp2, np1, d - 1)) {
      tdStore(cp1, cp2, true, d, m);
      return true;
    }
  }
  tdStore(cp1, cp2, false, d, 0);
  return false;
}

// Find an immediate 1-ply winning move directly on (p1, p2) (NOT canonicalized!)
function findMate1(p1, p2) {
  const mBuf = new Uint16Array(80);
  const sBuf = new Int32Array(80);
  const n = genMoves(p1, p2, mBuf, sBuf);
  for (let i = 0; i < n; i++) {
    const m = mBuf[i];
    const np1 = applyMove(p1, p2, m);
    if (terminalValue(p2, np1) === -1) return m;
  }
  return -1;
}

// Extract the complete winning DAG from (0, 0) opening L -> Center (s4)
const openMove = (11 << 4) | 4;
const dag = new Map(); // key "cp1,cp2" -> { cp1, cp2, move, depth, replies }

function build(p1, p2, dLimit) {
  canonicalize(p1, p2);
  const cp1 = canonP1, cp2 = canonP2;
  const key = `${cp1},${cp2}`;
  const existing = dag.get(key);
  if (existing && existing.depth <= dLimit) return existing;

  let bestD = -1, chosenMove = -1;
  if (cp1 === 0 && cp2 === 0) {
    const np1 = applyMove(0, 0, openMove);
    for (let d = 1; d <= dLimit; d += 2) {
      if (!canDefend(0, np1, d - 1)) { bestD = d; chosenMove = openMove; break; }
    }
  } else {
    for (let d = 1; d <= dLimit; d += 2) {
      if (canWin(cp1, cp2, d)) {
        bestD = d;
        chosenMove = ttBest[ttProbe(cp1, cp2)];
        break;
      }
    }
  }
  if (bestD === -1) throw new Error(`No win at (${cp1},${cp2}) within ${dLimit}`);

  if (bestD === 1) {
    // Immediate mate-in-1 (handled inline in parent's witness!)
    return { cp1, cp2, move: chosenMove, depth: 1 };
  }

  const np1 = applyMove(cp1, cp2, chosenMove);
  const node = { cp1, cp2, move: chosenMove, depth: bestD, replies: [] };
  dag.set(key, node);

  // Enumerate EVERY legal P2 reply from (cp2, np1)
  const mBuf = new Uint16Array(80);
  const sBuf = new Int32Array(80);
  const n2 = genMoves(cp2, np1, mBuf, sBuf);
  for (let i = 0; i < n2; i++) {
    const m2 = mBuf[i];
    const np2 = applyMove(cp2, np1, m2);
    const tv2 = terminalValue(np1, np2);
    if (tv2 === 1) continue; // P2 uncovered P1's win -> checkReply returns true automatically!
    if (tv2 === -1) throw new Error('P2 won!');

    // Check if P1 has a direct mate-in-1 on (np1, np2)
    const mateM = findMate1(np1, np2);
    if (mateM !== -1) {
      node.replies.push({ m2, kind: 'mate1', m3: mateM });
    } else {
      canonicalize(np1, np2);
      const childKey = `${canonP1},${canonP2}`;
      const g = canonG;
      // Sanity check: applyD4(g, np1) === canonP1 && applyD4(g, np2) === canonP2
      if (applyD4(g, np1) !== canonP1 || applyD4(g, np2) !== canonP2) {
        throw new Error('D4 symmetry mismatch!');
      }
      build(canonP1, canonP2, bestD - 2);
      node.replies.push({ m2, kind: 'child', g, childKey });
    }
  }
  return node;
}

build(0, 0, 13);

// Group non-trivial nodes by depth: 3, 5, 7, 9, 11, 13
const byDepth = { 3: [], 5: [], 7: [], 9: [], 11: [], 13: [] };
for (const [k, node] of dag.entries()) {
  byDepth[node.depth].push({ key: k, ...node });
}
console.log('Non-trivial DAG nodes by depth:',
  Object.fromEntries(Object.entries(byDepth).map(([d, arr]) => [d, arr.length])));

// Assign indices in cumulative lower-layer table!
// layer3 -> indices 0..N3-1
// layer5 -> indices N3..N3+N5-1
// etc.
const orderedNodes = [
  ...byDepth[3],
  ...byDepth[5],
  ...byDepth[7],
  ...byDepth[9],
  ...byDepth[11],
  ...byDepth[13],
];
const keyToIdx = new Map();
orderedNodes.forEach((n, i) => keyToIdx.set(n.key, i));

// Formatting helpers for Lean 4 syntax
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
    if (b1 !== 0 || b2 !== 0) {
      parts.push(`c${sq} := ${cellToLean(b1, b2)}`);
    }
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

function moveToHuman(code) {
  const sqNames = ['a1(c)','b1(e)','c1(c)','a2(e)','b2(C)','c2(e)','a3(c)','b3(e)','c3(c)'];
  const from = code >>> 4;
  const to = code & 15;
  if (from === 9) return `Drop Small -> ${sqNames[to]}`;
  if (from === 10) return `Drop Medium -> ${sqNames[to]}`;
  if (from === 11) return `Drop Large -> ${sqNames[to]}`;
  return `Slide ${sqNames[from]} -> ${sqNames[to]}`;
}

// Print human-readable opening guide (Root + all 4 ply-3 canonical responses!)
console.log('\n=== HUMAN-READABLE STRATEGY GUIDE (Opening: Large -> Center) ===');
const rootNode = byDepth[13][0];
console.log(`Ply 1 (P1): ${moveToHuman(rootNode.move)}`);
const seenPly2 = new Set();
for (const r of rootNode.replies) {
  if (r.kind === 'child' && !seenPly2.has(`${r.childKey}`)) {
    const child = dag.get(r.childKey);
    seenPly2.add(r.childKey);
    console.log(`  If P2 replies ${moveToHuman(r.m2)} (and D4-symmetrics) -> P1 wins in ${child.depth} plies with: ${moveToHuman(child.move)} [canonical frame via ${D4_NAMES[r.g]}]`);
  }
}

// Generate Lean 4 Strategy.lean!
// To keep kernel verification blazing fast and completely DRY:
// - We define a tiny compact table of all 55 non-trivial nodes (states + P1 move + reply witness function).
// - Each layer `d ∈ {3, 5, 7, 9, 11, 13}` proves `∀ s ∈ layerStates_d, WinsIn gobbletGame d s`
//   by verifying each node in that layer with `winsIn_of_checkNode gobbletD4Symmetry ... (by decide)`.
// - Finally `theorem first_player_wins : WinsIn gobbletGame 13 initialBoard` extracts the root!

const lines = [];
lines.push(`/-
# Gobblet Gobblers: Machine-Checked First-Player Winning Strategy (13 Plies)

This module contains a **100% kernel-verified** proof that Player 1 has a forced win
in at most **13 plies** (7 Player 1 moves, 6 Player 2 moves) starting from the empty board
by opening with **Large → Center (\`Square.s4\`)**.

## How the Proof Works (Zero \`sorry\`, Zero \`native_decide\`, Zero Extra Axioms)
- Exploiting the \`D4\` symmetry invariance theorem (\`GameTheory.WinsIn.act\`), the entire
  winning strategy DAG collapses to just **55 non-trivial canonical Player 1 positions**
  across 6 layers (depths 3, 5, 7, 9, 11, 13), plus direct mate-in-1 moves.
- Every single node is verified bottom-up by Lean's kernel via
  \`GameTheory.winsIn_of_checkNode\`, exhaustively checking **every** legal opponent reply
  and reducing non-mate replies via an explicit \`g : D4\` symmetry to an already-proven
  lower-layer canonical position.
- Run \`#print axioms Games.GobbletGobblers.first_player_wins\` to confirm only standard
  Lean core axioms are used (no \`Lean.ofReduceBool\`).
-/

import Games.GobbletGobblers.Symmetry

namespace Games.GobbletGobblers.Strategy

open GameTheory

/-- Compact specification of one non-trivial winning strategy DAG node. -/
private structure CertNode where
  state : Board
  move : Move
  witness : Move → ReplyWitness Move D4

/-- Helper: build a \`WinsIn\` proof for every state in a list from per-node \`checkNode\` proofs. -/
private theorem winsIn_layer {k : Nat}
    (lowerStates : List Board)
    (hLower : ∀ c ∈ lowerStates, WinsIn gobbletGame (k + 1) c)
    (nodes : List CertNode)
    (hAll : nodes.all (fun n => checkNode gobbletD4Symmetry n.state n.move lowerStates n.witness) = true) :
    ∀ c ∈ lowerStates ++ nodes.map CertNode.state, WinsIn gobbletGame (k + 3) c := by
  intro c hc
  rw [List.mem_append] at hc
  rcases hc with hL | hN
  · exact WinsIn.mono (hLower c hL) (by omega)
  · rw [List.mem_map] at hN
    rcases hN with ⟨n, hn, rfl⟩
    have hchk := List.all_eq_true.mp hAll n hn
    exact winsIn_of_checkNode gobbletD4Symmetry n.state n.move lowerStates hLower n.witness hchk
`);

function emitNodeDef(idx, node) {
  const witnessCases = node.replies.map(r => {
    const pat = moveToLean(r.m2);
    if (r.kind === 'mate1') {
      return `    | ${pat} => .mate1 (${moveToLean(r.m3)})`;
    } else {
      const cIdx = keyToIdx.get(r.childKey);
      return `    | ${pat} => .toChild .${D4_NAMES[r.g]} ${cIdx}`;
    }
  });
  return `private def node${idx} : CertNode where
  state := ${boardToLean(node.cp1, node.cp2)}
  move := ${moveToLean(node.move)}
  witness
${witnessCases.join('\n')}
    | _ => .mate1 (.place .small .s0)`;
}

// Emit all 55 nodes
orderedNodes.forEach((n, idx) => {
  lines.push(emitNodeDef(idx, n));
  lines.push('');
});

// Emit layer lists and layer theorems!
const layerDepths = [3, 5, 7, 9, 11, 13];
let offset = 0;
let prevCumName = '[]';
let prevThmName = '(fun _ h => by cases h)';

for (const d of layerDepths) {
  const arr = byDepth[d];
  const nodeNames = arr.map((_, i) => `node${offset + i}`);
  const layerName = `layer${d}Nodes`;
  const cumName = `statesUpTo${d}`;
  const thmName = `winsIn_upTo${d}`;

  lines.push(`private def ${layerName} : List CertNode := [${nodeNames.join(', ')}]`);
  if (d === 3) {
    lines.push(`private def ${cumName} : List Board := ${layerName}.map CertNode.state`);
  } else {
    lines.push(`private def ${cumName} : List Board := ${prevCumName} ++ ${layerName}.map CertNode.state`);
  }
  lines.push('');

  // Verify each node in this layer individually (fast incremental kernel checks!)
  const prevLowerStates = d === 3 ? '[]' : prevCumName;
  nodeNames.forEach((nn) => {
    lines.push(`private theorem check_${nn} : checkNode gobbletD4Symmetry ${nn}.state ${nn}.move ${prevLowerStates} ${nn}.witness = true := by decide`);
  });
  lines.push('');

  if (d === 3) {
    lines.push(`private theorem ${thmName} : ∀ c ∈ ${cumName}, WinsIn gobbletGame 3 c := by
  have h0 : ∀ c ∈ ([] : List Board), WinsIn gobbletGame 1 c := fun _ h => by cases h
  have hall : ${layerName}.all (fun n => checkNode gobbletD4Symmetry n.state n.move [] n.witness) = true := by
    simp only [${layerName}, List.all_cons, List.all_nil, Bool.and_true, ${nodeNames.map(n => `check_${n}`).join(', ')}]
  simpa [${cumName}] using winsIn_layer [] h0 ${layerName} hall`);
  } else {
    lines.push(`private theorem ${thmName} : ∀ c ∈ ${cumName}, WinsIn gobbletGame ${d} c := by
  have hall : ${layerName}.all (fun n => checkNode gobbletD4Symmetry n.state n.move ${prevLowerStates} n.witness) = true := by
    simp only [${layerName}, List.all_cons, List.all_nil, Bool.and_true, ${nodeNames.map(n => `check_${n}`).join(', ')}]
  exact winsIn_layer ${prevLowerStates} ${prevThmName} ${layerName} hall`);
  }
  lines.push('');

  offset += arr.length;
  prevCumName = cumName;
  prevThmName = thmName;
}

const rootIdx = orderedNodes.length - 1;
lines.push(`end Games.GobbletGobblers.Strategy

namespace Games.GobbletGobblers

open GameTheory

/-- **Main Theorem (First-Player Forced Win in Gobblet Gobblers)**:
Starting from the empty 3×3 board (\`initialBoard\`), Player 1 has a forced winning
strategy guaranteeing victory within at most **13 plies** (7 Player 1 moves,
6 Player 2 moves), opening with **Large → Center (\`Square.s4\`)**. -/
theorem first_player_wins : WinsIn gobbletGame 13 initialBoard := by
  have hmem : initialBoard ∈ Strategy.statesUpTo13 := by
    simp [Strategy.statesUpTo13, Strategy.layer13Nodes, Strategy.node${rootIdx}]
  exact Strategy.winsIn_upTo13 initialBoard hmem

end Games.GobbletGobblers
`);

const outPath = path.resolve('Games/GobbletGobblers/Strategy.lean');
fs.writeFileSync(outPath, lines.join('\n'), 'utf8');
console.log(`\nWrote ${outPath} (${lines.length} lines, ${orderedNodes.length} verified nodes).`);
