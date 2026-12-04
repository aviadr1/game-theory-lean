// Compute exact ply-by-ply game/move counts (raw vs modulo D4), max branching factor,
// and print a human-readable guide to the winning strategy from L -> Center.

const D4_PERMS = [
  [0,1,2, 3,4,5, 6,7,8], // 0: e
  [6,3,0, 7,4,1, 8,5,2], // 1: r90
  [8,7,6, 5,4,3, 2,1,0], // 2: r180
  [2,5,8, 1,4,7, 0,3,6], // 3: r270
  [2,1,0, 5,4,3, 8,7,6], // 4: fh
  [6,7,8, 3,4,5, 0,1,2], // 5: fv
  [0,3,6, 1,4,7, 2,5,8], // 6: fd1
  [8,5,2, 7,4,1, 6,3,0], // 7: fd2
];

const D4_LUT0 = Array.from({length: 8}, () => new Int32Array(512));
const D4_LUT1 = Array.from({length: 8}, () => new Int32Array(512));
const D4_LUT2 = Array.from({length: 8}, () => new Int32Array(512));

for (let g = 0; g < 8; g++) {
  const perm = D4_PERMS[g];
  const inv = new Array(9);
  for (let i = 0; i < 9; i++) inv[perm[i]] = i;
  for (let v = 0; v < 512; v++) {
    const c0 = v & 7, c1 = (v >>> 3) & 7, c2 = (v >>> 6) & 7;
    D4_LUT0[g][v] = (c0 << (3 * inv[0])) | (c1 << (3 * inv[1])) | (c2 << (3 * inv[2]));
    D4_LUT1[g][v] = (c0 << (3 * inv[3])) | (c1 << (3 * inv[4])) | (c2 << (3 * inv[5]));
    D4_LUT2[g][v] = (c0 << (3 * inv[6])) | (c1 << (3 * inv[7])) | (c2 << (3 * inv[8]));
  }
}

function applyD4(g, x) {
  return D4_LUT0[g][x & 511] | D4_LUT1[g][(x >>> 9) & 511] | D4_LUT2[g][(x >>> 18) & 511];
}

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
  return [bp1, bp2, bg];
}

const TOP_BIT = new Int8Array([0, 1, 2, 2, 4, 4, 4, 4]);

function applyMove(p1, p2, code) {
  const from = code >>> 4;
  const to = code & 15;
  if (from >= 9) return p1 | ((1 << (from - 9)) << (3 * to));
  const shFrom = 3 * from;
  const tb = TOP_BIT[(p1 >>> shFrom) & 7];
  return (p1 ^ (tb << shFrom)) | (tb << (3 * to));
}

function listMoves(p1, p2) {
  const moves = [];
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
  for (let sz = 0; sz < 3; sz++) {
    if (counts[sz] < 2) {
      const szBit = 1 << sz;
      for (let to = 0; to < 9; to++) {
        if (szBit > occArr[to]) moves.push(((9 + sz) << 4) | to);
      }
    }
  }
  for (let from = 0; from < 9; from++) {
    if (topOwner[from] === 1) {
      const tb = topBitArr[from];
      for (let to = 0; to < 9; to++) {
        if (to !== from && tb > occArr[to]) moves.push((from << 4) | to);
      }
    }
  }
  return moves;
}

// 1. Exact maximum number of legal moves from ANY valid board (analytical + search)
// Let's maximize over all configurations of counts of visible pieces on board for P1!
// Let P1 have nL in {0,1,2} L on board, nM in {0,1,2} M on board (vM visible), nS in {0,1,2} S on board (vS visible),
// and P2 has 0 pieces on board (clearly adding P2 pieces can only restrict targets!).
// Actually, P2 having pieces only reduces empty squares / increases top sizes, NEVER increases P1's legal moves!
// Wait: can P1 placing pieces on top of each other help? Covering a smaller piece HIDES it (can't move it) AND frees a square for S/M?
// Let's brute-force all (nL, nM, nS, cover pattern) with 0 P2 pieces!
let maxMoves = 0, maxConfig = null;
for (let nL = 0; nL <= 2; nL++)
for (let nM = 0; nM <= 2; nM++)
for (let nS = 0; nS <= 2; nS++) {
  // For each piece, decide whether it sits on its own square or is stacked under a larger P1 piece.
  // Actually simpler: just count how many squares have top size 0, 1, 2, 3!
  // Let e0, e1, e2, e3 be number of squares with top size 0, 1, 2, 3 (e0+e1+e2+e3 = 9).
  // Clearly e3 = nL (since L can never be covered!).
  // e2 <= nM (visible M's; the rest of nM are hidden under L's, so nM - e2 <= nL).
  // e1 <= nS (visible S's; the rest of nS are hidden under M's or L's, so nS - e1 <= nL + nM).
  for (let e2 = 0; e2 <= nM; e2++) {
    if (nM - e2 > nL) continue;
    for (let e1 = 0; e1 <= nS; e1++) {
      if (nS - e1 > nL + nM) continue;
      const e3 = nL;
      const e0 = 9 - e1 - e2 - e3;
      if (e0 < 0) continue;
      // Targets for S: e0
      // Targets for M: e0 + e1
      // Targets for L: e0 + e1 + e2
      const dropS = (nS < 2) ? e0 : 0;
      const dropM = (nM < 2) ? (e0 + e1) : 0;
      const dropL = (nL < 2) ? (e0 + e1 + e2) : 0;
      // Board moves:
      // Each visible S (e1 of them) can move to e0 squares (all different from itself since its own sq has top S)
      const movS = e1 * e0;
      // Each visible M (e2 of them) can move to e0 + e1 squares (all different from itself since its own sq has top M)
      const movM = e2 * (e0 + e1);
      // Each visible L (e3 of them) can move to e0 + e1 + e2 squares (all different from itself)
      const movL = e3 * (e0 + e1 + e2);
      const total = dropS + dropM + dropL + movS + movM + movL;
      if (total > maxMoves) {
        maxMoves = total;
        maxConfig = { nL, nM, nS, e0, e1, e2, e3, dropS, dropM, dropL, movS, movM, movL };
      }
    }
  }
}
console.log('Exact theoretical maximum legal moves from a single position (no P2 pieces):', maxMoves, maxConfig);

// Wait: in a REAL game, after P1 has placed pieces, P2 must have placed at least (totalP1 - 1) pieces!
// Wait: if P2 has placed pieces, could P2 hide ALL its pieces under P1's pieces?
// At ply 2k+1 (P1's turn), P1 has at most k+1 pieces? No, P1 has placed <= k pieces and P2 has placed <= k pieces (or moved!).
// Wait: P1 could have 1L, 1M, 1S on board (3 pieces), and P2 could have 1S under P1's M, 1S under P1's L, 1M under P1's L (3 P2 pieces ALL hidden under P1's pieces!!)!
// Let's check what maxMoves is achievable WITH P2 having placed at least 1 piece (actually by ply 5, P1 has 3 pieces and P2 has 2 pieces hidden under P1's L and M!).
// Wait: in maxConfig above, nL=1, nM=1, nS=1? Let's see what maxConfig actually printed!

// 2. Compute exact ply-by-ply counts (raw move sequences, D4-reduced game histories, D4-reduced positions)
// for plies 0..4!
// Using Burnside's lemma on sequences: a game history (m1, ..., mk) is fixed by g in D4 iff g fixes EVERY move mi!
// Equivalently, count sequences using orbit-stabilizer!
// Let's track stabilizer group (bitmask of 8 elements of D4) along the tree!

function permMove(g, code) {
  const perm = D4_PERMS[g];
  const inv = new Array(9);
  for (let i = 0; i < 9; i++) inv[perm[i]] = i;
  const from = code >>> 4;
  const to = code & 15;
  const nfrom = from >= 9 ? from : inv[from];
  const nto = inv[to];
  return (nfrom << 4) | nto;
}

// Actually simpler: direct BFS of canonical histories up to ply 4!
// Represent a state + stabilizer bitmask (which g in D4 fix the entire history so far).
// For each canonical history node with stabilizer S (subset of D4):
//   orbit size of this history in raw tree = 8 / |S|
//   To branch to next ply modulo S: partition legal moves into S-orbits! Pick 1 rep per S-orbit,
//   new stabilizer S' = { g in S : permMove(g, m) === m }!
let histLayer = [{ p1: 0, p2: 0, stab: 0xFF, count: 1n }]; // ply 0 (P1 to move)

for (let ply = 1; ply <= 4; ply++) {
  let rawSeqs = 0n;
  let symSeqs = 0n;
  const nextHistMap = new Map(); // group by (p1, p2, stab) to speed up!
  const canonPositions = new Set();

  for (const node of histLayer) {
    const { p1, p2, stab, count } = node;
    // Count stabilizer size
    let stabSize = 0;
    const stabElems = [];
    for (let g = 0; g < 8; g++) if (stab & (1 << g)) { stabSize++; stabElems.push(g); }
    const orbitMult = BigInt(8 / stabSize);

    const moves = listMoves(p1, p2);
    rawSeqs += count * orbitMult * BigInt(moves.length);

    // Partition moves under stabElems
    const seenM = new Set();
    for (const m of moves) {
      if (seenM.has(m)) continue;
      let newStab = 0;
      for (const g of stabElems) {
        const gm = permMove(g, m);
        seenM.add(gm);
        if (gm === m) newStab |= (1 << g);
      }
      symSeqs += count;
      const np1 = applyMove(p1, p2, m);
      // After move, swap to next player: (p2, np1)
      const [cp1, cp2] = canonicalize(p2, np1);
      canonPositions.add(`${cp1},${cp2}`);

      if (ply < 4) {
        // Canonicalize (p2, np1, newStab) or just keep raw (p2, np1) grouped by (p2, np1, newStab)
        // Wait: canonicalizing (p2, np1) by some h in D4 conjugates newStab -> h * newStab * h^-1.
        // We don't even need to conjugate for ply <= 3, just group by (p2, np1, newStab)!
        const key = `${p2},${np1},${newStab}`;
        const prev = nextHistMap.get(key);
        if (prev) prev.count += count;
        else nextHistMap.set(key, { p1: p2, p2: np1, stab: newStab, count });
      }
    }
  }

  console.log(`Ply ${ply}: raw move sequences = ${rawSeqs}, D4-distinct game histories = ${symSeqs}, D4-distinct positions = ${canonPositions.size}`);
  histLayer = Array.from(nextHistMap.values());
}
