// Exact Burnside's Lemma & combinatorial analysis of Gobblet Gobblers (3x3, 3 sizes x 2 pieces per player)

// Square indexing:
// 0 1 2
// 3 4 5
// 6 7 8

const D4 = [
  { name: 'e',    perm: [0,1,2, 3,4,5, 6,7,8] }, // identity
  { name: 'r90',  perm: [6,3,0, 7,4,1, 8,5,2] }, // 90 deg CW
  { name: 'r180', perm: [8,7,6, 5,4,3, 2,1,0] }, // 180 deg
  { name: 'r270', perm: [2,5,8, 1,4,7, 0,3,6] }, // 270 deg CW
  { name: 'fh',   perm: [2,1,0, 5,4,3, 8,7,6] }, // horizontal flip (left-right)
  { name: 'fv',   perm: [6,7,8, 3,4,5, 0,1,2] }, // vertical flip (top-bottom)
  { name: 'fd1',  perm: [0,3,6, 1,4,7, 2,5,8] }, // main diagonal reflection
  { name: 'fd2',  perm: [8,5,2, 7,4,1, 6,3,0] }, // anti-diagonal reflection
];

// 1. Verify winning-line hypergraph automorphism group has order exactly 8 (= D4)
const WIN_LINES = [
  [0,1,2], [3,4,5], [6,7,8],
  [0,3,6], [1,4,7], [2,5,8],
  [0,4,8], [2,4,6]
];
const winSet = new Set(WIN_LINES.map(l => l.slice().sort((a,b)=>a-b).join(',')));

function* permutations(arr) {
  if (arr.length <= 1) { yield arr; return; }
  for (let i = 0; i < arr.length; i++) {
    const rest = [...arr.slice(0, i), ...arr.slice(i + 1)];
    for (const p of permutations(rest)) yield [arr[i], ...p];
  }
}

let autoCount = 0;
for (const p of permutations([0,1,2,3,4,5,6,7,8])) {
  let ok = true;
  for (const line of WIN_LINES) {
    const img = line.map(x => p[x]).sort((a,b)=>a-b).join(',');
    if (!winSet.has(img)) { ok = false; break; }
  }
  if (ok) autoCount++;
}
console.log('Automorphism group order of 3x3 winning-line hypergraph:', autoCount);

// 2. Exact Burnside count of all syntactically valid board configurations
// A single size layer has a in {0,1,2} P1 pieces and b in {0,1,2} P2 pieces on 9 distinct squares.
// For a permutation g of 9 squares with cycle structure (c1, c2, ..., ck):
// - If colorSwap == false: each cycle must be monochromatic (all empty, all P1, or all P2).
// - If colorSwap == true: an odd-length cycle can only be empty! An even-length cycle of length 2m
//   can be empty, OR alternating P1/P2 (2 ways, using m of P1 and m of P2).
function getCycles(perm) {
  const vis = Array(9).fill(false);
  const cycles = [];
  for (let i = 0; i < 9; i++) {
    if (!vis[i]) {
      let cur = i, len = 0;
      while (!vis[cur]) { vis[cur] = true; cur = perm[cur]; len++; }
      cycles.push(len);
    }
  }
  return cycles;
}

function fixedLayerCount(cycles, colorSwap) {
  // DP over cycles: dp[a][b] = ways to assign a P1 pieces and b P2 pieces (0 <= a,b <= 2)
  let dp = Array.from({length: 3}, () => Array(3).fill(0n));
  dp[0][0] = 1n;
  for (const len of cycles) {
    const next = Array.from({length: 3}, () => Array(3).fill(0n));
    for (let a = 0; a <= 2; a++) {
      for (let b = 0; b <= 2; b++) {
        const ways = dp[a][b];
        if (ways === 0n) continue;
        // Option 1: all empty
        next[a][b] += ways;
        if (!colorSwap) {
          // Option 2: all P1
          if (a + len <= 2) next[a + len][b] += ways;
          // Option 3: all P2
          if (b + len <= 2) next[a][b + len] += ways;
        } else {
          // Color-swapping: cycle must have even length 2m, alternating P1/P2 (2 orientations)
          if (len % 2 === 0) {
            const m = len / 2;
            if (a + m <= 2 && b + m <= 2) {
              next[a + m][b + m] += 2n * ways;
            }
          }
        }
      }
    }
    dp = next;
  }
  let total = 0n;
  for (let a = 0; a <= 2; a++)
    for (let b = 0; b <= 2; b++)
      total += dp[a][b];
  return total;
}

let sumD4 = 0n;
let sumD4xZ2 = 0n;
let rawTotal = 0n;
for (const g of D4) {
  const cyc = getCycles(g.perm);
  const fixNoSwap = fixedLayerCount(cyc, false) ** 3n;
  const fixSwap = fixedLayerCount(cyc, true) ** 3n;
  if (g.name === 'e') rawTotal = fixNoSwap;
  sumD4 += fixNoSwap;
  sumD4xZ2 += fixNoSwap + fixSwap;
  console.log(`g=${g.name.padEnd(4)} cycles=[${cyc.join(',')}]  Fix(g)=${fixNoSwap}  Fix(g*swap)=${fixSwap}`);
}

const singleLayer = fixedLayerCount([1,1,1,1,1,1,1,1,1], false);
console.log('\nSingle size-layer configurations:', singleLayer.toString());
console.log('Total raw syntactic boards (singleLayer^3):', rawTotal.toString());
console.log('Orbits under D4 (exact Burnside):', (sumD4 / 8n).toString(), 'rem:', (sumD4 % 8n).toString());
console.log('Orbits under D4 x Z2 (exact Burnside):', (sumD4xZ2 / 16n).toString(), 'rem:', (sumD4xZ2 % 16n).toString());
