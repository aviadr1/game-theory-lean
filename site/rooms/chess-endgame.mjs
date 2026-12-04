// Exact distance-to-mate tables for king + queen or king + rook against a lone
// king, built by retrograde analysis in the browser (a few hundred milliseconds),
// and the move choices the trainers use for both sides.
//
// A position is (white king, white piece, black king, side to move). dtm is the
// number of White moves until mate with best play on both sides: White picks the
// fastest mate, Black the slowest. Positions where Black can take the piece, or
// is stalemated, are draws and stay at -1.

const N = 64 * 64 * 64;
const idx = (wk, wp, bk) => (wk * 64 + wp) * 64 + bk;
const file = (s) => s & 7,
  rank = (s) => s >> 3;
const near = (a, b) => Math.max(Math.abs(file(a) - file(b)), Math.abs(rank(a) - rank(b))) <= 1;
const KING_STEPS = [-9, -8, -7, -1, 1, 7, 8, 9];
const kingTargets = (s) =>
  KING_STEPS.map((d) => s + d).filter((t) => t >= 0 && t < 64 && Math.abs(file(t) - file(s)) <= 1);
const DIRS = {
  q: [[1, 0], [-1, 0], [0, 1], [0, -1], [1, 1], [1, -1], [-1, 1], [-1, -1]],
  r: [[1, 0], [-1, 0], [0, 1], [0, -1]],
};

// Squares the piece on wp reaches, sliding until it meets one of the blockers.
function slides(kind, wp, blockers) {
  const out = [];
  for (const [df, dr] of DIRS[kind]) {
    let f = file(wp) + df,
      r = rank(wp) + dr;
    while (f >= 0 && f < 8 && r >= 0 && r < 8) {
      const t = r * 8 + f;
      if (blockers.includes(t)) break;
      out.push(t);
      f += df;
      r += dr;
    }
  }
  return out;
}
// Does the piece on wp attack square t? Only the white king can block it here
// (the black king is the one being attacked, so it never shields a square).
function pieceAttacks(kind, wp, wk, t) {
  if (t === wp) return false;
  const df = Math.sign(file(t) - file(wp)),
    dr = Math.sign(rank(t) - rank(wp));
  const straight = file(t) === file(wp) || rank(t) === rank(wp);
  const diagonal = Math.abs(file(t) - file(wp)) === Math.abs(rank(t) - rank(wp));
  if (!(straight || (kind === "q" && diagonal))) return false;
  for (let f = file(wp) + df, r = rank(wp) + dr; r * 8 + f !== t; f += df, r += dr) if (r * 8 + f === wk) return false;
  return true;
}
const legal = (wk, wp, bk) => wk !== wp && wk !== bk && wp !== bk && !near(wk, bk);
export const blackInCheck = (kind, wk, wp, bk) => pieceAttacks(kind, wp, wk, bk);

// Black king moves from (wk, wp, bk): [{ to, capture }].
export function blackMoves(kind, wk, wp, bk) {
  return kingTargets(bk)
    .filter((t) => !near(t, wk) && (t === wp || !pieceAttacks(kind, wp, wk, t)))
    .map((t) => ({ to: t, capture: t === wp }));
}
// White moves from (wk, wp, bk): [{ piece: "K" | kind, to }].
export function whiteMoves(kind, wk, wp, bk) {
  const out = [];
  for (const t of kingTargets(wk)) if (t !== wp && !near(t, bk)) out.push({ piece: "K", to: t });
  for (const t of slides(kind, wp, [wk, bk])) out.push({ piece: kind, to: t });
  return out;
}

const cache = new Map();
// Returns { kind, w: Int8Array dtm with White to move, b: Int8Array dtm with Black to move, max }.
export function table(kind) {
  if (cache.has(kind)) return cache.get(kind);
  const w = new Int8Array(N).fill(-1),
    b = new Int8Array(N).fill(-1),
    count = new Uint8Array(N);
  let layer = [];
  for (let wk = 0; wk < 64; wk++)
    for (let wp = 0; wp < 64; wp++)
      for (let bk = 0; bk < 64; bk++) {
        if (!legal(wk, wp, bk)) continue;
        const i = idx(wk, wp, bk);
        const moves = blackMoves(kind, wk, wp, bk);
        count[i] = moves.length;
        if (!moves.length && blackInCheck(kind, wk, wp, bk)) {
          b[i] = 0;
          layer.push(i);
        }
      }
  let max = 0;
  for (let d = 0; layer.length; d++) {
    const won = [];
    // White positions one move before a lost-in-d Black position win in d + 1.
    for (const i of layer) {
      const bk = i & 63,
        wp = (i >> 6) & 63,
        wk = i >> 12;
      // Undo a White move: the king or the piece came from a square it could have moved from.
      for (const m of whiteMoves(kind, wk, wp, bk)) {
        const [pk, pp] = m.piece === "K" ? [m.to, wp] : [wk, m.to];
        if (!legal(pk, pp, bk) || blackInCheck(kind, pk, pp, bk)) continue;
        const j = idx(pk, pp, bk);
        if (w[j] < 0) {
          w[j] = d + 1;
          won.push(j);
        }
      }
    }
    if (won.length) max = d + 1;
    layer = [];
    // Black positions all of whose moves reach such White positions are lost in d + 1.
    for (const j of won) {
      const bk = j & 63,
        wp = (j >> 6) & 63,
        wk = j >> 12;
      for (const from of kingTargets(bk)) {
        if (!legal(wk, wp, from)) continue;
        const i = idx(wk, wp, from);
        if (b[i] < 0 && --count[i] === 0) {
          b[i] = d + 1;
          layer.push(i);
        }
      }
    }
  }
  const result = { kind, w, b, max };
  cache.set(kind, result);
  return result;
}

export const dtmWhite = (t, wk, wp, bk) => t.w[idx(wk, wp, bk)];
export const dtmBlack = (t, wk, wp, bk) => t.b[idx(wk, wp, bk)];

// White's fastest mate: the move into the Black position with the smallest dtm.
export function bestWhite(t, wk, wp, bk) {
  let best = null;
  for (const m of whiteMoves(t.kind, wk, wp, bk)) {
    const [nk, np] = m.piece === "K" ? [m.to, wp] : [wk, m.to];
    const d = dtmBlack(t, nk, np, bk);
    if (d >= 0 && (!best || d < best.dtm)) best = { ...m, dtm: d };
  }
  return best;
}

// The defender: take the piece if it hangs, otherwise the king move that keeps
// mate furthest away (exact, from the table). Ties go to the most central square.
export function bestBlack(t, wk, wp, bk) {
  const moves = blackMoves(t.kind, wk, wp, bk);
  if (!moves.length) return null;
  const capture = moves.find((m) => m.capture);
  if (capture) return { ...capture, dtm: -1 };
  const centre = (s) => Math.abs(file(s) - 3.5) + Math.abs(rank(s) - 3.5);
  return moves
    .map((m) => ({ ...m, dtm: dtmWhite(t, wk, wp, m.to) }))
    .sort((a, b) => b.dtm - a.dtm || centre(a.to) - centre(b.to))[0];
}

// The black king's "box": squares it could walk to if White passed forever,
// never crossing a line the piece guards. Smaller is better for White.
export function boxSize(kind, wk, wp, bk) {
  const seen = new Set([bk]),
    todo = [bk];
  while (todo.length) {
    const s = todo.pop();
    for (const t of kingTargets(s))
      if (!seen.has(t) && t !== wk && !pieceAttacks(kind, wp, wk, t)) {
        seen.add(t);
        todo.push(t);
      }
  }
  return seen.size;
}

// Starting positions where mate takes exactly the longest possible distance.
export function hardestStarts(t) {
  const out = [];
  for (let i = 0; i < N; i++) if (t.w[i] === t.max) out.push([i >> 12, (i >> 6) & 63, i & 63]);
  return out;
}
