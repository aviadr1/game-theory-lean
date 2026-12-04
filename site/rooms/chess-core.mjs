// Chess rules as pure functions: legal moves (castling, en passant, promotion),
// check, mate, stalemate, the 50-move rule, threefold repetition, insufficient
// material, SAN names, and a small alpha-beta bot. Shared by chess.mjs and the
// endgame trainers. Squares are 0..63 with a1 = 0, h1 = 7, a8 = 56; pieces are
// FEN letters ("P" white pawn, "n" black knight), empty squares are null.

export const FILES = "abcdefgh";
export const sqName = (s) => FILES[s & 7] + ((s >> 3) + 1);
export const sqIndex = (name) => FILES.indexOf(name[0]) + 8 * (Number(name[1]) - 1);
export const fileOf = (s) => s & 7;
export const rankOf = (s) => s >> 3;
export const colorOf = (p) => (p === p.toUpperCase() ? "w" : "b");
export const START_FEN = "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1";

export function parseFen(fen) {
  const [placement, turn, castling, ep, half = "0", full = "1"] = fen.trim().split(/\s+/);
  const board = Array(64).fill(null);
  placement.split("/").forEach((row, i) => {
    let f = 0;
    for (const ch of row) {
      if (/\d/.test(ch)) f += Number(ch);
      else board[(7 - i) * 8 + f++] = ch;
    }
  });
  return {
    board,
    turn,
    castling: castling === "-" ? "" : castling,
    ep: ep === "-" ? null : sqIndex(ep),
    halfmove: Number(half),
    fullmove: Number(full),
    prev: null,
  };
}

export function toFen(s, counters = true) {
  const rows = [];
  for (let r = 7; r >= 0; r--) {
    let row = "",
      empty = 0;
    for (let f = 0; f < 8; f++) {
      const p = s.board[r * 8 + f];
      if (!p) empty++;
      else {
        if (empty) row += empty;
        row += p;
        empty = 0;
      }
    }
    rows.push(row + (empty || ""));
  }
  const base = `${rows.join("/")} ${s.turn} ${s.castling || "-"} ${s.ep === null ? "-" : sqName(s.ep)}`;
  return counters ? `${base} ${s.halfmove} ${s.fullmove}` : base;
}

const KNIGHT = [[1, 2], [2, 1], [2, -1], [1, -2], [-1, -2], [-2, -1], [-2, 1], [-1, 2]];
const KING = [[1, 0], [1, 1], [0, 1], [-1, 1], [-1, 0], [-1, -1], [0, -1], [1, -1]];
const ROOK_DIRS = [[1, 0], [-1, 0], [0, 1], [0, -1]];
const BISHOP_DIRS = [[1, 1], [1, -1], [-1, 1], [-1, -1]];
const step = (s, [df, dr]) => {
  const f = (s & 7) + df,
    r = (s >> 3) + dr;
  return f < 0 || f > 7 || r < 0 || r > 7 ? -1 : r * 8 + f;
};

// Is square s attacked by a piece of colour `by`?
export function attacked(board, s, by) {
  const own = (p, t) => p && p === (by === "w" ? t.toUpperCase() : t);
  const pawnRank = by === "w" ? -1 : 1;
  for (const df of [-1, 1]) {
    const t = step(s, [df, pawnRank]);
    if (t >= 0 && own(board[t], "p")) return true;
  }
  for (const d of KNIGHT) {
    const t = step(s, d);
    if (t >= 0 && own(board[t], "n")) return true;
  }
  for (const d of KING) {
    const t = step(s, d);
    if (t >= 0 && own(board[t], "k")) return true;
  }
  for (const [dirs, kinds] of [[ROOK_DIRS, "rq"], [BISHOP_DIRS, "bq"]])
    for (const d of dirs)
      for (let t = step(s, d); t >= 0; t = step(t, d)) {
        const p = board[t];
        if (!p) continue;
        if (colorOf(p) === by && kinds.includes(p.toLowerCase())) return true;
        break;
      }
  return false;
}

export const kingSquare = (board, color) => board.indexOf(color === "w" ? "K" : "k");
export const inCheck = (s, color = s.turn) => attacked(s.board, kingSquare(s.board, color), color === "w" ? "b" : "w");

// Pseudo-legal moves: { from, to, piece, capture?, promo?, castle?, ep?, double? }.
function pseudoMoves(s) {
  const out = [];
  const { board, turn } = s;
  const enemy = turn === "w" ? "b" : "w";
  for (let from = 0; from < 64; from++) {
    const piece = board[from];
    if (!piece || colorOf(piece) !== turn) continue;
    const kind = piece.toLowerCase();
    const add = (to, extra = {}) => {
      const capture = board[to];
      if (capture && colorOf(capture) === turn) return false;
      out.push({ from, to, piece, ...(capture ? { capture } : {}), ...extra });
      return !capture;
    };
    if (kind === "p") {
      const dir = turn === "w" ? 1 : -1,
        startRank = turn === "w" ? 1 : 6,
        lastRank = turn === "w" ? 7 : 0;
      const pushes = (to, extra) => {
        if (rankOf(to) === lastRank)
          for (const promo of "qrbn") out.push({ from, to, piece, ...extra, promo: turn === "w" ? promo.toUpperCase() : promo });
        else out.push({ from, to, piece, ...extra });
      };
      const one = step(from, [0, dir]);
      if (one >= 0 && !board[one]) {
        pushes(one, {});
        const two = step(one, [0, dir]);
        if (rankOf(from) === startRank && !board[two]) out.push({ from, to: two, piece, double: true });
      }
      for (const df of [-1, 1]) {
        const t = step(from, [df, dir]);
        if (t < 0) continue;
        if (board[t] && colorOf(board[t]) === enemy) pushes(t, { capture: board[t] });
        else if (t === s.ep) out.push({ from, to: t, piece, ep: true, capture: turn === "w" ? "p" : "P" });
      }
    } else if (kind === "n" || kind === "k") {
      for (const d of kind === "n" ? KNIGHT : KING) {
        const t = step(from, d);
        if (t >= 0) add(t);
      }
      if (kind === "k") {
        const home = turn === "w" ? 4 : 60;
        const rights = turn === "w" ? ["K", "Q"] : ["k", "q"];
        if (from === home && !attacked(board, home, enemy)) {
          if (s.castling.includes(rights[0]) && !board[home + 1] && !board[home + 2] && !attacked(board, home + 1, enemy))
            out.push({ from, to: home + 2, piece, castle: "K" });
          if (s.castling.includes(rights[1]) && !board[home - 1] && !board[home - 2] && !board[home - 3] && !attacked(board, home - 1, enemy))
            out.push({ from, to: home - 2, piece, castle: "Q" });
        }
      }
    } else {
      const dirs = kind === "r" ? ROOK_DIRS : kind === "b" ? BISHOP_DIRS : [...ROOK_DIRS, ...BISHOP_DIRS];
      for (const d of dirs) for (let t = step(from, d); t >= 0 && add(t); t = step(t, d));
    }
  }
  return out;
}

// Apply a move (pseudo-legal is fine) and return the new state; the old one is untouched.
function moveBoard(s, m) {
  const board = s.board.slice();
  board[m.from] = null;
  board[m.to] = m.promo || m.piece;
  if (m.ep) board[m.to + (s.turn === "w" ? -8 : 8)] = null;
  if (m.castle) {
    const home = s.turn === "w" ? 4 : 60;
    const [rf, rt] = m.castle === "K" ? [home + 3, home + 1] : [home - 4, home - 1];
    board[rt] = board[rf];
    board[rf] = null;
  }
  return board;
}

export function makeMove(s, m) {
  const board = moveBoard(s, m);
  let castling = s.castling;
  const strip = (sq, chars) => {
    if (m.from === sq || m.to === sq) castling = castling.replace(new RegExp(`[${chars}]`, "g"), "");
  };
  strip(4, "KQ");
  strip(60, "kq");
  strip(7, "K");
  strip(0, "Q");
  strip(63, "k");
  strip(56, "q");
  const zeroing = m.capture || m.piece.toLowerCase() === "p";
  return {
    board,
    turn: s.turn === "w" ? "b" : "w",
    castling,
    ep: m.double ? (m.from + m.to) / 2 : null,
    halfmove: zeroing ? 0 : s.halfmove + 1,
    fullmove: s.fullmove + (s.turn === "b" ? 1 : 0),
    // Positions since the last capture or pawn move, for the repetition rule.
    prev: zeroing ? null : s,
  };
}

export function legalMoves(s) {
  const enemy = s.turn === "w" ? "b" : "w";
  return pseudoMoves(s).filter((m) => {
    const board = moveBoard(s, m);
    return !attacked(board, kingSquare(board, s.turn), enemy);
  });
}

export function perft(s, depth) {
  if (depth === 0) return 1;
  const moves = legalMoves(s);
  if (depth === 1) return moves.length;
  let n = 0;
  for (const m of moves) n += perft(makeMove(s, m), depth - 1);
  return n;
}

export function insufficientMaterial(board) {
  const rest = [];
  for (let sq = 0; sq < 64; sq++) {
    const p = board[sq];
    if (p && p.toLowerCase() !== "k") rest.push([p.toLowerCase(), sq]);
  }
  if (rest.length === 0) return true;
  if (rest.length === 1) return rest[0][0] === "b" || rest[0][0] === "n";
  // Only bishops, all on squares of one colour.
  if (rest.every(([k]) => k === "b")) {
    const shade = (sq) => (fileOf(sq) + rankOf(sq)) & 1;
    return rest.every(([, sq]) => shade(sq) === shade(rest[0][1]));
  }
  return false;
}

const positionKey = (s) => (s.key ??= toFen(s, false));
// How many times the current position has occurred (same side to move, castling and en-passant rights).
export function repetitions(s) {
  const key = positionKey(s);
  let n = 1;
  for (let p = s.prev; p; p = p.prev) if (positionKey(p) === key) n++;
  return n;
}

// null while the game goes on, else { winner: "w" | "b" | null, reason }.
export function outcome(s, moves = legalMoves(s)) {
  if (moves.length === 0)
    return inCheck(s) ? { winner: s.turn === "w" ? "b" : "w", reason: "checkmate" } : { winner: null, reason: "stalemate" };
  if (insufficientMaterial(s.board)) return { winner: null, reason: "insufficient material" };
  if (s.halfmove >= 100) return { winner: null, reason: "50-move rule" };
  if (repetitions(s) >= 3) return { winner: null, reason: "threefold repetition" };
  return null;
}

// Standard algebraic notation, e.g. "Nbd7", "exd6", "O-O", "e8=Q#".
export function san(s, m, moves = legalMoves(s)) {
  let text;
  const kind = m.piece.toUpperCase();
  if (m.castle) text = m.castle === "K" ? "O-O" : "O-O-O";
  else if (kind === "P") {
    text = (m.capture ? FILES[fileOf(m.from)] + "x" : "") + sqName(m.to) + (m.promo ? "=" + m.promo.toUpperCase() : "");
  } else {
    const rivals = moves.filter((o) => o.piece === m.piece && o.to === m.to && o.from !== m.from);
    let dis = "";
    if (rivals.length) {
      if (!rivals.some((o) => fileOf(o.from) === fileOf(m.from))) dis = FILES[fileOf(m.from)];
      else if (!rivals.some((o) => rankOf(o.from) === rankOf(m.from))) dis = String(rankOf(m.from) + 1);
      else dis = sqName(m.from);
    }
    text = kind + dis + (m.capture ? "x" : "") + sqName(m.to);
  }
  const next = makeMove(s, m);
  if (inCheck(next)) text += legalMoves(next).length ? "+" : "#";
  return text;
}

// ---- Computer player: alpha-beta with material + piece-square tables. ----

export const VALUE = { p: 100, n: 320, b: 330, r: 500, q: 900, k: 0 };
// Tables from White's point of view, a8 first (row 0 = rank 8); simplified
// from Tomasz Michniewski's well-known "simplified evaluation function".
const PST = {
  p: [0, 0, 0, 0, 0, 0, 0, 0, 50, 50, 50, 50, 50, 50, 50, 50, 10, 10, 20, 30, 30, 20, 10, 10, 5, 5, 10, 25, 25, 10, 5, 5, 0, 0, 0, 20, 20, 0, 0, 0, 5, -5, -10, 0, 0, -10, -5, 5, 5, 10, 10, -20, -20, 10, 10, 5, 0, 0, 0, 0, 0, 0, 0, 0],
  n: [-50, -40, -30, -30, -30, -30, -40, -50, -40, -20, 0, 0, 0, 0, -20, -40, -30, 0, 10, 15, 15, 10, 0, -30, -30, 5, 15, 20, 20, 15, 5, -30, -30, 0, 15, 20, 20, 15, 0, -30, -30, 5, 10, 15, 15, 10, 5, -30, -40, -20, 0, 5, 5, 0, -20, -40, -50, -40, -30, -30, -30, -30, -40, -50],
  b: [-20, -10, -10, -10, -10, -10, -10, -20, -10, 0, 0, 0, 0, 0, 0, -10, -10, 0, 5, 10, 10, 5, 0, -10, -10, 5, 5, 10, 10, 5, 5, -10, -10, 0, 10, 10, 10, 10, 0, -10, -10, 10, 10, 10, 10, 10, 10, -10, -10, 5, 0, 0, 0, 0, 5, -10, -20, -10, -10, -10, -10, -10, -10, -20],
  r: [0, 0, 0, 0, 0, 0, 0, 0, 5, 10, 10, 10, 10, 10, 10, 5, -5, 0, 0, 0, 0, 0, 0, -5, -5, 0, 0, 0, 0, 0, 0, -5, -5, 0, 0, 0, 0, 0, 0, -5, -5, 0, 0, 0, 0, 0, 0, -5, -5, 0, 0, 0, 0, 0, 0, -5, 0, 0, 0, 5, 5, 0, 0, 0],
  q: [-20, -10, -10, -5, -5, -10, -10, -20, -10, 0, 0, 0, 0, 0, 0, -10, -10, 0, 5, 5, 5, 5, 0, -10, -5, 0, 5, 5, 5, 5, 0, -5, 0, 0, 5, 5, 5, 5, 0, -5, -10, 5, 5, 5, 5, 5, 0, -10, -10, 0, 5, 0, 0, 0, 0, -10, -20, -10, -10, -5, -5, -10, -10, -20],
  k: [-30, -40, -40, -50, -50, -40, -40, -30, -30, -40, -40, -50, -50, -40, -40, -30, -30, -40, -40, -50, -50, -40, -40, -30, -30, -40, -40, -50, -50, -40, -40, -30, -20, -30, -30, -40, -40, -30, -30, -20, -10, -20, -20, -20, -20, -20, -20, -10, 20, 20, 0, 0, 0, 0, 20, 20, 20, 30, 10, 0, 0, 10, 30, 20],
};
const pst = (p, sq) => {
  const kind = p.toLowerCase();
  // White reads the table with rank 8 first; Black mirrors it.
  const idx = colorOf(p) === "w" ? (7 - rankOf(sq)) * 8 + fileOf(sq) : rankOf(sq) * 8 + fileOf(sq);
  return PST[kind][idx];
};

// Static score in centipawns from White's point of view.
export function evaluate(board) {
  let score = 0;
  for (let sq = 0; sq < 64; sq++) {
    const p = board[sq];
    if (!p) continue;
    const v = VALUE[p.toLowerCase()] + pst(p, sq);
    score += colorOf(p) === "w" ? v : -v;
  }
  return score;
}

const MATE = 100000;
const order = (moves) =>
  moves
    .map((m) => [m, (m.capture ? 10 * VALUE[m.capture.toLowerCase()] - VALUE[m.piece.toLowerCase()] + 1000 : 0) + (m.promo ? 800 : 0)])
    .sort((a, b) => b[1] - a[1])
    .map(([m]) => m);

function quiesce(s, alpha, beta, depth, ctx) {
  ctx.nodes++;
  const stand = (s.turn === "w" ? 1 : -1) * evaluate(s.board);
  if (stand >= beta) return stand;
  if (stand > alpha) alpha = stand;
  if (depth === 0) return stand;
  for (const m of order(pseudoMoves(s).filter((m) => m.capture || m.promo))) {
    const board = moveBoard(s, m);
    if (attacked(board, kingSquare(board, s.turn), s.turn === "w" ? "b" : "w")) continue;
    const v = -quiesce(makeMove(s, m), -beta, -alpha, depth - 1, ctx);
    if (v >= beta) return v;
    if (v > alpha) alpha = v;
  }
  return alpha;
}

function negamax(s, depth, alpha, beta, ply, ctx) {
  ctx.nodes++;
  if (ply > 0 && (s.halfmove >= 100 || repetitions(s) >= 2)) return 0;
  if (depth === 0 && !inCheck(s)) return quiesce(s, alpha, beta, 4, ctx);
  const moves = legalMoves(s);
  if (!moves.length) return inCheck(s) ? -MATE + ply : 0;
  if (insufficientMaterial(s.board)) return 0;
  if (depth === 0) return quiesce(s, alpha, beta, 4, ctx);
  if (Date.now() > ctx.deadline) throw ctx;
  let best = -Infinity;
  for (const m of order(moves)) {
    const v = -negamax(makeMove(s, m), depth - 1, -beta, -alpha, ply + 1, ctx);
    if (v > best) best = v;
    if (v > alpha) alpha = v;
    if (alpha >= beta) break;
  }
  return best;
}

// Iterative deepening up to maxDepth plies, stopping at the time budget.
// Returns { move, score, depth } with score from the mover's point of view.
export function bestMove(s, { maxDepth = 4, timeMs = 250, random = Math.random } = {}) {
  let moves = legalMoves(s);
  if (!moves.length) return null;
  // Shuffle first so equal moves vary from game to game.
  moves = moves.map((m) => [random(), m]).sort((a, b) => a[0] - b[0]).map(([, m]) => m);
  const ctx = { nodes: 0, deadline: Date.now() + timeMs };
  let result = { move: order(moves)[0], score: 0, depth: 0 };
  for (let depth = 1; depth <= maxDepth; depth++) {
    try {
      let best = null,
        bestScore = -Infinity,
        alpha = -Infinity;
      // Search last iteration's best move first.
      const list = [result.move, ...order(moves).filter((m) => m !== result.move)];
      for (const m of list) {
        const v = -negamax(makeMove(s, m), depth - 1, -Infinity, -alpha, 1, ctx);
        if (v > bestScore) [best, bestScore] = [m, v];
        if (v > alpha) alpha = v;
      }
      result = { move: best, score: bestScore, depth };
      if (bestScore >= MATE - 100) break;
    } catch (e) {
      if (e !== ctx) throw e;
      break;
    }
  }
  return result;
}
