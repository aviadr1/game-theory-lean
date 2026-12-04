// Uppercase pieces belong to the first mover, lowercase pieces to the second.
import { policy } from "./gobblet-policy.mjs";

export const sizes = ["s", "m", "l"];
export const names = { s: "small", m: "medium", l: "large" };
export const coordinates = ["A1", "B1", "C1", "A2", "B2", "C2", "A3", "B3", "C3"];
const lines = [[0,1,2], [3,4,5], [6,7,8], [0,3,6], [1,4,7], [2,5,8], [0,4,8], [2,4,6]];

export const emptyBoard = () => Array(9).fill("");
export const top = (stack) => stack.slice(-1);
export const pieceFor = (size, first) => first ? size.toUpperCase() : size.toLowerCase();
export const sizeOf = (board, source) =>
  typeof source === "number" ? top(board[source]).toLowerCase() : source;

export function legalMoves(board, first) {
  const sources = sizes.filter((s) => board.filter((pile) => pile.includes(pieceFor(s, first))).length < 2);
  board.forEach((pile, sq) => {
    const piece = top(pile);
    if (piece && piece === pieceFor(piece, first)) sources.push(sq);
  });
  const moves = [];
  for (const source of sources) {
    const rank = sizes.indexOf(sizeOf(board, source));
    board.forEach((pile, to) => {
      if (sizes.indexOf(top(pile).toLowerCase()) < rank) moves.push({ source, to });
    });
  }
  return moves;
}

export function play(board, first, { source, to }) {
  const next = board.slice();
  const piece = pieceFor(sizeOf(board, source), first);
  if (typeof source === "number") next[source] = next[source].slice(0, -1);
  next[to] += piece;
  return next;
}

export function winningLine(board, first) {
  return lines.find((line) => line.every((i) => {
    const piece = top(board[i]);
    return piece && piece === pieceFor(piece, first);
  }));
}

export function outcome(board, mover) {
  // Sliding can uncover an opponent line. Under the formal rules that line wins first.
  if (winningLine(board, !mover)) return !mover;
  if (winningLine(board, mover)) return mover;
  return null;
}

function immediateWins(board, first) {
  return legalMoves(board, first).filter((move) => outcome(play(board, first, move), first) === first);
}

// Rotate and reflect each checked move along with its position. This maps the
// small proof table onto the player's actual board without changing orientation in the UI.
const book = new Map();
for (const [encoded, source, to, bound] of policy) {
  const stacks = encoded.split("/");
  for (const mirror of [false, true]) {
    let squares = coordinates.map((_, i) => mirror ? i + 2 - 2 * (i % 3) : i);
    for (let rotation = 0; rotation < 4; rotation++) {
      const board = emptyBoard();
      squares.forEach((dest, i) => { board[dest] = stacks[i]; });
      const key = board.join("/");
      if (!book.has(key)) {
        book.set(key, { source: typeof source === "number" ? squares[source] : source, to: squares[to], bound });
      }
      squares = squares.map((i) => 3 * (i % 3) + 2 - Math.floor(i / 3));
    }
  }
}

export function certifiedMove(board) {
  const win = immediateWins(board, true)[0];
  return win ? { ...win, bound: 1 } : book.get(board.join("/"));
}

// Use the certificate when available. Else win now, avoid immediate losses,
// and (when defending against the book) steer toward the largest remaining bound.
export function recommend(board, first) {
  if (first) {
    const known = certifiedMove(board);
    if (known) return known;
  }
  let best, bestScore = -Infinity;
  for (const move of legalMoves(board, first)) {
    const next = play(board, first, move);
    const winner = outcome(next, first);
    if (winner === first) return move;
    let score = -1000;
    if (winner === null) {
      const losses = immediateWins(next, !first).length;
      const continuation = first ? undefined : book.get(next.join("/"));
      score = -100 * losses + (continuation?.bound ?? 0) * 3 +
        immediateWins(next, first).length + (move.to === 4 ? 1 : 0);
    }
    if (score > bestScore) { best = move; bestScore = score; }
  }
  return best;
}

export function describe(board, move, { past = false } = {}) {
  const {source, to} = move;
  if (typeof source === "number") return (past ? "slid" : "slide") + " the " + names[sizeOf(board, source)] + " from " + coordinates[source] + " to " + coordinates[to];
  return (past ? "placed" : "place") + " a " + names[source] + " on " + coordinates[to];
}

export function reason(board, first, move) {
  const next = play(board, first, move);
  const win = outcome(next, first);
  if (win !== null) {
    const line = winningLine(next, win).map((i) => coordinates[i]).join("–");
    return win === first ? "That completes " + line + "." : "Lifting the piece uncovers the other side’s line at " + line + ".";
  }
  if (board.every((pile) => !pile)) return "A large piece cannot be covered. The center belongs to four possible winning lines.";
  const covered = top(board[move.to]);
  const cover = covered && covered !== pieceFor(covered, first) ? "It covers an opposing piece. " : "";
  const threats = [...new Set(immediateWins(next, first).map((m) => coordinates[m.to]))];
  if (threats.length) return cover + "If the opponent leaves the board alone, a win is available at " + threats.join(" or ") + ".";
  if (immediateWins(board, !first).length && !immediateWins(next, !first).length)
    return cover + "This removes the opponent’s immediate wins.";
  if (move.bound) return cover + "From here the checked strategy has an answer to every legal reply.";
  if (typeof move.source === "string" && board.filter(Boolean).length === 1)
    return "This puts your first piece on the board. Watch how the opener answers it on the next turn.";
  return cover + "The game continues. Watch which piece is exposed when either player slides.";
}
