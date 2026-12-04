import { boardAdvice } from "./board-search.mjs";
// A result is +1 for the first seat, −1 for the second seat, 0 for a draw, or null during play.
const range = (n) => Array.from({ length: n }, (_, i) => i);
const empty = (n) => Array(n).fill(0);
const vacant = (board) => range(board.length).filter((i) => board[i] === 0);
const axes = [
  [1, 0],
  [0, 1],
  [1, 1],
  [1, -1],
];
const directions = axes.flatMap(([x, y]) => [
  [x, y],
  [-x, -y],
]);
export const coordinate = (i, width) =>
  String.fromCharCode(65 + (i % width)) + (1 + Math.floor(i / width));
function step(index, dx, dy, width, height) {
  const x = (index % width) + dx,
    y = Math.floor(index / width) + dy;
  return x >= 0 && x < width && y >= 0 && y < height ? y * width + x : -1;
}
function place(board, move, turn) {
  return { board: board.with(move, turn), turn: -turn };
}
function alignments(width, height, length) {
  const lines = [];
  for (const i of range(width * height))
    for (const [dx, dy] of axes) {
      if (step(i, dx * (length - 1), dy * (length - 1), width, height) >= 0) {
        lines.push(range(length).map((k) => i + k * (dy * width + dx)));
      }
    }
  return lines;
}
function alignment(
  id,
  name,
  width,
  height,
  length,
  gravity = false,
  maker = false,
) {
  const lines = alignments(width, height, length);
  return {
    id,
    name,
    width,
    gravity,
    source: gravity
      ? "Games/ConnectFour/Rules.lean"
      : maker
        ? "Games/KInARow/Rules.lean"
        : "Games/MNK/Rules.lean",
    rules: maker
      ? "X tries to make three in a row. O wins by blocking every line on this finite practice board."
      : (gravity
          ? "Drop your mark into a column. "
          : "Place your mark on an empty square. ") +
        "Make " +
        length +
        " in a row across, down, or diagonally.",
    start: () => empty(width * height),
    play: place,
    moves(board) {
      const cells = vacant(board);
      return gravity
        ? cells.filter(
            (i) => i + width >= board.length || board[i + width] !== 0,
          )
        : cells;
    },
    result(board) {
      for (const line of lines) {
        const side = board[line[0]];
        if (
          side &&
          (!maker || side === 1) &&
          line.every((i) => board[i] === side)
        )
          return side;
      }
      if (maker && lines.every((line) => line.some((i) => board[i] === -1)))
        return -1;
      return board.includes(0) ? null : 0;
    },
    label: (i) =>
      gravity
        ? "column " + String.fromCharCode(65 + (i % width))
        : coordinate(i, width),
    explain(board, turn, move) {
      if (maker) return this.reason;
      const threats = (b, side) =>
        this.moves(b).filter((i) => this.result(b.with(i, side)) === side);
      if (this.result(board.with(move, turn)) === turn)
        return "Complete your line on this turn.";
      if (threats(board, -turn).includes(move))
        return "Block the line your opponent could complete on the next turn.";
      const threatsAfter = threats(board.with(move, turn), turn);
      if (
        threatsAfter.length >= 2 &&
        !threats(board.with(move, turn), -turn).length
      )
        return "Create two immediate winning threats. Your opponent can cover only one.";
      if (threatsAfter.length)
        return "Threaten a line and make your opponent spend a turn defending.";
      return this.reason;
    },
    reason:
      id === "mini"
        ? "Every pair of squares on a 2 × 2 board shares a row, column, or diagonal. The opener wins on their second mark."
        : maker
          ? "Keep track of lines that X can still complete."
          : "Look for a line you can complete and threats your opponent could finish next turn.",
  };
}
// A three-point affine line has coordinate sums zero modulo three (including wrapped lines).
const capSet = {
  id: "cap",
  name: "Cap set · nine-point puzzle",
  width: 3,
  solo: true,
  source: "catalog/CapSet/Dim2Exact.toml",
  rules:
    "Choose four points without completing an affine line. Three points form a line when their row numbers and column numbers each sum to zero modulo three. Lines can wrap across the edges.",
  start: () => empty(9),
  moves: vacant,
  line(board) {
    const points = range(9).filter((i) => board[i]);
    for (const a of points)
      for (const b of points.filter((i) => i > a)) {
        const x = (6 - (a % 3) - (b % 3)) % 3;
        const y = (6 - Math.floor(a / 3) - Math.floor(b / 3)) % 3;
        const c = 3 * y + x;
        if (c > b && board[c]) return [a, b, c];
      }
    return null;
  },
  result(board) {
    if (this.line(board)) return -1;
    return board.filter(Boolean).length === 4 ? 1 : null;
  },
  play: (board, i) => ({ board: board.with(i, 1), turn: 1 }),
  label: (i) => coordinate(i, 3),
  reason:
    "Each pair you choose rules out the third point on its line. Keep a legal fourth point available.",
};
const hex = {
  id: "hex",
  name: "Hex · 3 × 3",
  width: 3,
  source: "Games/Hex/Rules.lean",
  rules:
    "X connects top to bottom. O connects left to right. Touching hexagons share an edge.",
  start: () => empty(9),
  moves: vacant,
  play: place,
  label: (i) => coordinate(i, 3),
  reason: "Connect your edge groups and cut off the opposing route.",
  result(board, turn) {
    const side = -turn;
    const border = side === 1 ? [0, 1, 2] : [0, 3, 6];
    const reached = new Set(border.filter((i) => board[i] === side));
    for (const i of reached) {
      if (side === 1 ? i >= 6 : i % 3 === 2) return side;
      for (const [dx, dy] of [
        [1, 0],
        [-1, 0],
        [0, 1],
        [0, -1],
        [1, -1],
        [-1, 1],
      ]) {
        const j = step(i, dx, dy, 3, 3);
        if (board[j] === side) reached.add(j);
      }
    }
    return null;
  },
};
function flips(board, i, turn, width) {
  if (board[i] !== 0) return [];
  const captured = [];
  for (const [dx, dy] of directions) {
    const line = [];
    let j = step(i, dx, dy, width, width);
    while (board[j] === -turn) {
      line.push(j);
      j = step(j, dx, dy, width, width);
    }
    if (board[j] === turn) captured.push(...line);
  }
  return captured;
}
function reversi(id, width) {
  const mid = (width / 2 - 1) * (width + 1);
  return {
    id,
    width,
    discs: true,
    name: "Reversi · " + width + " × " + width,
    source: "Games/Othello/Rules.lean",
    rules:
      "Place a disc to bracket and flip opposing discs in any straight line. Pass if you have no placement. When neither side can play, most discs wins.",
    start() {
      const b = empty(width * width);
      b[mid] = b[mid + width + 1] = -1;
      b[mid + 1] = b[mid + width] = 1;
      return b;
    },
    tile: (b, i) => (b[i] === 1 ? "●" : b[i] === -1 ? "○" : ""),
    describe: (b) =>
      "Black ● " +
      b.filter((v) => v === 1).length +
      " · White ○ " +
      b.filter((v) => v === -1).length,
    flipped: (b, i, t) => (i < 0 ? [] : flips(b, i, t, width)),
    moves(board, turn) {
      const spaces = vacant(board),
        legal = spaces.filter((i) => flips(board, i, turn, width).length);
      if (
        !legal.length &&
        spaces.some((i) => flips(board, i, -turn, width).length)
      )
        return [-1];
      return legal;
    },
    play(board, i, turn) {
      if (i === -1) return { board, turn: -turn };
      const next = board.with(i, turn);
      for (const j of flips(board, i, turn, width)) next[j] = turn;
      return { board: next, turn: -turn };
    },
    result(board, turn) {
      return this.moves(board, turn).length
        ? null
        : Math.sign(board.reduce((a, b) => a + b, 0));
    },
    label: (i) => (i === -1 ? "Pass" : coordinate(i, width)),
    reason:
      "Prefer a stable corner when it preserves your result. The final disc count decides the game.",
  };
}
const chomp = {
  id: "chomp",
  name: "Chomp",
  width: 5,
  source: "Games/Chomp/Rules.lean",
  rules:
    "Bite a square of chocolate. Everything down and to its right goes too. Leave only the poisoned square at A1 to win.",
  start: () => Array(15).fill(1),
  moves: (b) => range(15).filter((i) => i > 0 && b[i]),
  play(b, m, t) {
    return {
      board: b.map((v, i) =>
        i % 5 >= m % 5 && Math.floor(i / 5) >= Math.floor(m / 5) ? 0 : v,
      ),
      turn: -t,
    };
  },
  result: (b, t) => (b.indexOf(1, 1) < 0 ? -t : null),
  label: (i) => coordinate(i, 5),
  tile: (b, i) => (i === 0 ? "☠" : b[i] ? "■" : ""),
  reason: "Leave a shape in which every safe bite gives you a winning reply.",
};
const ticTacToe = alignment("tic-tac-toe", "Tic-tac-toe", 3, 3, 3);
const gridGames = [
  ticTacToe,
  {
    ...ticTacToe,
    id: "corner-fork",
    name: "Tic-tac-toe · corner fork",
    source: "Problems/MNK/CornerFork.lean",
    start: () => [1, -1, 0, 0, 1, 0, 0, 0, -1],
  },
  alignment("mini", "Two in a row · 2 × 2", 2, 2, 2),
  alignment("wide", "Three in a row · 4 × 3", 4, 3, 3),
  alignment("drop-practice", "Four in a row · 4 × 4", 4, 4, 4, true),
  alignment("maker", "Maker–breaker · 3 × 3", 3, 3, 3, false, true),
  hex,
  reversi("reversi-practice", 4),
  chomp,
  capSet,
];

const drop = alignment("drop", "Four in a row · 7 × 6", 7, 6, 4, true);
const segments = alignments(7, 6, 4);
drop.evaluate = (board, turn) => {
  let score = 0;
  for (const line of segments) {
    let own = 0,
      other = 0;
    for (const i of line) {
      if (board[i] === turn) own++;
      if (board[i] === -turn) other++;
    }
    if (!other) score += [0, 1, 6, 35][own];
    if (!own) score -= [0, 1, 6, 35][other];
  }
  return score;
};
const fullReversi = reversi("reversi", 8);
fullReversi.evaluate = (b, side) => {
  let score = 0;
  for (const [corner, diagonal] of [
    [0, 9],
    [7, 14],
    [56, 49],
    [63, 54],
  ]) {
    score += 60 * b[corner];
    if (!b[corner]) score -= 15 * b[diagonal];
  }
  const placements = (t) =>
    fullReversi.moves(b, t).filter((i) => i >= 0).length;
  return side * score + 4 * (placements(side) - placements(-side));
};
fullReversi.reason =
  "Corners stay yours. Compare how many placements each player has after the exchange.";
for (const [game, depth, endgame] of [
  [drop, 5, 7],
  [fullReversi, 3, 5],
]) {
  game.endgame = endgame;
  game.searchDepth = depth;
  game.advice = (board, turn, level) =>
    boardAdvice(game, board, turn, level === "practice" ? 1 : depth);
}
export const standardBoards = [fullReversi, drop];

// Search the whole finite game. Values are from the current seat’s perspective, including repeat turns.
export function solver(game) {
  const cache = new Map();
  function value(board, turn) {
    const key = turn + ":" + board.join(",");
    if (cache.has(key)) return cache.get(key);
    const result = game.result(board, turn);
    if (result !== null) return result * turn;
    let best = -1;
    for (const move of game.moves(board, turn)) {
      const next = game.play(board, move, turn);
      best = Math.max(best, turn * next.turn * value(next.board, next.turn));
      if (best === 1) break;
    }
    cache.set(key, best);
    return best;
  }
  return (board, turn) => {
    if (game.result(board, turn) !== null) return null;
    const candidates = game
      .moves(board, turn)
      .map((move) => ({ move, ...game.play(board, move, turn) }));
    const finish = candidates.find(
      (next) => game.result(next.board, next.turn) === turn,
    );
    if (finish) return { move: finish.move, score: 1 };
    let best = null;
    for (const next of candidates) {
      const score = turn * next.turn * value(next.board, next.turn);
      if (!best || score > best.score) best = { move: next.move, score };
      if (score === 1) break;
    }
    return best;
  };
}
export { gridGames, range };
