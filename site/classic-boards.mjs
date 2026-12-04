import { coordinate, range } from "./board-games.mjs";

// Tactical evaluation for larger boards. Only an immediate win is advertised as forced.
export function tacticalAdvice(game, board, turn) {
  const moves = game.moves(board, turn);
  let best;
  for (const move of moves) {
    const next = game.play(board, move, turn);
    if (game.result(next.board, next.turn) === turn)
      return { move, score: 1, reason: "This move wins immediately." };
    const rank = game.rank(board, turn, move, next.board);
    if (!best || rank > best.rank) best = { move, rank, reason: game.tactic };
  }
  return best;
}
const axes = [
  [1, 0],
  [0, 1],
  [1, 1],
  [1, -1],
];
function neighbor(i, dx, dy, n) {
  const x = (i % n) + dx,
    y = Math.floor(i / n) + dy;
  return x >= 0 && y >= 0 && x < n && y < n ? n * y + x : -1;
}
const n = 15;
function shapes(b, i, t) {
  return axes.map(([dx, dy]) => {
    let run = 1,
      open = 0;
    for (const sign of [-1, 1]) {
      let j = neighbor(i, dx * sign, dy * sign, n);
      while (j >= 0 && b[j] === t) {
        run++;
        j = neighbor(j, dx * sign, dy * sign, n);
      }
      if (j >= 0 && b[j] === 0) open++;
    }
    return { run, open };
  });
}
function shapeScore(b, i, t) {
  return shapes(b, i, t).reduce(
    (sum, { run, open }) => sum + (run >= 5 ? 1000000 : open * 8 ** run),
    0,
  );
}
const gomoku = {
  id: "gomoku",
  name: "Gomoku · five in a row",
  width: n,
  source: "catalog/MNK/Gomoku.toml",
  rules:
    "Play on the 15 × 15 board. The first unbroken line of five or more marks in any direction wins.",
  start: () => Array(n * n).fill(0),
  moves: (b) => range(n * n).filter((i) => !b[i]),
  play(b, i, t) {
    return { board: b.with(i, t), turn: -t };
  },
  result(b, t) {
    for (let i = 0; i < b.length; i++)
      if (b[i] === -t && shapes(b, i, -t).some((s) => s.run >= 5)) return -t;
    return b.includes(0) ? null : 0;
  },
  label: (i) => coordinate(i, n),
  advice(b, t) {
    let best;
    for (const i of this.moves(b)) {
      const own = shapeScore(b, i, t),
        opposing = shapeScore(b, i, -t);
      if (own >= 1000000)
        return {
          move: i,
          score: 1,
          reason: "Complete five in a row immediately.",
        };
      const rank =
        own +
        opposing * 0.98 -
        0.1 * (Math.abs((i % n) - 7) + Math.abs(Math.floor(i / n) - 7));
      if (!best || rank > best.rank)
        best = {
          move: i,
          rank,
          reason:
            opposing >= 1000000
              ? "Block an immediate five. Check for additional threats elsewhere."
              : "Favor open-ended lines and block long opposing runs. This is a tactical suggestion on the full board.",
        };
    }
    return best;
  },
};
// On this small Go board, two passes score the position as it stands (area scoring).
const goSize = 5,
  pass = 25;
const beside = range(pass).map((i) =>
  axes
    .slice(0, 2)
    .flatMap(([x, y]) => [
      neighbor(i, x, y, goSize),
      neighbor(i, -x, -y, goSize),
    ])
    .filter((j) => j >= 0),
);
function group(b, i) {
  const members = new Set([i]),
    border = new Set();
  for (const a of members)
    for (const j of beside[a]) {
      if (b[j] === b[i]) members.add(j);
      else border.add(j);
    }
  return { members, border };
}
function liberties(b, i) {
  return [...group(b, i).border].filter((j) => b[j] === 0).length;
}
function goPlacement(b, i, t) {
  if (b[i] !== 0) return null;
  const next = b.slice(0, pass);
  next[i] = t;
  for (const j of beside[i])
    if (next[j] === -t && !liberties(next, j))
      for (const k of group(next, j).members) next[k] = 0;
  // These house rules forbid self-capture and repetition of any earlier board.
  if (!liberties(next, i) || b[26].includes("|" + next.join(",") + "|"))
    return null;
  return next;
}
function area(b) {
  const seen = new Set();
  let score = 0;
  for (const i of range(pass)) {
    if (b[i]) {
      score += b[i];
      continue;
    }
    if (seen.has(i)) continue;
    const { members, border } = group(b, i);
    for (const j of members) seen.add(j);
    const colors = new Set([...border].map((j) => b[j]));
    if (colors.size === 1) score += b[[...border][0]] * members.size;
  }
  return score;
}
const go = {
  id: "go",
  name: "Go · 5 × 5",
  width: 5,
  source: "catalog/Go/Go5x5.toml",
  rules:
    "Black (X) goes first. Surround an opposing group to capture it. Self-capture and repeating a board are illegal. Two passes score the stones and empty area surrounded by one color. Play out disputed groups. No komi.",
  start() {
    const b = Array(pass).fill(0);
    return [...b, 0, "|" + b.join(",") + "|"];
  },
  moves: (b, t) => [...range(pass).filter((i) => goPlacement(b, i, t)), pass],
  play(b, m, t) {
    if (m === pass) {
      const next = [...b];
      next[25]++;
      return { board: next, turn: -t };
    }
    const next = goPlacement(b, m, t);
    return { board: [...next, 0, b[26] + next.join(",") + "|"], turn: -t };
  },
  result: (b) => (b[25] === 2 ? Math.sign(area(b)) : null),
  label: (i) => (i === pass ? "Pass" : coordinate(i, 5)),
  rank(b, t, i, next) {
    if (i === pass) {
      // A losing second pass ends all chances to recover. Any placement is preferable.
      return b[25] && area(b) * t < 0 ? -Infinity : 0;
    }
    const captures =
      b.slice(0, pass).filter((v) => v === -t).length -
      next.slice(0, pass).filter((v) => v === -t).length;
    const friendlyEye = beside[i].every((j) => b[j] === t);
    return (
      4 * captures +
      liberties(next, i) -
      (liberties(next, i) === 1 ? 5 : 0) -
      (friendlyEye ? 12 : 0)
    );
  },
  tactic:
    "Save liberties and capture groups in atari. Pass when your settled area is ahead. This local evaluation does not settle the whole board.",
  advice(b, t) {
    return tacticalAdvice(this, b, t);
  },
};

export const classicBoards = [gomoku, go];

function checkerMoves(board, turn) {
  const jumps = [],
    steps = [];
  function extend(b, path) {
    const i = path.at(-1),
      piece = b[i];
    let more = false;
    for (const dy of Math.abs(piece) === 2 ? [-1, 1] : [turn])
      for (const dx of [-1, 1]) {
        const j = neighbor(i, dx, dy, 8),
          k = neighbor(i, dx * 2, dy * 2, 8);
        if (j >= 0 && b[j] === 0 && path.length === 1) steps.push([i, j]);
        if (k < 0 || Math.sign(b[j]) !== -turn || b[k] !== 0) continue;
        const next = [...b];
        next[i] = 0;
        next[j] = 0;
        next[k] = piece;
        const route = [...path, k];
        more = true;
        if (Math.abs(piece) === 1 && Math.floor(k / 8) === (turn === 1 ? 7 : 0))
          jumps.push(route);
        else extend(next, route);
      }
    if (!more && path.length > 1) jumps.push(path);
  }
  for (const i of range(64))
    if (Math.sign(board[i]) === turn) extend(board, [i]);
  return jumps.length ? jumps : steps;
}
function checkerPlay(board, route, turn) {
  const next = board.slice(0, 64),
    piece = next[route[0]],
    end = route.at(-1);
  let captured = false;
  for (let j = 1; j < route.length; j++) {
    const from = route[j - 1],
      to = route[j];
    next[from] = 0;
    if (Math.abs(Math.floor(from / 8) - Math.floor(to / 8)) === 2) {
      next[(from + to) / 2] = 0;
      captured = true;
    }
  }
  next[end] =
    Math.abs(piece) === 2 || Math.floor(end / 8) === (turn === 1 ? 7 : 0)
      ? turn * 2
      : turn;
  const progress = captured || Math.abs(piece) === 1;
  const history = progress ? "|" : board[65];
  return {
    board: [
      ...next,
      progress ? 0 : board[64] + 1,
      history + -turn + ":" + next.join(",") + "|",
    ],
    turn: -turn,
  };
}
const checkers = {
  id: "checkers",
  name: "Checkers",
  width: 8,
  source: "catalog/Checkers/Draw.toml",
  rules:
    "Move one diagonal step forward on dark squares. Captures are compulsory; finish all jumps. Crown on the far edge and end the turn. Kings move both ways. Here a third repeated position or 80 turns without a capture or man move draws.",
  start() {
    const b = range(64).map((i) =>
      ((i % 8) + Math.floor(i / 8)) % 2 === 0
        ? 0
        : i < 24
          ? 1
          : i >= 40
            ? -1
            : 0,
    );
    return [...b, 0, "|1:" + b.join(",") + "|"];
  },
  moves: checkerMoves,
  play: checkerPlay,
  result(b, t) {
    if (!checkerMoves(b, t).length) return -t;
    const key = t + ":" + b.slice(0, 64).join(",");
    return b[64] >= 80 || b[65].split("|").filter((s) => s === key).length >= 3
      ? 0
      : null;
  },
  label: (route) => route.map((i) => coordinate(i, 8)).join(" → "),
  tile: (b, i) => ({ 1: "●", "-1": "○", 2: "♚", "-2": "♔" })[b[i]] || "",
  advice(b, t) {
    const evaluate = (board, side, depth) => {
      const end = this.result(board, side);
      if (end !== null) return end * side * (10000 + depth);
      if (!depth)
        return board
          .slice(0, 64)
          .reduce(
            (sum, p, i) =>
              sum +
              side *
                Math.sign(p) *
                (Math.abs(p) === 2
                  ? 17
                  : 10 +
                    (p > 0 ? Math.floor(i / 8) : 7 - Math.floor(i / 8)) * 0.4),
            0,
          );
      let best = -Infinity;
      for (const m of this.moves(board, side))
        best = Math.max(
          best,
          -evaluate(this.play(board, m, side).board, -side, depth - 1),
        );
      return best;
    };
    let best;
    for (const move of this.moves(b, t)) {
      const rank = -evaluate(this.play(b, move, t).board, -t, 2);
      if (!best || rank > best.rank) best = { move, rank };
    }
    return {
      ...best,
      score: best.rank >= 10000 ? 1 : undefined,
      reason:
        best.rank >= 10000
          ? "This sequence can force the game to end within three turns."
          : "Look ahead three turns for captures, safe exchanges, and a route to promotion. This is a tactical suggestion.",
    };
  },
};
classicBoards.push(checkers);
