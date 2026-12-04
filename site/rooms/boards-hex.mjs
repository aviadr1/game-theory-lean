// Hex on n × n rhombus boards. Red (first) joins top to bottom; Blue (second) joins left to right.
import { duel, el, grid, range, coord } from "./boards-kit.mjs";
import { useStyles } from "./kit.mjs";

const steps = [
  [0, 1],
  [0, -1],
  [1, 0],
  [-1, 0],
  [-1, 1],
  [1, -1],
];
export function neighbors(n, i) {
  const r = Math.floor(i / n),
    c = i % n;
  return steps
    .map(([dr, dc]) => [r + dr, c + dc])
    .filter(([a, b]) => a >= 0 && b >= 0 && a < n && b < n)
    .map(([a, b]) => a * n + b);
}
const isStart = (n, i, side) => (side === 1 ? i < n : i % n === 0);
const isEnd = (n, i, side) => (side === 1 ? i >= n * (n - 1) : i % n === n - 1);

export const start = (n) => ({ n, cells: Array(n * n).fill(0), turn: 1 });
export const moves = (s) => range(s.n * s.n).filter((i) => !s.cells[i]);
export const play = (s, i) => ({ ...s, cells: s.cells.with(i, s.turn), turn: -s.turn });

// A shortest chain of `side` stones joining its two edges, or null.
export function chain(n, cells, side) {
  const parent = new Map(),
    queue = [];
  for (let i = 0; i < n * n; i++)
    if (cells[i] === side && isStart(n, i, side)) {
      parent.set(i, -1);
      queue.push(i);
    }
  for (let q = 0; q < queue.length; q++) {
    const i = queue[q];
    if (isEnd(n, i, side)) {
      const path = [];
      for (let j = i; j >= 0; j = parent.get(j)) path.push(j);
      return path.reverse();
    }
    for (const j of neighbors(n, i))
      if (cells[j] === side && !parent.has(j)) {
        parent.set(j, i);
        queue.push(j);
      }
  }
  return null;
}
export function result(s) {
  for (const side of [1, -1]) {
    const path = chain(s.n, s.cells, side);
    if (path) return { winner: side, chain: path, text: `Winning chain: ${path.map((i) => coord(i, s.n)).join(" – ")}.` };
  }
  return null;
}

// Fewest empty cells `side` still needs to join its edges (own stones are free; 0-1 BFS).
export function distance(n, cells, side) {
  const dist = Array(n * n).fill(Infinity),
    deque = [];
  for (let i = 0; i < n * n; i++)
    if (isStart(n, i, side) && cells[i] !== -side) {
      dist[i] = cells[i] === side ? 0 : 1;
      deque.push(i);
    }
  deque.sort((a, b) => dist[a] - dist[b]);
  let best = Infinity;
  while (deque.length) {
    const i = deque.shift();
    if (isEnd(n, i, side)) best = Math.min(best, dist[i]);
    for (const j of neighbors(n, i)) {
      if (cells[j] === -side) continue;
      const d = dist[i] + (cells[j] === side ? 0 : 1);
      if (d < dist[j]) {
        dist[j] = d;
        if (cells[j] === side) deque.unshift(j);
        else deque.push(j);
      }
    }
  }
  return best;
}
// Shortest-path heuristic with a one-move lookahead for the opponent's best reply.
export function evaluate(n, cells, side) {
  const mine = distance(n, cells, side),
    theirs = distance(n, cells, -side);
  if (mine === 0) return 1000;
  if (theirs === 0) return -1000;
  return theirs - mine;
}
export function bot(s, random = Math.random) {
  const { n, cells, turn } = s,
    centre = (n - 1) / 2;
  const free = moves(s);
  const quick = free.map((i) => {
    const r = Math.floor(i / n),
      c = i % n;
    const v = evaluate(n, cells.with(i, turn), turn) - 0.05 * (Math.abs(r - centre) + Math.abs(c - centre) + Math.abs(r + c - 2 * centre) / 2) + random() * 0.01;
    return { i, v };
  });
  quick.sort((a, b) => b.v - a.v);
  if (quick[0].v >= 1000) return quick[0].i;
  let best = null;
  for (const { i, v } of quick.slice(0, 8)) {
    const after = cells.with(i, turn);
    let worst = Infinity;
    for (let j = 0; j < n * n; j++) if (!after[j]) worst = Math.min(worst, evaluate(n, after.with(j, -turn), turn));
    const score = (worst === Infinity ? v : worst) + v * 0.01;
    if (!best || score > best.score) best = { i, score };
  }
  return best.i;
}

function hexGame(n) {
  return {
    id: `hex-${n}`,
    name: `Hex · ${n} × ${n}`,
    source: "catalog/Hex/FirstPlayerWins.toml",
    rules:
      "Red moves first and joins the top and bottom edges; Blue joins left and right. Take turns placing a stone on any empty hexagon. A full board always contains exactly one winning chain, so there are no draws.",
    mount(view) {
      useStyles(import.meta.url, "boards.css");
      return duel(view, {
        id: `hex-${n}`,
        sides: { 1: "Red", "-1": "Blue" },
        start: () => start(n),
        turn: (s) => s.turn,
        moves,
        play,
        result,
        bot: (s) => bot(s),
        label: (i) => coord(i, n),
        swap: "Computer plays Red (first)",
        describe: (s) =>
          "Red ↕ top to bottom · Blue ↔ left to right." +
          (result(s) ? "" : ` Fewest stones still needed: Red ${distance(n, s.cells, 1)}, Blue ${distance(n, s.cells, -1)}.`),
        draw(view, s, { legal, act, result: r }) {
          const win = new Set(r?.chain ?? []);
          const wrap = el("div", "bd-hex");
          wrap.style.setProperty("--n", n);
          wrap.append(el("div", "bd-hex-edge bd-red"));
          grid(wrap, {
            cols: n,
            count: n * n,
            className: "bd-hex-grid",
            rowClass: "bd-hex-row",
            cell: (i) => ({
              label: `${coord(i, n)}, ${s.cells[i] === 1 ? "Red" : s.cells[i] === -1 ? "Blue" : "empty"}${win.has(i) ? ", winning chain" : ""}`,
              enabled: legal.includes(i),
              cls: (s.cells[i] === 1 ? "bd-red" : s.cells[i] === -1 ? "bd-blue" : "") + (win.has(i) ? " bd-win" : ""),
              text: s.cells[i] ? "" : coord(i, n),
            }),
            onPick: act,
          });
          wrap.append(el("div", "bd-hex-edge bd-red"));
          view.board.append(wrap);
        },
        hint(s, { over }) {
          const proved =
            "Proved results: Hex never ends in a draw (Gale 1979, equivalent to Brouwer's fixed-point theorem), and the first player has a winning strategy on every n × n board (Nash's strategy-stealing argument; it does not say which move wins).";
          if (over) return proved;
          const m = bot(s);
          return `Heuristic suggestion: ${coord(m, n)}. It is chosen by comparing how many empty cells each side still needs (shortest paths), looking one reply ahead. Two stones with two shared empty neighbours (a bridge) cannot be cut. ${proved}`;
        },
      });
    },
  };
}
export const hex5 = hexGame(5);
export const hex7 = hexGame(7);
