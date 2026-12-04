// Gravity four-in-a-row on 6 × 4 and 7 × 6 boards. Cells are row-major with row 0 at the top.
import { duel, el, grid, range, letters } from "./boards-kit.mjs";
import { useStyles } from "./kit.mjs";

export function start(cols, rows) {
  return { cols, rows, cells: Array(cols * rows).fill(0), turn: 1, last: -1 };
}
export const height = (s, c) => range(s.rows).filter((r) => s.cells[r * s.cols + c]).length;
export const moves = (s) => range(s.cols).filter((c) => !s.cells[c]);
export function play(s, c) {
  const r = s.rows - 1 - height(s, c),
    i = r * s.cols + c;
  return { ...s, cells: s.cells.with(i, s.turn), turn: -s.turn, last: i };
}
// All four-cell windows on the board.
const windowCache = new Map();
export function windows(cols, rows) {
  const key = cols + "x" + rows;
  if (!windowCache.has(key)) {
    const out = [];
    for (let r = 0; r < rows; r++)
      for (let c = 0; c < cols; c++)
        for (const [dr, dc] of [
          [0, 1],
          [1, 0],
          [1, 1],
          [1, -1],
        ]) {
          const er = r + 3 * dr,
            ec = c + 3 * dc;
          if (er < rows && ec >= 0 && ec < cols) out.push(range(4).map((k) => (r + k * dr) * cols + c + k * dc));
        }
    windowCache.set(key, out);
  }
  return windowCache.get(key);
}
export function line(s) {
  if (s.last < 0) return null;
  const side = s.cells[s.last];
  return windows(s.cols, s.rows).find((w) => w.includes(s.last) && w.every((i) => s.cells[i] === side)) || null;
}
export function result(s) {
  const l = line(s);
  if (l) return { winner: s.cells[s.last], line: l, text: "Four in a row." };
  return s.cells.includes(0) ? null : { winner: 0, text: "The board is full." };
}

function evaluate(s, side) {
  let v = 0;
  for (const w of windows(s.cols, s.rows)) {
    let a = 0,
      b = 0;
    for (const i of w) {
      if (s.cells[i] === side) a++;
      else if (s.cells[i] === -side) b++;
    }
    if (a && !b) v += a === 3 ? 20 : a === 2 ? 4 : 1;
    else if (b && !a) v -= b === 3 ? 20 : b === 2 ? 4 : 1;
  }
  return v;
}
// Iterative-deepening negamax with alpha-beta and centre-first move order, within `ms` milliseconds.
export function search(s, ms = 200, maxDepth = 42) {
  const end = Date.now() + ms,
    centre = (s.cols - 1) / 2;
  const order = range(s.cols).sort((a, b) => Math.abs(a - centre) - Math.abs(b - centre));
  let timeout = false;
  function nega(st, d, a, b, ply) {
    if (line(st)) return -(1000 - ply);
    if (!st.cells.includes(0)) return 0;
    if (d === 0) return evaluate(st, st.turn);
    if (Date.now() > end) {
      timeout = true;
      return 0;
    }
    let best = -Infinity;
    for (const c of order) {
      if (st.cells[c]) continue;
      const v = -nega(play(st, c), d - 1, -b, -a, ply + 1);
      if (v > best) best = v;
      if (v > a) a = v;
      if (a >= b) break;
    }
    return best;
  }
  let choice = { move: moves(s).sort((a, b) => Math.abs(a - centre) - Math.abs(b - centre))[0], value: 0, depth: 0 };
  for (let depth = 1; depth <= Math.min(maxDepth, s.cells.filter((v) => !v).length); depth++) {
    let best = null;
    for (const c of order) {
      if (s.cells[c]) continue;
      const v = -nega(play(s, c), depth - 1, -Infinity, best ? -best.value : Infinity, 1);
      if (timeout) break;
      if (!best || v > best.value) best = { move: c, value: v, depth };
    }
    if (timeout) break;
    choice = best;
    if (Math.abs(best.value) >= 900) break;
  }
  return choice;
}
export const bot = (s) => search(s).move;

function connectGame(cols, rows, source, fact) {
  const id = `connect-${cols}x${rows}`;
  return {
    id,
    name: `Four in a row · ${cols} × ${rows} gravity`,
    source,
    rules: `Drop a disc into one of the ${cols} columns; it falls to the lowest empty square. Four in a row across, down or diagonally wins. A full board with no four is a draw.`,
    mount(view) {
      useStyles(import.meta.url, "boards.css");
      return duel(view, {
        id,
        sides: { 1: "Yellow", "-1": "Red" },
        start: () => start(cols, rows),
        turn: (s) => s.turn,
        moves,
        play,
        result,
        bot,
        label: (c) => "column " + letters(c),
        swap: "Computer plays Yellow (first)",
        draw(view, s, { legal, act, result: r }) {
          const win = new Set(r?.line ?? []);
          grid(view.board, {
            cols,
            count: cols * rows,
            className: "bd-connect",
            cell: (i) => {
              const c = i % cols;
              return {
                label: `column ${letters(c)}, row ${rows - Math.floor(i / cols)}, ${s.cells[i] === 1 ? "yellow" : s.cells[i] === -1 ? "red" : "empty"}${win.has(i) ? ", winning four" : ""}${legal.includes(c) ? "" : ", column closed"}`,
                enabled: legal.includes(c),
                cls: (s.cells[i] === 1 ? "bd-yellow" : s.cells[i] === -1 ? "bd-redd" : "") + (win.has(i) ? " bd-win" : "") + (i === s.last ? " bd-last" : ""),
                node: el("span", "bd-disc"),
              };
            },
            onPick: (i) => act(i % cols),
          });
          const foot = el("div", "bd-colnames");
          foot.style.setProperty("--cols", cols);
          for (const c of range(cols)) foot.append(el("span", "", letters(c)));
          view.board.append(foot);
        },
        hint(s, { over }) {
          if (over) return fact;
          const { move, value, depth } = search(s, 250);
          const verdict =
            value >= 900
              ? "It forces four in a row within the search horizon."
              : value <= -900
                ? "The search sees a forced loss within its horizon; this delays it longest."
                : `This is a heuristic choice from a ${depth}-move search, not a proof.`;
          return `Try column ${letters(move)}. ${verdict} ${fact}`;
        },
      });
    },
  };
}
export const connect64 = connectGame(
  6,
  4,
  "catalog/ConnectFour/Board6x4SecondWins.toml",
  "Known result (Tromp 2008): on 6 columns × 4 rows the second player wins with perfect play, helped by zugzwang on even-height columns.",
);
