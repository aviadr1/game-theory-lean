// Reversi on 6 × 6 and 8 × 8 boards, with passes. Black (1) moves first.
import { duel, el, grid, range, coord } from "./boards-kit.mjs";
import { useStyles } from "./kit.mjs";

export const PASS = -1;
const dirs = [-1, 0, 1].flatMap((dy) => [-1, 0, 1].map((dx) => [dx, dy])).filter(([dx, dy]) => dx || dy);

export function start(n) {
  const cells = Array(n * n).fill(0),
    m = n / 2;
  cells[(m - 1) * n + m - 1] = cells[m * n + m] = -1;
  cells[(m - 1) * n + m] = cells[m * n + m - 1] = 1;
  return { n, cells, turn: 1 };
}
export function flips(n, cells, i, t) {
  if (cells[i]) return [];
  const out = [],
    x0 = i % n,
    y0 = Math.floor(i / n);
  for (const [dx, dy] of dirs) {
    const line = [];
    let x = x0 + dx,
      y = y0 + dy;
    while (x >= 0 && y >= 0 && x < n && y < n && cells[y * n + x] === -t) {
      line.push(y * n + x);
      x += dx;
      y += dy;
    }
    if (line.length && x >= 0 && y >= 0 && x < n && y < n && cells[y * n + x] === t) out.push(...line);
  }
  return out;
}
export const placements = (n, cells, t) => range(n * n).filter((i) => !cells[i] && flips(n, cells, i, t).length);
// Legal moves: placements, or [PASS] when only the opponent can play, or [] at the end.
export function moves(s) {
  const own = placements(s.n, s.cells, s.turn);
  if (own.length) return own;
  return placements(s.n, s.cells, -s.turn).length ? [PASS] : [];
}
export function play(s, i) {
  if (i === PASS) return { ...s, turn: -s.turn };
  const cells = s.cells.with(i, s.turn);
  for (const j of flips(s.n, s.cells, i, s.turn)) cells[j] = s.turn;
  return { ...s, cells, turn: -s.turn };
}
export const count = (cells, t) => cells.filter((v) => v === t).length;
export function result(s) {
  if (moves(s).length) return null;
  const b = count(s.cells, 1),
    w = count(s.cells, -1);
  return { winner: Math.sign(b - w), text: `Final count: Black ${b}, White ${w}.` };
}

// Positional weights: corners are stable, squares next to an empty corner give it away.
export function weights(n) {
  return range(n * n).map((i) => {
    const x = i % n,
      y = Math.floor(i / n),
      ex = Math.min(x, n - 1 - x),
      ey = Math.min(y, n - 1 - y);
    if (!ex && !ey) return 100;
    if (ex === 1 && ey === 1) return -40;
    if ((!ex && ey === 1) || (ex === 1 && !ey)) return -15;
    if (!ex || !ey) return 8;
    if (ex === 1 || ey === 1) return -2;
    return 1;
  });
}
const corners = (n) => [0, n - 1, n * (n - 1), n * n - 1];
function score(s, t, w) {
  const { n, cells } = s;
  let v = 0;
  for (let i = 0; i < n * n; i++) {
    let wi = w[i];
    // Once a corner is taken, its neighbours stop being dangerous.
    if (wi < 0) {
      const x = i % n,
        y = Math.floor(i / n);
      const c = (y < n / 2 ? 0 : n * (n - 1)) + (x < n / 2 ? 0 : n - 1);
      if (cells[c]) wi = 4;
    }
    v += wi * cells[i] * t;
  }
  const mob = placements(n, cells, t).length - placements(n, cells, -t).length;
  return v + 6 * mob;
}
// Negamax with alpha-beta: exact disc difference near the end, heuristic before.
export function search(s, depth, exact, w = weights(s.n)) {
  let nodes = 0;
  function nega(st, d, a, b) {
    nodes++;
    const ms = moves(st);
    if (!ms.length) {
      const diff = count(st.cells, st.turn) - count(st.cells, -st.turn);
      return 10000 * Math.sign(diff) + diff;
    }
    if (d === 0 && !exact) return score(st, st.turn, w);
    const order = ms.length > 1 ? ms.toSorted((x, y) => w[y] - w[x]) : ms;
    let best = -Infinity;
    for (const m of order) {
      const v = -nega(play(st, m), d - 1, -b, -a);
      if (v > best) best = v;
      if (v > a) a = v;
      if (a >= b) break;
    }
    return best;
  }
  const ms = moves(s);
  let best = null;
  for (const m of ms.toSorted((x, y) => w[y] - w[x])) {
    const v = -nega(play(s, m), depth - 1, -Infinity, best ? -best.v : Infinity);
    if (!best || v > best.v) best = { m, v };
  }
  return { ...best, nodes };
}
export function bot(s) {
  if (moves(s)[0] === PASS) return PASS;
  const empty = count(s.cells, 0);
  const exact = empty <= (s.n === 6 ? 12 : 10);
  return search(s, exact ? 64 : s.n === 6 ? 5 : 4, exact).m;
}

function reversiGame(n, source, fact) {
  const id = `reversi-${n}`;
  return {
    id,
    name: `Reversi · ${n} × ${n}`,
    source,
    rules:
      "Black moves first. Place a disc so that it brackets a straight line of opposing discs, which then flip to your colour. If you cannot place, you pass; when neither side can, the most discs wins.",
    mount(view) {
      useStyles(import.meta.url, "boards.css");
      return duel(view, {
        id,
        sides: { 1: "Black", "-1": "White" },
        start: () => start(n),
        turn: (s) => s.turn,
        moves,
        play,
        result,
        bot,
        label: (i) => (i === PASS ? "a pass" : coord(i, n)),
        swap: "Computer plays Black (first)",
        actionMoves: (s, legal) => (legal[0] === PASS ? [["Pass (no legal placement)", PASS]] : []),
        describe: (s) => `Black ${count(s.cells, 1)} · White ${count(s.cells, -1)}. Dashed squares are legal placements.`,
        draw(view, s, { legal, act }) {
          grid(view.board, {
            cols: n,
            count: n * n,
            className: "bd-reversi",
            cell: (i) => ({
              label: `${coord(i, n)}, ${s.cells[i] === 1 ? "black" : s.cells[i] === -1 ? "white" : legal.includes(i) ? "legal placement" : "empty"}`,
              enabled: legal.includes(i),
              cls: s.cells[i] === 1 ? "bd-black" : s.cells[i] === -1 ? "bd-white" : legal.includes(i) ? "bd-legal" : "",
              node: s.cells[i] ? el("span", "bd-disc") : undefined,
            }),
            onPick: act,
          });
        },
        hint(s, { over }) {
          if (over) return fact;
          const m = bot(s);
          const exact = count(s.cells, 0) <= (n === 6 ? 12 : 10);
          return (
            (m === PASS
              ? "You must pass. "
              : `${exact ? "Exact endgame search" : "Heuristic search (a few moves deep, corner-first weights)"} suggests ${coord(m, n)}. `) +
            "Corners can never flip; the squares diagonally next to an empty corner usually hand it over. " +
            fact
          );
        },
      });
    },
  };
}
export const reversi6 = reversiGame(
  6,
  "catalog/Othello/Othello6.toml",
  "Known result: with perfect play 6 × 6 is a second-player (White) win, 16–20 (Feinstein 1993). The computer is not perfect before the endgame.",
);
