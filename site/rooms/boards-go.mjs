// Go on 9 × 9 and 19 × 19: captures, no suicide, positional superko, area scoring, komi 7.5.
// Black is 1 and moves first; White is −1.
import { duel, el, grid, range, coord } from "./boards-kit.mjs";
import { useStyles } from "./kit.mjs";

export const PASS = -1;
export const KOMI = 7.5;
const adjCache = new Map();
export function adjacent(n) {
  if (!adjCache.has(n))
    adjCache.set(
      n,
      range(n * n).map((i) => {
        const x = i % n,
          y = Math.floor(i / n);
        return [
          [x - 1, y],
          [x + 1, y],
          [x, y - 1],
          [x, y + 1],
        ]
          .filter(([a, b]) => a >= 0 && b >= 0 && a < n && b < n)
          .map(([a, b]) => b * n + a);
      }),
    );
  return adjCache.get(n);
}
// Zobrist-style keys so that superko checks do not compare whole boards.
const zobCache = new Map();
function zobrist(n) {
  if (!zobCache.has(n)) {
    let seed = 12345 + n;
    const r = () => ((seed = (Math.imul(seed, 1103515245) + 12345) >>> 0), seed);
    zobCache.set(n, range(n * n).map(() => [r() ^ (r() << 7), r() ^ (r() << 3), r() ^ (r() << 11), r() ^ (r() << 5)]));
  }
  return zobCache.get(n);
}
const keyOf = (h) => h[0] + ":" + h[1];
function hashToggle(n, h, i, t) {
  const z = zobrist(n)[i],
    o = t === 1 ? 0 : 2;
  return [(h[0] ^ z[o]) >>> 0, (h[1] ^ z[o + 1]) >>> 0];
}

export function start(n) {
  const h = [0, 0];
  return { n, cells: Array(n * n).fill(0), turn: 1, passes: 0, hash: h, seen: new Set([keyOf(h)]), captured: { 1: 0, "-1": 0 }, last: -1 };
}
export function group(n, cells, i) {
  const adj = adjacent(n),
    members = [i],
    seen = new Set([i]),
    libs = new Set();
  for (let q = 0; q < members.length; q++)
    for (const j of adj[members[q]]) {
      if (cells[j] === 0) libs.add(j);
      else if (cells[j] === cells[i] && !seen.has(j)) {
        seen.add(j);
        members.push(j);
      }
    }
  return { members, libs };
}
// The board after `t` plays at `i`, or null if the point is taken, suicide, or repeats a board.
export function place(s, i, t = s.turn) {
  const { n } = s;
  if (s.cells[i]) return null;
  const cells = s.cells.with(i, t);
  let hash = hashToggle(n, s.hash, i, t),
    taken = 0;
  for (const j of adjacent(n)[i])
    if (cells[j] === -t) {
      const g = group(n, cells, j);
      if (!g.libs.size)
        for (const k of g.members) {
          cells[k] = 0;
          hash = hashToggle(n, hash, k, -t);
          taken++;
        }
    }
  if (!group(n, cells, i).libs.size) return null;
  if (s.seen.has(keyOf(hash))) return null;
  return { cells, hash, taken };
}
export const moves = (s) => [...range(s.n * s.n).filter((i) => place(s, i)), PASS];
export function play(s, m) {
  if (m === PASS) return { ...s, turn: -s.turn, passes: s.passes + 1, last: PASS };
  const p = place(s, m);
  const seen = new Set(s.seen);
  seen.add(keyOf(p.hash));
  return {
    ...s,
    cells: p.cells,
    hash: p.hash,
    seen,
    turn: -s.turn,
    passes: 0,
    last: m,
    captured: { ...s.captured, [s.turn]: s.captured[s.turn] + p.taken },
  };
}
// Area score: stones plus empty regions that touch only one colour.
export function area(n, cells) {
  const owner = Array(n * n).fill(0),
    seen = new Set(),
    adj = adjacent(n);
  let black = 0,
    white = 0;
  for (let i = 0; i < n * n; i++) {
    if (cells[i] === 1) black++;
    if (cells[i] === -1) white++;
    if (cells[i] || seen.has(i)) continue;
    const region = [i],
      colours = new Set();
    seen.add(i);
    for (let q = 0; q < region.length; q++)
      for (const j of adj[region[q]]) {
        if (cells[j]) colours.add(cells[j]);
        else if (!seen.has(j)) {
          seen.add(j);
          region.push(j);
        }
      }
    if (colours.size === 1) {
      const c = [...colours][0];
      for (const j of region) owner[j] = c;
      if (c === 1) black += region.length;
      else white += region.length;
    }
  }
  return { black, white: white + KOMI, owner };
}
export function result(s) {
  if (s.passes < 2) return null;
  const { black, white } = area(s.n, s.cells);
  return { winner: black > white ? 1 : -1, text: `Area score: Black ${black}, White ${white} (including komi ${KOMI}).` };
}

// Heuristic move choice: capture, escape atari, avoid self-atari and own eyes, keep to good lines.
export function rank(s, i, random = Math.random) {
  const { n, cells, turn: t } = s;
  const p = place(s, i);
  if (!p) return null;
  const adj = adjacent(n)[i];
  const { owner } = area(n, cells);
  if (owner[i] === t) return null; // inside own territory: never useful under area scoring
  if (adj.every((j) => cells[j] === t)) return null; // own eye
  const mine = group(n, p.cells, i);
  let v = 10 * p.taken;
  // Rescue own groups that were in atari.
  for (const j of adj) if (cells[j] === t && group(n, cells, j).libs.size === 1) v += 6 * group(n, cells, j).members.length;
  for (const j of adj)
    if (p.cells[j] === -t) {
      const libs = group(n, p.cells, j).libs.size;
      if (libs === 1) v += 3 + group(n, p.cells, j).members.length;
    }
  if (mine.libs.size === 1 && !p.taken) v -= 8 * mine.members.length;
  v += 0.4 * Math.min(mine.libs.size, 4);
  if (owner[i] === -t && !p.taken) v -= n === 19 ? 1 : 4; // invading settled area rarely works
  const x = i % n,
    y = Math.floor(i / n),
    edge = Math.min(x, y, n - 1 - x, n - 1 - y);
  const stones = cells.filter(Boolean).length;
  if (stones < n * 1.5) v += edge === (n === 19 ? 3 : 2) ? 2 : edge === 2 ? 1.5 : edge <= 1 ? -2 : 0;
  else if (edge === 0) v -= 0.5;
  if (s.last >= 0 && Math.abs((s.last % n) - x) + Math.abs(Math.floor(s.last / n) - y) <= 2) v += 0.8;
  return v + random() * 0.6;
}
export function bot(s, random = Math.random) {
  const { n, cells, turn: t } = s;
  // Answer a pass when ahead and the board is nearly settled, so the game can end.
  if (s.passes === 1) {
    const { black, white, owner } = area(n, cells);
    const open = owner.filter((o, i) => !o && !cells[i]).length;
    if ((black - white) * t > 0 && open <= n) return PASS;
  }
  let best = PASS,
    top = 0.5;
  for (let i = 0; i < n * n; i++) {
    if (cells[i]) continue;
    const v = rank(s, i, random);
    if (v !== null && v > top) {
      top = v;
      best = i;
    }
  }
  return best;
}

function goGame(n) {
  const id = `go-${n}`;
  const stars = n === 9 ? [20, 24, 40, 56, 60] : [3, 9, 15].flatMap((y) => [3, 9, 15].map((x) => y * 19 + x));
  return {
    id,
    name: `Go · ${n} × ${n}`,
    source: "catalog/Go/Go19.toml",
    rules: `Black moves first. Place a stone on an empty point; groups with no empty neighbour are captured. Suicide and repeating any earlier board are illegal. After two passes, stones plus surrounded empty points are counted; White gets komi ${KOMI}. Capture dead stones before passing.`,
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
        bot: (s) => bot(s),
        label: (m) => (m === PASS ? "a pass" : coord(m, n)),
        swap: "Computer plays Black (first)",
        actionMoves: (s, legal) => (legal.includes(PASS) ? [["Pass", PASS]] : []),
        describe(s) {
          if (result(s)) return "";
          const { black, white } = area(n, s.cells);
          return `Captures: Black ${s.captured[1]}, White ${s.captured[-1]}. Area now: Black ${black}, White ${white} with komi.${s.passes === 1 ? " One pass: another pass ends the game." : ""}`;
        },
        draw(view, s, { legal, act }) {
          const ok = new Set(legal);
          grid(view.board, {
            cols: n,
            count: n * n,
            className: `bd-go bd-go-${n}`,
            cell: (i) => {
              const x = i % n,
                y = Math.floor(i / n);
              const cls = [
                s.cells[i] === 1 ? "bd-black" : s.cells[i] === -1 ? "bd-white" : "",
                x === 0 ? "bd-l" : "",
                x === n - 1 ? "bd-r" : "",
                y === 0 ? "bd-t" : "",
                y === n - 1 ? "bd-b" : "",
                stars.includes(i) ? "bd-star" : "",
                i === s.last ? "bd-last" : "",
              ].join(" ");
              return {
                label: `${coord(i, n)}, ${s.cells[i] === 1 ? "black" : s.cells[i] === -1 ? "white" : "empty"}`,
                enabled: ok.has(i),
                cls,
                node: s.cells[i] ? el("span", "bd-stone") : undefined,
              };
            },
            onPick: act,
          });
        },
        hint(s, { over }) {
          const fact =
            n === 19
              ? "Nobody knows who wins 19 × 19 Go with perfect play; the challenge is a moonshot. "
              : "This 9 × 9 board is practice for the 19 × 19 challenge, whose outcome under perfect play is unknown. ";
          if (over) return fact;
          const m = bot(s);
          return (
            fact +
            (m === PASS
              ? "Heuristic suggestion: pass; no move looks useful to the computer. "
              : `Heuristic suggestion: ${coord(m, n)} (it weighs captures, saving groups in atari, liberties and good opening lines). `) +
            "The computer reads no further ahead than that, so its advice is a guide, not a proof."
          );
        },
      });
    },
  };
}
export const go9 = goGame(9);
export const go19 = goGame(19);
