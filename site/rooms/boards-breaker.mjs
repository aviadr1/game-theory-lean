// Maker–Breaker k-in-a-row on a 19 × 19 window of Z². Maker (1) moves first; Breaker is −1.
import { duel, el, grid, range, coord } from "./boards-kit.mjs";
import { useStyles } from "./kit.mjs";

export const W = 19;
export const CAP = 80; // Maker moves before the match is called for Breaker.

const lineCache = new Map();
// Every k-cell line inside the window, and the lines through each cell.
export function lines(k) {
  if (!lineCache.has(k)) {
    const all = [];
    for (let y = 0; y < W; y++)
      for (let x = 0; x < W; x++)
        for (const [dx, dy] of [
          [1, 0],
          [0, 1],
          [1, 1],
          [1, -1],
        ]) {
          const ex = x + (k - 1) * dx,
            ey = y + (k - 1) * dy;
          if (ex < W && ey >= 0 && ey < W) all.push(range(k).map((t) => (y + t * dy) * W + x + t * dx));
        }
    const through = range(W * W).map(() => []);
    all.forEach((l, id) => l.forEach((i) => through[i].push(id)));
    lineCache.set(k, { all, through });
  }
  return lineCache.get(k);
}

// Hales–Jewett pairing on the 8 × 8 torus: each cell names the direction of its partner.
// Every row, column, diagonal and anti-diagonal of the torus holds exactly one domino in its
// own direction, so every 9 consecutive cells on a line of Z² contain a whole domino.
const pattern = [
  "RLDDDDDD",
  "RLUUUUUU",
  "RLZZZEEE",
  "QPPPRLQQ",
  "DDEZRLEZ",
  "UUPQRLPQ",
  "RLZZZEEE",
  "QPPPRLQQ",
];
const offsets = { R: [1, 0], L: [-1, 0], D: [0, 1], U: [0, -1], E: [1, 1], Q: [-1, -1], Z: [-1, 1], P: [1, -1] };
export function partner(x, y) {
  const [dx, dy] = offsets[pattern[((y % 8) + 8) % 8][((x % 8) + 8) % 8]];
  return [x + dx, y + dy];
}
export function partnerIndex(i) {
  const [x, y] = partner(i % W, Math.floor(i / W));
  return x >= 0 && y >= 0 && x < W && y < W ? y * W + x : -1;
}

export const start = (k) => ({ k, cells: Array(W * W).fill(0), turn: 1, makerMoves: 0, last: -1 });
export const moves = (s) => range(W * W).filter((i) => !s.cells[i]);
export function play(s, i) {
  return { ...s, cells: s.cells.with(i, s.turn), turn: -s.turn, makerMoves: s.makerMoves + (s.turn === 1), last: i };
}
export function result(s) {
  const { all } = lines(s.k);
  const done = all.find((l) => l.every((i) => s.cells[i] === 1));
  if (done) return { winner: 1, line: done, text: `Maker completed ${s.k} in a row.` };
  if (all.every((l) => l.some((i) => s.cells[i] === -1)))
    return { winner: -1, text: `Every line of ${s.k} in the window holds a Breaker stone.` };
  if (s.makerMoves >= CAP && s.turn === 1)
    return { winner: -1, text: `Breaker survived the ${CAP}-move cap.` };
  return null;
}

// Erdős–Selfridge-style danger: a live line (no Breaker stone) with m Maker stones weighs 4^m.
export function danger(s, i) {
  const { all, through } = lines(s.k);
  let v = 0;
  for (const id of through[i]) {
    let m = 0,
      dead = false;
    for (const j of all[id]) {
      if (s.cells[j] === -1) {
        dead = true;
        break;
      }
      if (s.cells[j] === 1) m++;
    }
    if (!dead) v += m === s.k - 1 ? 1e9 : 4 ** m;
  }
  return v;
}
function bestByDanger(s, random) {
  const c = (W - 1) / 2;
  let best = -1,
    top = -Infinity;
  for (let i = 0; i < W * W; i++) {
    if (s.cells[i]) continue;
    const v = danger(s, i) - 0.01 * (Math.abs((i % W) - c) + Math.abs(Math.floor(i / W) - c)) + random() * 0.001;
    if (v > top) {
      top = v;
      best = i;
    }
  }
  return best;
}
// Breaker: for k ≥ 9 answer with the pairing partner (a proved blocking strategy); otherwise,
// and when the partner is off the window, block the most dangerous cell.
export function breakerMove(s, random = Math.random) {
  if (s.k >= 9 && s.last >= 0 && s.cells[s.last] === 1) {
    const p = partnerIndex(s.last);
    if (p >= 0 && !s.cells[p]) return p;
  }
  return bestByDanger(s, random);
}
// Maker: complete a line if possible, else grow the most promising live lines.
export const makerMove = (s, random = Math.random) => bestByDanger(s, random);
export const bot = (s) => (s.turn === 1 ? makerMove(s) : breakerMove(s));

function breakerGame(k) {
  const id = `breaker-${k}`;
  const open = k <= 7;
  return {
    id,
    name: `Maker–Breaker · ${k} in a row`,
    source: `catalog/KInARow/BreakerWins${k}.toml`,
    rules: `Maker moves first; then players alternate claiming empty points of a ${W} × ${W} window. Maker wins with ${k} in a row across, down or diagonally. Breaker wins by putting a stone in every possible line, or by lasting ${CAP} Maker moves.`,
    mount(view) {
      useStyles(import.meta.url, "boards.css");
      return duel(view, {
        id,
        sides: { 1: "Maker", "-1": "Breaker" },
        start: () => (view.setup?.moves ?? []).reduce(play, start(k)),
        turn: (s) => s.turn,
        moves,
        play,
        result,
        bot,
        label: (i) => coord(i, W),
        swap: "Play Breaker (computer is Maker)",
        describe: (s) => `Maker ● · Breaker ×. Maker moves: ${s.makerMoves} of ${CAP}.`,
        draw(view, s, { legal, act, result: r }) {
          const win = new Set(r?.line ?? []);
          const legalSet = new Set(legal);
          grid(view.board, {
            cols: W,
            count: W * W,
            className: "bd-breaker",
            cell: (i) => ({
              label: `${coord(i, W)}, ${s.cells[i] === 1 ? "Maker" : s.cells[i] === -1 ? "Breaker" : "empty"}`,
              enabled: legalSet.has(i),
              cls: (s.cells[i] === 1 ? "bd-maker" : s.cells[i] === -1 ? "bd-breaker-stone" : "") + (win.has(i) ? " bd-win" : "") + (i === s.last ? " bd-last" : ""),
              node: s.cells[i] ? el("span", "bd-mark") : undefined,
            }),
            onPick: act,
          });
        },
        hint(s, { over }) {
          const theory = open
            ? `Open problem: nobody knows whether Breaker can always stop ${k} in a row on the infinite grid (Maker wins for k ≤ 5, Breaker for k ≥ 8). `
            : k === 8
              ? "Known (Zetters/Brouwer 1980): Breaker wins 8 in a row, but not by pairing. A pairing strategy answers each Maker move with a fixed partner cell; to block every line, each line of k needs its own domino along it. Per cell there are 4 lines (one per direction) to block, and each cell's half-domino lies in k − 1 lines of one direction, so pairing needs (k − 1)/2 ≥ 4, i.e. k ≥ 9. For k = 8 Brouwer instead tiles the plane with 12-cell Z-shaped pieces and wins a local game on each. "
              : "Known (Hales–Jewett): Breaker wins 9 in a row by pairing. The plane is tiled by an 8 × 8 periodic pattern of dominoes (across, down and both diagonals) so that every 9 consecutive cells on a line contain a whole domino in that line's direction. Breaker answers each Maker move with its partner, so Maker never owns a whole domino and never completes a line. ";
          if (over) return theory;
          const m = bot(s);
          const how =
            s.turn === -1 && k >= 9 && s.last >= 0 && partnerIndex(s.last) === m
              ? `Breaker's pairing reply: ${coord(m, W)}, the partner of Maker's last stone.`
              : `${s.turn === 1 ? "Maker" : "Breaker"} heuristic: ${coord(m, W)}, the point on the most live lines weighted by 4^(Maker stones) (an Erdős–Selfridge-style potential).`;
          return how + " " + theory + (k >= 9 ? "The computer's Breaker uses that pairing, so it cannot lose." : "The computer is heuristic.");
        },
      });
    },
  };
}
export const breakers = [6, 7, 8, 9].map(breakerGame);
