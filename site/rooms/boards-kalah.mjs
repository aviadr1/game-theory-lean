// Kalah(6, 4). Pits 0–5 and store 6 belong to South (first player, 1); pits 7–12 and store 13
// to North (−1). Sowing runs counterclockwise: 0 → 5 → 6 → 7 → 12 → 13 → 0.
import { duel, el } from "./boards-kit.mjs";
import { useStyles } from "./kit.mjs";

const storeOf = (t) => (t === 1 ? 6 : 13);
const pitsOf = (t) => (t === 1 ? [0, 1, 2, 3, 4, 5] : [7, 8, 9, 10, 11, 12]);
export const start = (seeds = 4) => ({ pits: [...Array(6).fill(seeds), 0, ...Array(6).fill(seeds), 0], turn: 1 });
export const moves = (s) => pitsOf(s.turn).filter((i) => s.pits[i]);
// Returns the next position; the mover keeps the turn when the last seed lands in their store.
export function play(s, m) {
  const b = [...s.pits],
    t = s.turn,
    store = storeOf(t),
    skip = storeOf(-t);
  let left = b[m],
    i = m;
  b[m] = 0;
  while (left) {
    i = (i + 1) % 14;
    if (i === skip) continue;
    b[i]++;
    left--;
  }
  // Capture: last seed in an empty pit on your own side, opposite pit not empty.
  if (pitsOf(t).includes(i) && b[i] === 1 && b[12 - i] > 0) {
    b[store] += 1 + b[12 - i];
    b[i] = b[12 - i] = 0;
  }
  // When one side has no seeds, each player sweeps their own remaining seeds to their store.
  if (pitsOf(1).every((p) => !b[p]) || pitsOf(-1).every((p) => !b[p]))
    for (const side of [1, -1])
      for (const p of pitsOf(side)) {
        b[storeOf(side)] += b[p];
        b[p] = 0;
      }
  return { pits: b, turn: i === store ? t : -t, again: i === store };
}
export function result(s) {
  if (s.pits[6] + s.pits[13] < 48) return null;
  return { winner: Math.sign(s.pits[6] - s.pits[13]), text: `Final stores: South ${s.pits[6]}, North ${s.pits[13]}.` };
}
// Negamax with alpha-beta (extra turns keep the sign), iterative deepening within `ms`.
export function search(s, ms = 150) {
  const end = Date.now() + ms;
  let timeout = false;
  const value = (st, t) => (st.pits[storeOf(t)] - st.pits[storeOf(-t)]) * 4 + pitsOf(t).reduce((a, p) => a + st.pits[p], 0) - pitsOf(-t).reduce((a, p) => a + st.pits[p], 0) * 1;
  function nega(st, d, a, b) {
    if (result(st)) return 1000 * Math.sign(st.pits[storeOf(st.turn)] - st.pits[storeOf(-st.turn)]) + st.pits[storeOf(st.turn)] - st.pits[storeOf(-st.turn)];
    if (d <= 0) return value(st, st.turn);
    if (Date.now() > end) {
      timeout = true;
      return 0;
    }
    let best = -Infinity;
    for (const m of moves(st)) {
      const nx = play(st, m);
      const v = nx.turn === st.turn ? nega(nx, d - 1, a, b) : -nega(nx, d - 1, -b, -a);
      if (v > best) best = v;
      if (v > a) a = v;
      if (a >= b) break;
    }
    return best;
  }
  let choice = { move: moves(s)[0], value: 0, depth: 0 };
  for (let depth = 1; depth <= 30; depth++) {
    let best = null;
    const order = choice.depth ? [choice.move, ...moves(s).filter((m) => m !== choice.move)] : moves(s);
    for (const m of order) {
      const nx = play(s, m);
      const a = best ? best.value : -Infinity;
      const v = nx.turn === s.turn ? nega(nx, depth - 1, a, Infinity) : -nega(nx, depth - 1, -Infinity, -a);
      if (timeout) break;
      if (!best || v > best.value) best = { move: m, value: v, depth };
    }
    if (timeout) break;
    choice = best;
    if (Math.abs(best.value) >= 1000) break;
  }
  return choice;
}
export const bot = (s) => search(s).move;
const pitName = (i) => (i < 6 ? "S" + (i + 1) : "N" + (i - 6));

export const kalah = {
  id: "kalah-6x4",
  name: "Kalah · 6 pits, 4 seeds",
  source: "catalog/Kalah/Kalah64.toml",
  rules:
    "South moves first. Pick up all seeds in one of your pits and sow them one per pit counterclockwise, into your own store but not your opponent's. Last seed in your store: move again. Last seed in an empty pit of yours with seeds opposite: capture both. When one side is empty, each player banks their own remaining seeds; more than 24 wins.",
  mount(view) {
    useStyles(import.meta.url, "boards.css");
    return duel(view, {
      id: "kalah-6x4",
      sides: { 1: "South", "-1": "North" },
      start: () => start(4),
      turn: (s) => s.turn,
      moves,
      play,
      result,
      bot,
      label: (m) => `pit ${pitName(m)}`,
      swap: "Computer plays South (first)",
      describe: (s) => result(s) ? "" : `South store ${s.pits[6]} · North store ${s.pits[13]}.${s.again ? " Last seed landed in the store: same player moves again." : ""}`,
      draw(view, s, { legal, act }) {
        const box = el("div", "bd-kalah");
        const pit = (i) => {
          const b = el("button", "bd-pit bd-cell");
          b.type = "button";
          b.dataset.cell = i;
          b.append(el("strong", "", String(s.pits[i])), el("small", "", pitName(i)));
          b.setAttribute("aria-label", `pit ${pitName(i)}, ${s.pits[i]} seeds`);
          if (legal.includes(i)) b.addEventListener("click", () => act(i));
          else b.setAttribute("aria-disabled", "true");
          return b;
        };
        const store = (i, name) => {
          const d = el("div", "bd-store");
          d.append(el("strong", "", String(s.pits[i])), el("small", "", name));
          d.setAttribute("aria-label", `${name} store, ${s.pits[i]} seeds`);
          d.setAttribute("role", "img");
          return d;
        };
        const north = el("div", "bd-kalah-row");
        for (const i of [12, 11, 10, 9, 8, 7]) north.append(pit(i));
        const south = el("div", "bd-kalah-row");
        for (const i of [0, 1, 2, 3, 4, 5]) south.append(pit(i));
        const mid = el("div", "bd-kalah-mid");
        mid.append(north, south);
        box.append(store(13, "North"), mid, store(6, "South"));
        view.board.append(box);
      },
      hint(s, { over }) {
        const fact =
          "Known result: Irving, Donkers and Uiterwijk (2000) solved Kalah(6, 4) by computer: the first player wins with perfect play. Rule variants matter; this room captures only when the opposite pit has seeds, and sweeps each side's seeds to its owner at the end.";
        if (over) return fact;
        const again = moves(s).filter((m) => play(s, m).again);
        const { move, depth } = search(s, 200);
        return (
          `Search suggestion (${depth} moves deep, heuristic): pit ${pitName(move)}. ` +
          (again.length ? `Pit${again.length > 1 ? "s" : ""} ${again.map(pitName).join(", ")} end${again.length > 1 ? "" : "s"} in your store for an extra turn. ` : "") +
          fact
        );
      },
    });
  },
};
