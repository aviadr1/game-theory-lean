// Small exactly-solved games: Chomp 4 × 6, Sylver coinage, a tic-tac-toe fork, two-heap Nim, Wythoff.
import { duel, el, grid, range, coord } from "./boards-kit.mjs";
import { useStyles } from "./kit.mjs";

/* ---------- Chomp on 4 rows × 6 columns: a position is the list of row lengths. ---------- */
export const chompStart = () => ({ rows: [6, 6, 6, 6], turn: 1 });
export const chompMoves = (s) => s.rows.flatMap((len, r) => range(len).filter((c) => r || c).map((c) => [r, c]));
export const chompPlay = (s, [r, c]) => ({ rows: s.rows.map((len, i) => (i >= r ? Math.min(len, c) : len)), turn: -s.turn });
const chompMemo = new Map();
// True when the player to move wins (only the poison left means the mover has lost).
export function chompWins(rows) {
  const key = rows.join();
  if (!chompMemo.has(key))
    chompMemo.set(key, chompMoves({ rows }).some((m) => !chompWins(chompPlay({ rows }, m).rows)));
  return chompMemo.get(key);
}
export const chompWinning = (s) => chompMoves(s).filter((m) => !chompWins(chompPlay(s, m).rows));
export function chompBot(s) {
  const good = chompWinning(s);
  if (good.length) return good[0];
  // Losing: take a single corner square to prolong the game.
  const ms = chompMoves(s);
  return ms.find(([r, c]) => c === s.rows[r] - 1 && (r === s.rows.length - 1 || s.rows[r + 1] < s.rows[r])) || ms[0];
}
const square = ([r, c]) => coord(r * 6 + c, 6);
export const chomp46 = {
  id: "chomp-4x6",
  name: "Chomp · 4 × 6",
  source: "catalog/Chomp/FirstPlayerWins.toml",
  rules:
    "Bite any remaining square; it and every square below and to its right disappear. The poisoned square A1 cannot be bitten: whoever leaves only the poison wins.",
  mount(view) {
    useStyles(import.meta.url, "boards.css");
    return duel(view, {
      id: "chomp-4x6",
      sides: { 1: "Player 1", "-1": "Player 2" },
      start: chompStart,
      turn: (s) => s.turn,
      moves: chompMoves,
      play: chompPlay,
      result: (s) => (chompMoves(s).length ? null : { winner: -s.turn, text: "Only the poison is left." }),
      bot: chompBot,
      label: square,
      swap: "Computer moves first",
      describe: () => "Poison ☠ at A1, top left.",
      draw(view, s, { legal, act }) {
        const key = (r, c) => legal.some(([a, b]) => a === r && b === c);
        grid(view.board, {
          cols: 6,
          count: 24,
          className: "bd-chomp",
          cell: (i) => {
            const r = Math.floor(i / 6),
              c = i % 6,
              here = c < s.rows[r];
            return {
              label: `${coord(i, 6)}, ${!i ? "poison" : here ? "chocolate" : "eaten"}`,
              enabled: key(r, c),
              cls: !i ? "bd-poison" : here ? "bd-choc" : "bd-eaten",
              text: !i ? "☠" : "",
            };
          },
          onPick: (i) => act([Math.floor(i / 6), i % 6]),
        });
      },
      hint(s, { over }) {
        const theory =
          "Strategy stealing proves the first player wins every rectangle bigger than 1 × 1: if biting only the far corner lost, the first player could have made the winning reply first. Gale's conjecture (open in general) says that far-corner bite always loses for boards at least 3 × 3; on this 4 × 6 board the exact solver confirms that biting F4 first is not a winning start.";
        if (over) return theory;
        const good = chompWinning(s);
        return (
          (good.length
            ? `Exact solver: bite ${good.map(square).join(" or ")} to leave a losing position for your opponent. `
            : "Exact solver: every bite here loses against perfect play; take a small bite and hope for a slip. ") + theory
        );
      },
    });
  },
};

/* ---------- Sylver coinage, with numbers limited to 1–200 in this room. ---------- */
export const LIMIT = 200;
// rep[x] says whether x is a sum of named numbers (with repetition).
export function representable(named, limit = LIMIT) {
  const rep = new Uint8Array(limit + 1);
  rep[0] = 1;
  for (const m of named) for (let x = m; x <= limit; x++) if (rep[x - m]) rep[x] = 1;
  return rep;
}
export const sylverStart = () => ({ named: [], turn: 1 });
export const sylverLegal = (s) => range(LIMIT).map((k) => k + 1).filter((x) => !representable(s.named)[x]);
export const sylverPlay = (s, m) => ({ named: [...s.named, m], turn: -s.turn });
export const sylverResult = (s) =>
  s.named.includes(1) ? { winner: s.turn, text: "1 was named." } : null;
const isPrime = (p) => p >= 2 && range(Math.floor(Math.sqrt(p)) - 1).every((d) => p % (d + 2));
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
// Exact search over the remaining legal numbers (excluding 1), with a node budget.
export function sylverSolve(named, budget = 20000) {
  const memo = new Map();
  let nodes = 0;
  function wins(rep) {
    const legal = [];
    for (let x = 2; x <= LIMIT; x++) if (!rep[x]) legal.push(x);
    if (!legal.length) return false; // must name 1
    const key = legal.join();
    if (memo.has(key)) return memo.get(key);
    if (++nodes > budget) throw new Error("budget");
    let win = false;
    for (const m of legal) {
      const next = rep.slice();
      for (let x = m; x <= LIMIT; x++) if (next[x - m]) next[x] = 1;
      if (!wins(next)) {
        win = true;
        break;
      }
    }
    memo.set(key, win);
    return win;
  }
  const rep = representable(named);
  const legal = range(LIMIT - 1).map((k) => k + 2).filter((x) => !rep[x]);
  if (legal.length > 40) return undefined;
  try {
    return legal.filter((m) => !wins(representable([...named, m])));
  } catch {
    return undefined;
  }
}
// Known theory first, then exact search on small positions, then a safe heuristic.
export function sylverAdvice(s) {
  const legal = sylverLegal(s).filter((x) => x > 1);
  if (!legal.length) return { move: 1, why: "Only 1 is left, so the mover must name it and lose." };
  const finish = legal.find((m) => sylverLegal(sylverPlay(s, m)).length === 1);
  if (finish) return { move: finish, why: `Naming ${finish} makes every other number up to ${LIMIT} a sum of named numbers, so your opponent must name 1.`, sure: true };
  if (!s.named.length) return { move: 5, why: "Hutchings's theorem: every prime p ≥ 5 is a winning opening (by strategy stealing; no explicit strategy is known)." };
  if (s.named.length === 1) {
    const a = s.named[0];
    const p = [...range(a)].map((k) => k + 5).find((q) => q <= a && a % q === 0 && isPrime(q) && q < a);
    if (p) return { move: p, why: `${a} is composite with prime factor ${p} ≥ 5; replying ${p} is the known winning answer.`, sure: true };
  }
  const solved = s.named.reduce(gcd, 0) === 1 ? sylverSolve(s.named) : undefined;
  if (solved?.length) return { move: solved[0], why: "Exact search of this small position: it leaves your opponent with no winning reply.", sure: true };
  const safe = legal.length > 60 ? [] : legal.filter((m) => !sylverLegal(sylverPlay(s, m)).some((r) => r > 1 && sylverLegal(sylverPlay(sylverPlay(s, m), r)).length === 1));
  const pool = safe.length ? safe : legal;
  return {
    move: pool[Math.floor(pool.length / 2)],
    why: solved ? "Exact search says every move loses here; this one at least gives no one-move finish." : "Heuristic: this move does not hand your opponent a one-move finish.",
  };
}
export const sylverOpen = {
  id: "sylver-open",
  name: "Sylver coinage · open start",
  source: "catalog/SylverCoinage/HutchingsTheorem.toml",
  rules: `Take turns naming a positive whole number that is not a sum of numbers already named (repeats allowed). Whoever names 1 loses. In this room you may name only 1–${LIMIT}; when no number from 2 to ${LIMIT} is left you must name 1. The real game has no upper limit, so large legal numbers can matter there.`,
  mount(view) {
    useStyles(import.meta.url, "boards.css");
    return duel(view, {
      id: "sylver-open",
      sides: { 1: "Player 1", "-1": "Player 2" },
      start: () => view.setup?.openingNumber
        ? sylverPlay(sylverStart(), view.setup.openingNumber)
        : sylverStart(),
      turn: (s) => s.turn,
      moves: sylverLegal,
      play: sylverPlay,
      result: sylverResult,
      bot: (s) => sylverAdvice(s).move,
      label: (m) => String(m),
      swap: "Computer names first",
      describe: (s) =>
        s.named.length
          ? `Named: ${s.named.join(", ")}. Numbers 2–${LIMIT} still legal: ${sylverLegal(s).filter((x) => x > 1).length}.`
          : "Nothing named yet. Greyed numbers are sums of named numbers.",
      draw(view, s, { legal, act }) {
        const rep = representable(s.named);
        grid(view.board, {
          cols: 10,
          count: LIMIT,
          className: "bd-sylver",
          cell: (i) => {
            const x = i + 1;
            const named = s.named.includes(x);
            return {
              label: `${x}${named ? ", named" : rep[x] ? ", already a sum" : x === 1 ? ", loses" : ""}`,
              enabled: legal.includes(x),
              cls: named ? "bd-named" : rep[x] ? "bd-gone" : x === 1 ? "bd-one" : "",
              text: String(x),
            };
          },
          onPick: (i) => act(i + 1),
        });
      },
      hint(s, { over }) {
        const theory =
          "Known: 1 loses; opening 2 or 3 loses (reply 3 or 2); every prime ≥ 5 is a winning opening (Hutchings, non-constructive); a composite opening with a prime factor p ≥ 5 loses to the reply p. Whether 16 is a winning opening is Conway's open prize problem.";
        if (over) return theory;
        const a = sylverAdvice(s);
        return `Suggestion: ${a.move}. ${a.why} ${theory}`;
      },
    });
  },
};

/* ---------- Tic-tac-toe from X A1, O B1, X B2, O C3, with X to move. ---------- */
const triples = [
  [0, 1, 2],
  [3, 4, 5],
  [6, 7, 8],
  [0, 3, 6],
  [1, 4, 7],
  [2, 5, 8],
  [0, 4, 8],
  [2, 4, 6],
];
export const forkStart = () => ({ cells: [1, -1, 0, 0, 1, 0, 0, 0, -1], turn: 1 });
export const tttLine = (cells) => triples.find((l) => cells[l[0]] && l.every((i) => cells[i] === cells[l[0]])) || null;
export const tttMoves = (s) => (tttLine(s.cells) ? [] : range(9).filter((i) => !s.cells[i]));
export const tttPlay = (s, i) => ({ cells: s.cells.with(i, s.turn), turn: -s.turn });
export function tttResult(s) {
  const l = tttLine(s.cells);
  if (l) return { winner: s.cells[l[0]], line: l, text: "Three in a row." };
  return s.cells.includes(0) ? null : { winner: 0, text: "The board is full." };
}
// Exact value for the player to move: 1 win, 0 draw, −1 loss.
export function tttValue(s) {
  const r = tttResult(s);
  if (r) return r.winner * s.turn;
  return Math.max(...tttMoves(s).map((i) => -tttValue(tttPlay(s, i))));
}
export const tttBest = (s) => tttMoves(s).filter((i) => -tttValue(tttPlay(s, i)) === tttValue(s));
const cellName = (i) => coord(i, 3);
export const fork = {
  id: "fork",
  name: "Tic-tac-toe · find the fork",
  source: "catalog/MNK/CornerFork.toml",
  rules:
    "The game starts after X A1, O B1, X B2, O C3; X to move. Make three in a row across, down or diagonally. Find the move that makes two threats at once.",
  mount(view) {
    useStyles(import.meta.url, "boards.css");
    return duel(view, {
      id: "fork",
      sides: { 1: "X", "-1": "O" },
      start: forkStart,
      turn: (s) => s.turn,
      moves: tttMoves,
      play: tttPlay,
      result: tttResult,
      bot: (s) => tttBest(s)[0],
      label: cellName,
      draw(view, s, { legal, act, result: r }) {
        const win = new Set(r?.line ?? []);
        grid(view.board, {
          cols: 3,
          count: 9,
          className: "bd-ttt",
          cell: (i) => ({
            label: `${cellName(i)}, ${s.cells[i] === 1 ? "X" : s.cells[i] === -1 ? "O" : "empty"}`,
            enabled: legal.includes(i),
            cls: win.has(i) ? "bd-win" : "",
            text: s.cells[i] === 1 ? "X" : s.cells[i] === -1 ? "O" : "",
          }),
          onPick: act,
        });
      },
      hint(s, { over }) {
        const theory = "The Lean challenge asks for a proof that X forces a win from this position.";
        if (over) return theory;
        const best = tttBest(s),
          v = tttValue(s);
        const threats = (cells, side) => triples.filter((l) => l.filter((i) => cells[i] === side).length === 2 && l.some((i) => !cells[i])).length;
        if (s.turn === 1 && v === 1) {
          const forks = best.filter((i) => threats(s.cells.with(i, 1), 1) >= 2);
          return `Exact solver: ${best.map(cellName).join(" or ")} wins for X${forks.length ? `; ${forks.map(cellName).join(" and ")} make two threats at once, and O can block only one` : ""}. ${theory}`;
        }
        return `Exact solver: best is ${best.map(cellName).join(" or ")} (${v === 1 ? "wins" : v === 0 ? "draws" : "loses against perfect play"}). ${theory}`;
      },
    });
  },
};

/* ---------- Nim from two equal heaps. ---------- */
export const nimStart = (a = 6, b = 6) => ({ heaps: [a, b], turn: 1 });
export const nimMoves = (s) => s.heaps.flatMap((h, i) => range(h).map((left) => [i, left]));
export const nimPlay = (s, [i, left]) => ({ heaps: s.heaps.with(i, left), turn: -s.turn });
export const nimResult = (s) => (s.heaps.some(Boolean) ? null : { winner: -s.turn, text: "The last stone was taken." });
export function nimBot(s) {
  const x = s.heaps[0] ^ s.heaps[1];
  if (x) {
    const i = (s.heaps[0] ^ x) < s.heaps[0] ? 0 : 1;
    return [i, s.heaps[i] ^ x];
  }
  const i = s.heaps[0] >= s.heaps[1] ? 0 : 1;
  return [i, s.heaps[i] - 1];
}
const heapName = (i) => "heap " + "AB"[i];
function heapsView(view, s, legal, act, names) {
  const box = el("div", "bd-heaps");
  s.heaps.forEach((h, i) => {
    const row = el("div", "bd-heap");
    row.append(el("strong", "", `${names[i]} · ${h}`));
    const stones = el("div", "bd-stones");
    range(h).forEach((k) => {
      const b = el("button", "bd-stone-btn bd-cell");
      b.type = "button";
      b.dataset.cell = i * 100 + k;
      b.setAttribute("aria-label", `${names[i]}: take ${h - k}, leaving ${k}`);
      const m = legal.find((mv) => mv[0] === i && mv[1] === k);
      if (m) b.addEventListener("click", () => act(m));
      else b.setAttribute("aria-disabled", "true");
      stones.append(b);
    });
    row.append(stones);
    box.append(row);
  });
  view.board.append(box);
}
export const nimPairs = {
  id: "nim-pairs",
  name: "Nim · two equal heaps",
  source: "catalog/Nim/TwoEqualHeaps.toml",
  rules: "Take any number of stones from one heap; tap a stone to take it and every stone to its right. Whoever takes the last stone wins.",
  mount(view) {
    useStyles(import.meta.url, "boards.css");
    return duel(view, {
      id: "nim-pairs",
      sides: { 1: "Player 1", "-1": "Player 2" },
      start: () => nimStart(6, 6),
      turn: (s) => s.turn,
      moves: nimMoves,
      play: nimPlay,
      result: nimResult,
      bot: nimBot,
      label: ([i, left], s) => `${s.heaps[i] - left} from ${heapName(i)}`,
      swap: "Computer moves first",
      draw: (view, s, { legal, act }) => heapsView(view, s, legal, act, ["Heap A", "Heap B"]),
      hint(s, { over }) {
        const theory =
          "Mirror strategy (the Lean challenge): with equal heaps, copy every move on the other heap. The heaps stay equal after your turn, so you always have a reply and take the last stone.";
        if (over) return theory;
        if (s.heaps[0] === s.heaps[1])
          return `The heaps are equal, so the player to move loses against the mirror strategy. Make a small move and hope your opponent stops mirroring. ${theory}`;
        const [i, left] = nimBot(s);
        return `Take ${s.heaps[i] - left} from ${heapName(i)} to make the heaps equal. ${theory}`;
      },
    });
  },
};

/* ---------- Wythoff's game. ---------- */
const PHI = (1 + Math.sqrt(5)) / 2;
export const coldPairs = (count) => range(count).map((k) => [Math.floor(k * PHI), Math.floor(k * PHI * PHI)]);
export const isCold = (a, b) => {
  const [x, y] = a <= b ? [a, b] : [b, a];
  const k = y - x;
  return Math.floor(k * PHI) === x;
};
export const wyStart = (a = 1, b = 2) => ({ heaps: [a, b], turn: 1 });
// A move is [takeA, takeB]: from one heap, or the same amount from both.
export const wyMoves = (s) => {
  const [a, b] = s.heaps;
  return [
    ...range(a).map((k) => [k + 1, 0]),
    ...range(b).map((k) => [0, k + 1]),
    ...range(Math.min(a, b)).map((k) => [k + 1, k + 1]),
  ];
};
export const wyPlay = (s, [x, y]) => ({ heaps: [s.heaps[0] - x, s.heaps[1] - y], turn: -s.turn });
export const wyResult = (s) => (s.heaps[0] + s.heaps[1] ? null : { winner: -s.turn, text: "The last stone was taken." });
export const wyBot = (s) => {
  const ms = wyMoves(s);
  return ms.find((m) => isCold(...wyPlay(s, m).heaps)) || ms.find(([x, y]) => x + y === 1) || ms[0];
};
const wyLabel = ([x, y]) => (x && y ? `${x} from both heaps` : x ? `${x} from heap A` : `${y} from heap B`);
export const wythoff12 = {
  id: "wythoff-12",
  name: "Wythoff’s game · from (1, 2)",
  source: "catalog/Wythoff/Cold12.toml",
  rules:
    "Take any number of stones from one heap, or the same number from both heaps. Whoever takes the last stone wins. The challenge starts from heaps 1 and 2; you can also try a bigger start.",
  mount(view) {
    useStyles(import.meta.url, "boards.css");
    return duel(view, {
      id: "wythoff-12",
      sides: { 1: "Player 1", "-1": "Player 2" },
      start: () => wyStart(1, 2),
      turn: (s) => s.turn,
      moves: wyMoves,
      play: wyPlay,
      result: wyResult,
      bot: wyBot,
      label: wyLabel,
      swap: "Computer moves first",
      opening: (s) =>
        [
          [1, 2],
          [6, 10],
          [5, 9],
        ]
          .filter(([a, b]) => a !== s.heaps[0] || b !== s.heaps[1])
          .map(([a, b]) => [`Start from (${a}, ${b})`, wyStart(a, b)]),
      actionMoves: (s, legal) => legal.map((m) => [`Take ${wyLabel(m)}`, m]),
      draw: (view, s) => {
        const box = el("div", "bd-heaps");
        s.heaps.forEach((h, i) => {
          const row = el("div", "bd-heap");
          row.append(el("strong", "", `Heap ${"AB"[i]} · ${h}`));
          const stones = el("div", "bd-stones");
          range(h).forEach(() => stones.append(el("span", "bd-stone-dot")));
          row.append(stones);
          box.append(row);
        });
        view.board.append(box);
      },
      describe: (s) => `Heaps (${s.heaps[0]}, ${s.heaps[1]}).`,
      hint(s, { over }) {
        const cold = coldPairs(6)
          .map(([a, b]) => `(${a}, ${b})`)
          .join(", ");
        const theory = `Cold positions (the player to move loses) are (⌊kφ⌋, ⌊kφ²⌋) and their mirror images: ${cold}, … From (1, 2) every move leaves (0, 2), (1, 1), (1, 0) or (0, 1), and the next player takes everything at once: that is the Lean challenge.`;
        if (over) return theory;
        if (isCold(...s.heaps)) return `(${s.heaps.join(", ")}) is cold: every move loses against perfect play. ${theory}`;
        return `Take ${wyLabel(wyBot(s))} to reach a cold position. ${theory}`;
      },
    });
  },
};
