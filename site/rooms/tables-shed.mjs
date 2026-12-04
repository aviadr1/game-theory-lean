// Shedding games: open-hand playouts (one player) and a two-player open-hand endgame
// with action cards. Original presentation; generic card names only.
import { el, range, shuffle, useStyles } from "./kit.mjs";

export const COLOURS = ["red", "gold", "teal", "violet"];
const cardName = (c) => `${COLOURS[c.c]} ${c.n}`;

// ---------- One-player playout: each card must match the previous in colour or number ----------
export const follows = (a, b) => a.c === b.c || a.n === b.n;

// Exact backtracking search with memo on (cards used, last card).
// Returns an order (indices into hand) playing out every unused card after hand[lastIdx], or null.
export function solvePlayout(hand, used = 0, last = null) {
  const full = (1 << hand.length) - 1,
    memo = new Map();
  function go(mask, lastIdx) {
    if (mask === full) return [];
    const key = mask * 64 + (lastIdx + 1);
    if (memo.has(key)) return memo.get(key);
    let out = null;
    for (let i = 0; i < hand.length && !out; i++) {
      if (mask & (1 << i)) continue;
      if (lastIdx >= 0 && !follows(hand[lastIdx], hand[i])) continue;
      const rest = go(mask | (1 << i), i);
      if (rest) out = [i, ...rest];
    }
    memo.set(key, out);
    return out;
  }
  return go(used, last ? hand.indexOf(last) : -1);
}

// Number of complete playouts (Hamiltonian paths of the matching graph), by subset DP.
export function countPlayouts(hand) {
  const n = hand.length,
    dp = Array.from({ length: 1 << n }, () => new Float64Array(n));
  for (let i = 0; i < n; i++) dp[1 << i][i] = 1;
  for (let m = 1; m < 1 << n; m++)
    for (let e = 0; e < n; e++) {
      const v = dp[m][e];
      if (!v) continue;
      for (let j = 0; j < n; j++) if (!(m & (1 << j)) && follows(hand[e], hand[j])) dp[m | (1 << j)][j] += v;
    }
  return dp[(1 << n) - 1].reduce((a, b) => a + b, 0);
}

export function connected(hand) {
  const seen = new Set([0]),
    stack = [0];
  while (stack.length) {
    const i = stack.pop();
    hand.forEach((c, j) => {
      if (!seen.has(j) && follows(hand[i], c)) seen.add(j), stack.push(j);
    });
  }
  return seen.size === hand.length;
}

const allCards = (colours, top = 9) => colours.flatMap((c) => range(top).map((k) => ({ c, n: k + 1 })));
const sortHand = (h) => h.sort((a, b) => a.c - b.c || a.n - b.n);

// A "hard" hand: among random connected hands, the one with the fewest playouts
// With wantSolvable, the fewest positive count; otherwise zero is allowed (connected, yet impossible).
export function hardHand(random = Math.random, size = 10, tries = 40, wantSolvable = random() < 0.6) {
  let best = null,
    bestCount = Infinity;
  for (let t = 0; t < tries; t++) {
    const h = sortHand(shuffle(allCards([0, 1, 2, 3]), random).slice(0, size));
    if (!connected(h)) continue;
    const k = countPlayouts(h);
    if (wantSolvable && !k) continue;
    if (k < bestCount) (best = h), (bestCount = k);
  }
  return best || sortHand(shuffle(allCards([0, 1, 2, 3]), random).slice(0, size));
}

// At most two colours. Characterisation (exact; tested against brute force):
// the hand plays out iff it has one colour, or some number appears in both colours.
// Why: each colour is a clique; the only links between colours join equal numbers, so with no
// shared number the matching graph is disconnected; with a shared number n, play the first
// colour ending on its n, cross to the other colour's n, then play the rest of that colour.
export function twoColourVerdict(hand) {
  const cols = [...new Set(hand.map((c) => c.c))].sort((a, b) => a - b);
  if (cols.length <= 1) return { ok: true, shared: [], cols };
  if (cols.length > 2) throw new Error("more than two colours");
  const nums = (col) => new Set(hand.filter((c) => c.c === col).map((c) => c.n));
  const a = nums(cols[0]),
    b = nums(cols[1]);
  const shared = [...a].filter((n) => b.has(n)).sort((x, y) => x - y);
  return { ok: shared.length > 0, shared, cols };
}
// The constructive playout from the argument above.
export function twoColourPlayout(hand) {
  const v = twoColourVerdict(hand);
  if (!v.ok) return null;
  const idx = hand.map((_, i) => i);
  if (v.cols.length === 1) return idx;
  const n = v.shared[0];
  const A = idx.filter((i) => hand[i].c === v.cols[0]),
    B = idx.filter((i) => hand[i].c === v.cols[1]);
  const a = A.find((i) => hand[i].n === n),
    b = B.find((i) => hand[i].n === n);
  return [...A.filter((i) => i !== a), a, b, ...B.filter((i) => i !== b)];
}
export function twoColourHand(random = Math.random) {
  const cols = shuffle([0, 1, 2, 3], random).slice(0, random() < 0.15 ? 1 : 2);
  const size = 6 + Math.floor(random() * 4);
  // About half the two-colour hands split the numbers between the colours (impossible).
  if (cols.length === 2 && random() < 0.5) {
    const nums = shuffle(range(9).map((k) => k + 1), random);
    const cut = 3 + Math.floor(random() * 3);
    const pool = [...nums.slice(0, cut).map((n) => ({ c: cols[0], n })), ...nums.slice(cut).map((n) => ({ c: cols[1], n }))];
    return sortHand(shuffle(pool, random).slice(0, size));
  }
  return sortHand(shuffle(allCards(cols), random).slice(0, size));
}

function cardEl(c, tag = "span") {
  const node = el(tag, `shed-card shed-c${c.c}`, c.label || String(c.n));
  node.append(el("small", "", c.c === "w" ? "any" : COLOURS[c.c]));
  node.setAttribute("aria-label", c.label ? c.long || c.label : cardName(c));
  return node;
}
function cardButton(c, onClick) {
  const b = cardEl(c, "button");
  b.type = "button";
  b.addEventListener("click", onClick);
  return b;
}

function playoutGame({ id, name, source, rules, deal, finish, hintFor }) {
  return {
    id,
    name,
    source,
    rules,
    solo: true,
    mount(view) {
      useStyles(import.meta.url, "tables-shed.css");
      const hand = view.setup?.hand ?? deal();
      let order = [],
        over = false;
      const truth = solvePlayout(hand);
      const used = () => order.reduce((m, i) => m | (1 << i), 0);
      const last = () => (order.length ? hand[order[order.length - 1]] : null);
      function end(text, note) {
        over = true;
        view.status(text);
        view.say(note);
        draw();
      }
      function draw() {
        view.board.replaceChildren();
        view.clearActions();
        const played = el("div", "shed-row shed-played");
        played.append(el("strong", "shed-label", "Played"));
        if (!order.length) played.append(el("span", "shed-empty", "nothing yet: any card can start"));
        order.forEach((i) => played.append(cardEl(hand[i])));
        const left = el("div", "shed-row");
        left.append(el("strong", "shed-label", "Your hand"));
        hand.forEach((c, i) => {
          if (order.includes(i)) return;
          const b = cardButton(c, () => {
            order.push(i);
            if (order.length === hand.length) end("Played out!", finish(hand, "You played every card."));
            else draw();
          });
          b.disabled = over || Boolean(last() && !follows(last(), c));
          left.append(b);
        });
        view.board.append(played, left);
        const remaining = hand.length - order.length;
        view.describe(
          `${remaining} card${remaining === 1 ? "" : "s"} left. ` +
            (last() ? `The next card must be ${COLOURS[last().c]} or a ${last().n}.` : "Any card can start."),
        );
        if (over) return;
        const stuck = !hand.some((c, i) => !order.includes(i) && (!last() || follows(last(), c)));
        view.status(stuck ? "Stuck: undo or start over" : "Play a card");
        if (order.length) view.button("Undo", () => (order.pop(), draw()));
        if (order.length) view.button("Start over", () => ((order = []), draw()));
        view.button("Declare: no playout exists", () => {
          if (!truth) end("Correct: impossible", finish(hand, "The exact search confirms that no order plays every card."));
          else end("Wrong: a playout exists", finish(hand, "The exact search found " + truth.map((i) => cardName(hand[i])).join(" → ") + "."));
        });
        view.button("Give up: show the answer", () =>
          truth
            ? end("Solution shown", finish(hand, "One playout: " + truth.map((i) => cardName(hand[i])).join(" → ") + "."))
            : end("No playout exists", finish(hand, "The exact search proves that no order works.")),
        );
      }
      draw();
      return { hint: () => hintFor(hand, order, used(), last()) };
    },
  };
}

const shedSolo = playoutGame({
  id: "shed-solo",
  name: "Solo shedding · play out the open hand",
  source: "catalog/Uno/SinglePlayerNPComplete.toml",
  rules:
    "Play all your cards in one row. Each card must share a colour or a number with the card before it; the first card is free. If you think no order works, declare it.",
  deal: () => hardHand(),
  finish: (hand, note) => note,
  hintFor(hand, order, used, last) {
    const path = solvePlayout(hand, used, last);
    const head =
      "Deciding whether an open hand can be played out is NP-complete (Demaine et al., FUN 2010), so no fast general rule is known; this hint runs an exact backtracking search. ";
    if (!order.length && !path) return head + "It proves that no order plays every card: declare it.";
    if (!path) return head + "No completion exists from the cards you have played. Undo, or start over (a full playout may still exist).";
    return head + `A playout still exists from here. Next, try ${cardName(hand[path[0]])}.`;
  },
});

export function twoColourNote(hand) {
  const v = twoColourVerdict(hand);
  if (v.cols.length === 1) return "One colour: every order works, because all cards match by colour.";
  const [x, y] = v.cols.map((c) => COLOURS[c]);
  if (!v.ok) return `No number appears in both ${x} and ${y}, so no card can ever cross between the colours: impossible.`;
  return `The number ${v.shared[0]} appears in both colours: play every ${x} card ending on ${x} ${v.shared[0]}, cross to ${y} ${v.shared[0]}, then play the remaining ${y} cards.`;
}

const shedTwoColour = playoutGame({
  id: "shed-two-colour",
  name: "Two-colour shedding · when does a hand play out?",
  source: "catalog/Uno/OpenHandPlayout.toml",
  rules:
    "The hand has at most two colours. Play all cards in one row, each sharing a colour or a number with the card before it, or declare that no order works.",
  deal: () => twoColourHand(),
  finish: (hand, note) => note + " Why: " + twoColourNote(hand),
  hintFor(hand) {
    return (
      "A hand of at most two colours plays out exactly when it has one colour or some number appears in both colours: each colour matches itself completely, and only equal numbers link the two. " +
      "The site's tests check this against brute force; a Lean proof is what the challenge asks for. Here: " +
      twoColourNote(hand)
    );
  },
});

// ---------- Two-player open-hand endgame with action cards ----------
// Kinds: num (1–4), stop, plus2, reverse, wild (change colour), run.
export const RUN_COLOURS = 3;
const KIND_LABEL = { stop: "stop", plus2: "+2", reverse: "reverse", wild: "change colour", run: "run" };
export function runDeck() {
  const deck = [];
  for (let c = 0; c < RUN_COLOURS; c++) {
    for (let n = 1; n <= 4; n++) deck.push({ c, k: "num", n });
    for (const k of ["stop", "plus2", "reverse", "run"]) deck.push({ c, k });
  }
  deck.push({ c: -1, k: "wild" }, { c: -1, k: "wild" });
  return deck.map((card, id) => ({ ...card, id }));
}
export const symbol = (x) => (x.k === "num" ? "n" + x.n : x.k);
export const runCardName = (x) => (x.k === "wild" ? "change colour" : `${COLOURS[x.c]} ${x.k === "num" ? x.n : KIND_LABEL[x.k]}`);

export const handIds = (mask) => {
  const out = [];
  for (let i = 0; mask >> i; i++) if (mask & (1 << i)) out.push(i);
  return out;
};

// A deal: cards, and a state with hands as bit masks of card ids, a face-up stock, the top card.
export function runDeal(random = Math.random, size = 5, stockSize = 5) {
  const cards = runDeck();
  const order = shuffle(cards.map((c) => c.id), random);
  const top = order.splice(
    order.findIndex((id) => cards[id].k === "num"),
    1,
  )[0];
  return runPosition(cards, top, [order.slice(0, size), order.slice(size, 2 * size)], order.slice(2 * size, 2 * size + stockSize));
}

export function runPosition(cards, top, hands, stock) {
  const state = {
    hands: hands.map(ids => ids.reduce((mask, id) => mask | (1 << id), 0)),
    stock,
    drawn: 0,
    top,
    colour: cards[top].c,
    turn: 0,
    run: -1,
    passes: 0,
    winner: null,
  };
  return { cards, state };
}

export function runMoves(cards, s) {
  if (s.winner !== null) return [];
  const mine = handIds(s.hands[s.turn]);
  const out = [];
  if (s.run >= 0) {
    for (const id of mine) if (cards[id].c === s.run) out.push({ t: "play", id });
    out.push({ t: "close" });
    return out;
  }
  const top = cards[s.top];
  for (const id of mine) {
    const x = cards[id];
    if (x.k === "wild") for (let c = 0; c < RUN_COLOURS; c++) out.push({ t: "play", id, colour: c });
    else if (x.c === s.colour || symbol(x) === symbol(top)) out.push({ t: "play", id });
  }
  if (!out.length) out.push(s.drawn < s.stock.length ? { t: "draw" } : { t: "pass" });
  return out;
}

function drawCards(s, p, k) {
  const hands = [...s.hands];
  let drawn = s.drawn;
  for (let i = 0; i < k && drawn < s.stock.length; i++) hands[p] |= 1 << s.stock[drawn++];
  return { hands, drawn };
}
// The effect of ending a turn on card x (a single play, or the last card of a closed run).
function effect(s, x) {
  const p = s.turn;
  if (x.k === "stop") return { ...s, turn: p };
  if (x.k === "plus2") return { ...s, ...drawCards(s, 1 - p, 2), turn: p };
  return { ...s, turn: 1 - p };
}

export function runPlay(cards, s, m) {
  const p = s.turn;
  if (m.t === "pass") {
    const next = { ...s, passes: s.passes + 1, turn: 1 - p };
    if (next.passes >= 2) {
      const a = handIds(s.hands[0]).length,
        b = handIds(s.hands[1]).length;
      next.winner = a < b ? 0 : b < a ? 1 : -1;
    }
    return next;
  }
  if (m.t === "draw") return { ...s, ...drawCards(s, p, 1), turn: 1 - p, passes: 0 };
  if (m.t === "close") return effect({ ...s, run: -1, passes: 0 }, cards[s.top]);
  const x = cards[m.id];
  const hands = [...s.hands];
  hands[p] &= ~(1 << m.id);
  const next = { ...s, hands, top: m.id, colour: x.k === "wild" ? m.colour : x.c, passes: 0 };
  if (!hands[p]) return { ...next, winner: p };
  if (s.run >= 0 || x.k === "run") return { ...next, run: x.c };
  return effect(next, x);
}

// Exact minimax with memo. Value for player 0: +1 win, 0 draw, −1 loss.
export function runSolver(cards) {
  const memo = new Map();
  function value(s) {
    if (s.winner !== null) return s.winner === -1 ? 0 : s.winner === 0 ? 1 : -1;
    const key = `${s.hands[0]},${s.hands[1]},${s.drawn},${s.top},${s.colour},${s.turn},${s.run},${s.passes}`;
    if (memo.has(key)) return memo.get(key);
    const goal = s.turn === 0 ? 1 : -1;
    let best = -2 * goal;
    for (const m of runMoves(cards, s)) {
      const v = value(runPlay(cards, s, m));
      if (v * goal > best * goal) best = v;
      if (best === goal) break;
    }
    memo.set(key, best);
    return best;
  }
  function bestMove(s) {
    const goal = s.turn === 0 ? 1 : -1;
    let move = null,
      bv = -2 * goal;
    for (const m of runMoves(cards, s)) {
      const v = value(runPlay(cards, s, m));
      if (v * goal > bv * goal) (bv = v), (move = m);
    }
    return { move, value: bv };
  }
  return { value, bestMove, memo };
}

export function describeMove(cards, m) {
  if (m.t === "draw") return "drew a card";
  if (m.t === "pass") return "passed";
  if (m.t === "close") return "ended the run";
  const x = cards[m.id];
  return "played " + runCardName(x) + (x.k === "wild" ? ` and chose ${COLOURS[m.colour]}` : "");
}
const imperative = (text) => text.replace(/^played/, "play").replace(/^drew/, "draw").replace(/^ended/, "end").replace(/^passed/, "pass").replace(/chose/, "choose");
function runLabel(x) {
  const short = x.k === "num" ? String(x.n) : x.k === "wild" ? "✱ colour" : KIND_LABEL[x.k];
  return { c: x.c < 0 ? "w" : x.c, label: short, long: runCardName(x) };
}

const shedRuns = {
  id: "shed-runs",
  name: "Open-hand shedding duel · stops, +2s and runs",
  source: "catalog/Taki/OpenHandSolver.toml",
  rules:
    "All cards are face up. Play a card matching the top card's colour or symbol (change colour goes on anything). Stop and +2 give you another turn (+2 also makes your opponent draw two), reverse just passes the turn, and a run card lets you keep playing cards of its colour until you end the run. If you cannot play, draw; the first to empty their hand wins.",
  mount(view) {
    useStyles(import.meta.url, "tables-shed.css");
    const position = view.setup?.endgame;
    const { cards, state } = position ? runPosition(runDeck(), position.top, position.hands, position.stock) : runDeal();
    let s = state,
      pickWild = null;
    const solver = runSolver(cards);
    const seat = (p) => (view.friend ? `Player ${p + 1}` : p === 0 ? "You" : "Computer");
    const human = (p) => view.friend || p === 0;
    function apply(m) {
      const line = `${seat(s.turn)} ${describeMove(cards, m)}.`;
      s = runPlay(cards, s, m);
      return line;
    }
    function act(m) {
      pickWild = null;
      const said = [apply(m)];
      while (s.winner === null && !human(s.turn)) said.push(apply(solver.bestMove(s).move));
      view.say(said.join(" "));
      draw();
    }
    function draw() {
      view.board.replaceChildren();
      view.clearActions();
      const legal = runMoves(cards, s);
      const table = el("div", "shed-row");
      table.append(el("strong", "shed-label", "Top card"), cardEl(runLabel(cards[s.top])));
      table.append(el("span", "shed-note", `colour to match: ${COLOURS[s.colour]}` + (s.run >= 0 && s.winner === null ? ` · ${COLOURS[s.run]} run open` : "")));
      const stock = el("div", "shed-row");
      stock.append(el("strong", "shed-label", "Draw pile (face up, next first)"));
      const left = s.stock.slice(s.drawn);
      if (!left.length) stock.append(el("span", "shed-empty", "empty"));
      left.forEach((id) => stock.append(cardEl(runLabel(cards[id]))));
      const rows = [1, 0].map((p) => {
        const row = el("div", "shed-row" + (s.turn === p && s.winner === null ? " shed-active" : ""));
        row.append(el("strong", "shed-label", `${seat(p)} · ${handIds(s.hands[p]).length} card(s)`));
        for (const id of handIds(s.hands[p])) {
          const card = runLabel(cards[id]);
          const ms = legal.filter((m) => m.id === id);
          if (s.winner === null && s.turn === p && human(p)) {
            const b = cardButton(card, () => {
              if (cards[id].k === "wild") (pickWild = id), draw();
              else act(ms[0]);
            });
            b.disabled = !ms.length;
            row.append(b);
          } else row.append(cardEl(card));
        }
        return row;
      });
      view.board.append(rows[0], table, rows[1], stock);
      view.describe(`${seat(0)}: ${handIds(s.hands[0]).length} cards, ${seat(1)}: ${handIds(s.hands[1]).length} cards, ${left.length} in the draw pile.`);
      if (s.winner !== null) {
        view.status(s.winner === -1 ? "Draw" : seat(s.winner) + (seat(s.winner) === "You" ? " win!" : " wins!"));
        return;
      }
      view.status(seat(s.turn) === "You" ? "Your turn" : seat(s.turn) + "’s turn");
      if (pickWild !== null) for (const m of legal.filter((m) => m.id === pickWild)) view.button(`Choose ${COLOURS[m.colour]}`, () => act(m));
      for (const m of legal.filter((m) => m.t !== "play"))
        view.button(m.t === "draw" ? "Draw a card" : m.t === "pass" ? "Pass (pile empty)" : "End the run", () => act(m));
    }
    draw();
    return {
      hint() {
        if (s.winner !== null) return "The game is over. Start a new match for a fresh deal.";
        const { move, value } = solver.bestMove(s);
        const me = s.turn === 0 ? value : -value;
        const verdict = me > 0 ? "the player to move can force a win" : me === 0 ? "best play leads to a draw" : "the opponent can force a win";
        return (
          `Exact minimax over this open deal says ${verdict}. A best move: ${imperative(describeMove(cards, move))}. ` +
          (view.friend ? "" : "The computer plays this same exact search, so it never misses a forced win. ") +
          "Stops, +2s and runs chain several cards into one turn: count whether you can empty your hand before your opponent moves again."
        );
      },
    };
  },
};

export const games = [shedSolo, shedTwoColour, shedRuns];
