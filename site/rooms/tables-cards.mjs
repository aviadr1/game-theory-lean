// Three small original card/race games for commercial-game challenges:
//   blind-stacks · cooperative hidden-hand stacking (Hanabi/TwoPlayerOptimalScore)
//   word-race    · turn economy of "reveal up to k targets" (Codenames/CatchUp)
//   gem-race     · solitaire token-to-points engine race (Splendor/FifteenPointRace)
// Rules, bots and solvers are pure functions; mount() only wires them to the page.
import { el, range, rng, shuffle, useStyles } from "./kit.mjs";

const css = () => useStyles(import.meta.url, "tables-cards.css");
const pct = (p) => (p === 1 ? "100%" : p === 0 ? "0%" : (100 * p).toFixed(1) + "%");

// ===================================================================================
// blind-stacks
// ===================================================================================
export const COLOURS = ["red", "gold", "green", "blue", "violet"];
export const COPIES = [2, 2, 2, 1, 1]; // copies of values 1..5 in each colour (40 cards)
export const HAND = 4,
  MAX_CLUES = 6,
  MAX_MISTAKES = 3,
  FULL = 31; // bitmask of all five colours / values

export const fullDeck = (copies = COPIES) =>
  COLOURS.flatMap((_, c) => copies.flatMap((n, i) => range(n).map(() => ({ c, v: i + 1 }))));

const fresh = (card) => ({ ...card, cm: FULL, vm: FULL });

export function newStacks(random = Math.random, standard = false) {
  const deck = shuffle(fullDeck(standard ? [3, 2, 2, 2, 1] : COPIES), random);
  const handSize = standard ? 5 : HAND;
  const maxClues = standard ? 8 : MAX_CLUES;
  const hands = [[], []];
  for (let r = 0; r < handSize; r++) for (const p of [0, 1]) hands[p].push(fresh(deck.pop()));
  return { deck, hands, stacks: [0, 0, 0, 0, 0], clues: maxClues, maxClues, mistakes: 0, discards: [], turn: 0, finalTurns: null, over: false };
}

export const score = (s) => s.stacks.reduce((a, b) => a + b, 0);
// All (colour, value) pairs the holder still considers possible for a card.
export const possible = (card) =>
  COLOURS.flatMap((_, c) => range(5).filter((i) => card.cm & (1 << c) && card.vm & (1 << i)).map((i) => [c, i + 1]));
export const isPlayable = (card, stacks) => stacks[card.c] === card.v - 1;
export const knownPlayable = (card, stacks) => possible(card).every(([c, v]) => stacks[c] === v - 1);
export const knownUseless = (card, stacks) => possible(card).every(([c, v]) => v <= stacks[c]);
const touches = (card, a) => (a.kind === "colour" ? card.c === a.x : card.v === a.x);

export function legalActions(s) {
  if (s.over) return [];
  const me = s.hands[s.turn],
    partner = s.hands[1 - s.turn];
  const acts = me.map((_, slot) => ({ type: "play", slot }));
  if (s.clues < s.maxClues) acts.push(...me.map((_, slot) => ({ type: "discard", slot })));
  if (s.clues > 0)
    for (const kind of ["colour", "value"])
      for (const x of kind === "colour" ? range(5) : [1, 2, 3, 4, 5])
        if (partner.some((card) => touches(card, { kind, x }))) acts.push({ type: "clue", kind, x });
  return acts;
}

export const cardName = (card) => `${COLOURS[card.c]} ${card.v}`;

// Apply a legal action; returns { state, text } and never mutates the input.
export function apply(s0, a) {
  const s = structuredClone(s0);
  const me = s.hands[s.turn];
  let text;
  if (a.type === "clue") {
    s.clues--;
    for (const card of s.hands[1 - s.turn]) {
      const hit = touches(card, a);
      if (a.kind === "colour") card.cm = hit ? 1 << a.x : card.cm & ~(1 << a.x);
      else card.vm = hit ? 1 << (a.x - 1) : card.vm & ~(1 << (a.x - 1));
    }
    text = `clued ${a.kind === "colour" ? COLOURS[a.x] : "value " + a.x}`;
  } else {
    const [card] = me.splice(a.slot, 1);
    if (a.type === "discard") {
      s.clues++;
      s.discards.push(card);
      text = `discarded ${cardName(card)}`;
    } else if (isPlayable(card, s.stacks)) {
      s.stacks[card.c]++;
      if (card.v === 5 && s.clues < s.maxClues) s.clues++;
      text = `played ${cardName(card)} onto its stack`;
    } else {
      s.mistakes++;
      s.discards.push(card);
      text = `played ${cardName(card)}: a mistake`;
    }
    if (s.deck.length) me.push(fresh(s.deck.pop()));
  }
  if (s.finalTurns !== null) s.finalTurns--;
  else if (!s.deck.length) s.finalTurns = 2;
  if (s.mistakes >= MAX_MISTAKES || score(s) === 25 || s.finalTurns === 0) s.over = true;
  s.turn = 1 - s.turn;
  return { state: s, text };
}

// Masks the partner would hold after a clue (used by the bot to rate clues).
function afterClue(hand, a) {
  return hand.map((card) => {
    const hit = touches(card, a);
    return a.kind === "colour"
      ? { ...card, cm: hit ? 1 << a.x : card.cm & ~(1 << a.x) }
      : { ...card, vm: hit ? 1 << (a.x - 1) : card.vm & ~(1 << (a.x - 1)) };
  });
}

// The clue that makes the most partner cards known-playable (gain 0 if none does).
export function bestClue(s) {
  const partner = s.hands[1 - s.turn];
  let best = null,
    gain = 0;
  for (const a of legalActions(s).filter((x) => x.type === "clue")) {
    const after = afterClue(partner, a);
    const g = after.filter((c, i) => knownPlayable(c, s.stacks) && !knownPlayable(partner[i], s.stacks)).length;
    if (g > gain || (g === gain && g > 0 && a.kind === "value" && best.kind === "colour")) [best, gain] = [a, g];
  }
  return { clue: best, gain };
}

// A first clue on a playable partner card that is not yet pinned down: name the
// dimension (colour or value) the partner does not know yet; a second clue can finish it.
export function halfClue(s) {
  const card = s.hands[1 - s.turn].find((c) => isPlayable(c, s.stacks) && !knownPlayable(c, s.stacks));
  if (!card) return null;
  return card.vm === 1 << (card.v - 1) ? { type: "clue", kind: "colour", x: card.c } : { type: "clue", kind: "value", x: card.v };
}

// Heuristic partner: play a known-playable card; else clue a playable card so that it
// becomes known-playable, or give a first clue on a playable card; else discard (known useless first, then the oldest unclued card);
// else any clue. It never plays a card it does not know to be playable.
export function botAction(s) {
  const me = s.hands[s.turn];
  const play = me.findIndex((c) => knownPlayable(c, s.stacks));
  if (play >= 0) return { type: "play", slot: play };
  if (s.clues > 0) {
    const { clue, gain } = bestClue(s);
    if (gain > 0) return clue;
    const half = halfClue(s);
    if (half) return half;
  }
  if (s.clues < s.maxClues) {
    let slot = me.findIndex((c) => knownUseless(c, s.stacks));
    if (slot < 0) slot = me.findIndex((c) => c.cm === FULL && c.vm === FULL);
    if (slot < 0) slot = me.findIndex((c) => c.vm !== 1 << 4); // keep known fives
    return { type: "discard", slot: Math.max(0, slot) };
  }
  // All clue tokens left and nothing useful: clue something that touches a playable card,
  // else the first legal clue.
  const clues = legalActions(s).filter((a) => a.type === "clue");
  return clues.find((a) => s.hands[1 - s.turn].some((c) => touches(c, a) && isPlayable(c, s.stacks))) || clues[0];
}

const knowText = (card) => {
  const cs = COLOURS.filter((_, c) => card.cm & (1 << c));
  const vs = [1, 2, 3, 4, 5].filter((v) => card.vm & (1 << (v - 1)));
  const parts = [
    cs.length === 1 ? cs[0] : cs.length < 5 ? "not " + COLOURS.filter((_, c) => !(card.cm & (1 << c))).join("/") : "",
    vs.length === 1 ? String(vs[0]) : vs.length < 5 ? "not " + [1, 2, 3, 4, 5].filter((v) => !vs.includes(v)).join("/") : "",
  ];
  return parts.filter(Boolean).join(", ") || "no clues";
};

export const blindStacks = {
  id: "blind-stacks",
  name: "Blind stacks · cooperative hidden hands",
  source: "catalog/Hanabi/TwoPlayerOptimalScore.toml",
  rules:
    "Work together to build five colour stacks from 1 up to 5. You see your partner's cards but not your own: spend a clue token to point out all their cards of one colour or one value, play a card (a wrong card is a mistake; 3 mistakes end the game), or discard to regain a token. Once the deck is empty each player has one more turn; your score is the number of cards stacked.",
  mount(view) {
    css();
    let s = newStacks(view.setup ? rng(view.setup.seed) : Math.random, Boolean(view.setup?.standardDeck));
    let covered = view.friend; // friend mode: hide the board until the right player is ready
    const who = (p) => (view.friend ? `Player ${p + 1}` : p === 0 ? "You" : "Partner");
    function cardEl(card, show, label) {
      const box = el("div", "bs-card " + (show ? "bs-c" + card.c : "bs-back"));
      box.append(el("strong", "", show ? cardName(card) : "?"));
      if (label) box.append(el("small", "", label));
      return box;
    }
    function draw() {
      view.board.replaceChildren();
      view.clearActions();
      const info = el("p", "bs-info",
        `Score ${score(s)}/25 · clue tokens ${s.clues}/${s.maxClues} · mistakes ${s.mistakes}/${MAX_MISTAKES} · deck ${s.deck.length}` +
          (s.finalTurns !== null && !s.over ? ` · final turns left ${s.finalTurns}` : ""));
      const stacks = el("div", "bs-stacks");
      COLOURS.forEach((name, c) => {
        const st = el("div", "bs-stack bs-c" + c);
        st.append(el("strong", "", String(s.stacks[c])), el("small", "", name));
        stacks.append(st);
      });
      view.board.append(stacks, info);
      if (s.over) {
        view.status(`Game over · score ${score(s)}/25`);
        view.describe(s.mistakes >= MAX_MISTAKES ? "Three mistakes ended the game." : score(s) === 25 ? "Perfect: every stack is complete." : "The deck ran out.");
        s.hands.forEach((hand, p) => {
          const row = el("div", "bs-hand");
          hand.forEach((card) => row.append(cardEl(card, true, "")));
          view.board.append(el("h3", "bs-h", (view.friend ? who(p) : p === 0 ? "Your" : "Partner") + (view.friend ? "’s cards" : " cards")), row);
        });
        return;
      }
      const me = s.turn;
      if (covered) {
        view.status(`Pass the device to ${who(me)}`);
        const cover = el("div", "bs-cover");
        cover.append(el("p", "", `${who(me)}: make sure ${who(1 - me)} cannot see the screen, then continue.`));
        view.board.append(cover);
        view.button(`I am ${who(me)}: show my view`, () => {
          covered = false;
          draw();
        }, cover);
        return;
      }
      view.status(view.friend ? `${who(me)}’s turn` : "Your turn");
      view.describe(`Discards: ${s.discards.map(cardName).join(", ") || "none"}.`);
      view.board.append(el("h3", "bs-h", `${view.friend ? who(1 - me) + "’s" : "Partner’s"} hand (you can see it)`));
      const prow = el("div", "bs-hand");
      s.hands[1 - me].forEach((card) => prow.append(cardEl(card, true, "knows: " + knowText(card))));
      view.board.append(prow, el("h3", "bs-h", "Your hand (hidden from you)"));
      const mrow = el("div", "bs-hand");
      const legal = legalActions(s);
      s.hands[me].forEach((card, slot) => {
        const box = cardEl(card, false, knowText(card));
        const btns = el("div", "bs-btns");
        const pb = view.button("Play", () => act({ type: "play", slot }), btns);
        pb.setAttribute("aria-label", `Play card ${slot + 1} (${knowText(card)})`);
        const db = view.button("Discard", () => act({ type: "discard", slot }), btns);
        db.setAttribute("aria-label", `Discard card ${slot + 1} (${knowText(card)})`);
        db.disabled = !legal.some((a) => a.type === "discard");
        box.append(btns);
        mrow.append(box);
      });
      view.board.append(mrow);
      for (const a of legal.filter((x) => x.type === "clue"))
        view.button(`Clue ${a.kind === "colour" ? COLOURS[a.x] : "value " + a.x}`, () => act(a));
    }
    function act(a) {
      const said = [];
      const step = (x) => {
        const r = apply(s, x);
        said.push(`${who(s.turn)} ${r.text}.`);
        s = r.state;
      };
      step(a);
      if (!view.friend && !s.over) step(botAction(s));
      covered = view.friend;
      view.say(said.join(" "));
      draw();
    }
    draw();
    return {
      hint() {
        if (s.over) return `Final score ${score(s)}/25. The open challenge asks whether some legal two-player policy averages at least 24.8 in the full 50-card game.`;
        if (covered) return "Hand the device over first.";
        const me = s.hands[s.turn];
        const tail = " (The computer partner is a simple heuristic, not an optimal policy; whether any legal policy averages ≥ 24.8/25 in the full game is open.)";
        const k = me.findIndex((c) => knownPlayable(c, s.stacks));
        if (k >= 0) return `Your card ${k + 1} is certainly playable given the clues: play it.` + tail;
        const { clue, gain } = s.clues ? bestClue(s) : { gain: 0 };
        if (gain) return `Clue ${clue.kind === "colour" ? COLOURS[clue.x] : "value " + clue.x}: it makes ${gain} of your partner's cards certainly playable.` + tail;
        const playable = s.hands[1 - s.turn].filter((c) => isPlayable(c, s.stacks)).map(cardName);
        if (playable.length && s.clues) return `Your partner holds ${playable.join(", ")}, playable now, but no single clue pins it down; point at it with a colour or value clue.` + tail;
        return (s.clues < s.maxClues ? "Nothing is safe to play: discard your oldest card that has no clues (clued cards are usually worth keeping)." : "Clue tokens are full, so give a clue instead of discarding.") + tail;
      },
    };
  },
};

// ===================================================================================
// word-race
// ===================================================================================
// Model. Two teams race to reveal all of their own targets; the team to move has `a` left,
// the other `b`. A turn: choose clue strength c with 1 ≤ c ≤ min(k, a), then reveal targets
// one at a time, up to c. Safe rules: every guess hits. Risky rules: the first SAFE guesses
// of a turn always hit, each later guess has chance RISK of hitting an opponent's target
// instead (it counts for them and ends the turn). Revealing your last target wins at once;
// revealing the opponent's last target loses at once.
export const SAFE = 2,
  RISK = 1 / 4;

export function clueOutcomes(a, b, c, risky) {
  const out = [];
  let p = 1;
  const n = Math.min(c, a);
  for (let i = 1; i <= n; i++)
    if (risky && i > SAFE) {
      out.push({ p: p * RISK, a: a - (i - 1), b: b - 1, miss: true, hits: i - 1 });
      p *= 1 - RISK;
    }
  out.push({ p, a: a - n, b, miss: false, hits: n });
  return out;
}

// Exact win probability of the team to move under optimal play by both teams (each turn
// reduces a + b, so the recursion is finite). Returns { p, best } with the best strength.
const memo = new Map();
export function solveRace(a, b, k, risky) {
  const key = `${a},${b},${k},${risky}`;
  if (memo.has(key)) return memo.get(key);
  let best = { p: -1, best: 1 };
  for (let c = 1; c <= Math.min(k, a); c++) {
    const v = clueOutcomes(a, b, c, risky).reduce(
      (sum, o) => sum + o.p * (o.a === 0 ? 1 : o.b === 0 ? 0 : 1 - solveRace(o.b, o.a, k, risky).p), 0);
    if (v > best.p + 1e-12) best = { p: v, best: c };
  }
  memo.set(key, best);
  return best;
}

// Closed form for safe clues, checked against solveRace in the tests: the team to move
// wins iff it needs no more turns than the opponent, ceil(a/k) ≤ ceil(b/k).
export const safeWins = (a, b, k) => Math.ceil(a / k) <= Math.ceil(b / k);
export const TRAIL = 9,
  LEAD = 8,
  BOUNDS = [1, 2, 3, 4, 5, 6, 7, 8, 9];
export const thresholdTable = (risky) => BOUNDS.map((k) => ({ k, p: solveRace(TRAIL, LEAD, k, risky).p }));

export const wordRace = {
  id: "word-race",
  name: "Word race · 9 against 8 targets",
  source: "catalog/Codenames/CatchUp.toml",
  rules:
    "Two teams race to reveal all their own targets; the trailing team has 9 left, the leaders 8, and the trailing team moves first. Each turn pick a clue strength from 1 up to the bound k and reveal that many of your targets. With risky clues, each guess after the second has a 1-in-4 chance to reveal an opponent's target instead, which ends your turn.",
  mount(view) {
    css();
    let k = view.setup?.clueBound ?? null,
      risky = false,
      a = TRAIL,
      b = LEAD,
      turn = 0,
      winner = null;
    const team = (t) => (t === 0 ? (view.friend ? "Trailing team (Player 1)" : "You (trailing)") : view.friend ? "Leading team (Player 2)" : "Leader bot");
    const left = (t) => (t === 0 ? a : b);
    function table(parent) {
      const t = el("div", "wr-table");
      t.setAttribute("role", "list");
      for (const row of thresholdTable(risky)) {
        const cell = el("div", "wr-cell" + (row.p === 1 ? " wr-win" : row.p === 0 ? " wr-lose" : "") + (row.k === k ? " wr-now" : ""));
        cell.setAttribute("role", "listitem");
        cell.append(el("small", "", "k = " + row.k), el("strong", "", risky ? pct(row.p) : row.p === 1 ? "win" : "lose"));
        t.append(cell);
      }
      parent.append(el("p", "wr-cap", `Trailing team (9 left, moving first) against a perfect leader (8 left), for each clue bound k, ${risky ? "risky" : "safe"} clues. Exact, computed by minimax over this model:`), t);
    }
    function draw() {
      view.board.replaceChildren();
      view.clearActions();
      if (k === null) {
        view.status("Choose the clue bound k");
        view.board.append(el("p", "wr-cap", `Clue mode: ${risky ? "risky" : "safe"}.`));
        view.button(risky ? "Switch to safe clues" : "Switch to risky clues", () => {
          risky = !risky;
          draw();
        });
        table(view.board);
        for (const kk of BOUNDS)
          view.button(`Bound k = ${kk}`, () => {
            k = kk;
            view.say(`Bound k = ${k}, ${risky ? "risky" : "safe"} clues.`);
            draw();
          });
        return;
      }
      for (const t of [0, 1]) {
        const row = el("div", "wr-row");
        row.append(el("strong", "", `${team(t)}: ${left(t)} left`));
        const dots = el("div", "wr-dots");
        dots.setAttribute("aria-hidden", "true");
        range(t === 0 ? TRAIL : LEAD).forEach((i) => dots.append(el("span", "wr-dot wr-t" + t + (i < left(t) ? "" : " wr-done"))));
        row.append(dots);
        view.board.append(row);
      }
      table(view.board);
      if (winner !== null) {
        view.status(winner === 0 ? (view.friend ? "Trailing team wins!" : "You win!") : view.friend ? "Leading team wins!" : "The leader wins");
        return;
      }
      view.status(view.friend ? team(turn) + "’s turn" : "Your turn");
      for (let c = 1; c <= Math.min(k, left(turn)); c++) view.button(`Clue strength ${c}`, () => act(c));
    }
    function resolve(c) {
      const outs = clueOutcomes(left(turn), left(1 - turn), c, risky);
      let r = Math.random(),
        o = outs[outs.length - 1];
      for (const x of outs) if ((r -= x.p) < 0) { o = x; break; }
      if (turn === 0) [a, b] = [o.a, o.b];
      else [b, a] = [o.a, o.b];
      const text = `${team(turn)}: strength-${c} clue, ${o.hits} revealed` + (o.miss ? ", then hit an opponent's target." : ".");
      if (o.a === 0) winner = turn;
      else if (o.b === 0) winner = 1 - turn;
      turn = 1 - turn;
      return text;
    }
    function act(c) {
      const said = [resolve(c)];
      if (!view.friend && winner === null && turn === 1) said.push(resolve(solveRace(b, a, k, risky).best));
      view.say(said.join(" "));
      draw();
    }
    draw();
    return {
      hint() {
        const rule = "With safe clues the team to move wins exactly when ceil(a/k) ≤ ceil(b/k), where a and b are the targets left; from 9 against 8 the trailing team needs k = 3, 5, 6, 7 or k ≥ 9 (k = 4 and k = 8 lose). This threshold is derived for this abstract model, not proved for the published game.";
        if (k === null || winner !== null) return rule;
        const { p, best } = solveRace(left(turn), left(1 - turn), k, risky);
        return `Best play now: clue strength ${best}; the exact chance for the team to move against a perfect opponent is ${pct(p)}. ` + rule;
      },
    };
  },
};

// ===================================================================================
// gem-race
// ===================================================================================
export const GEMS = ["amber", "jade", "cobalt"];
export const CAP = 7,
  BANK = 4,
  GOAL = 15,
  MARKET = 12;
// [cost per gem, bonus gem, points]
export const POOL = [
  [[1, 1, 1], 0, 0], [[1, 1, 1], 1, 0], [[1, 1, 1], 2, 0],
  [[2, 1, 0], 2, 0], [[0, 2, 1], 0, 0], [[1, 0, 2], 1, 0],
  [[0, 0, 4], 0, 1], [[4, 0, 0], 1, 1], [[0, 4, 0], 2, 1],
  [[3, 2, 0], 0, 2], [[0, 3, 2], 1, 2], [[2, 0, 3], 2, 2],
  [[5, 0, 0], 2, 2], [[0, 5, 0], 0, 2], [[3, 3, 0], 1, 2],
  [[4, 4, 0], 2, 3], [[0, 4, 4], 0, 3], [[4, 0, 4], 1, 3],
  [[7, 0, 0], 1, 4], [[0, 7, 0], 2, 4], [[0, 0, 7], 0, 4],
].map(([cost, bonus, points], id) => ({ id, cost, bonus, points }));

export const newRace = (market) => ({ market, bought: [], tokens: [0, 0, 0], disc: [0, 0, 0], points: 0, turns: 0 });

const bank = (s, g) => BANK - s.tokens[g];
const total = (t) => t[0] + t[1] + t[2];
export const price = (s, id) => POOL[id].cost.map((n, g) => Math.max(0, n - s.disc[g]));
export const canBuy = (s, id) => !s.bought.includes(id) && price(s, id).every((n, g) => n <= s.tokens[g]);

export function raceMoves(s) {
  if (s.points >= GOAL) return [];
  const m = [];
  if (GEMS.every((_, g) => bank(s, g) > 0) && total(s.tokens) + 3 <= CAP) m.push({ type: "take3" });
  for (const g of range(3)) {
    if (bank(s, g) === BANK && total(s.tokens) + 2 <= CAP) m.push({ type: "take2", g });
    if (bank(s, g) > 0 && total(s.tokens) < CAP) m.push({ type: "take1", g });
  }
  for (const g of range(3)) for (const h of range(3)) if (g !== h && s.tokens[g] > 0 && bank(s, h) > 0) m.push({ type: "trade", g, h });
  for (const id of s.market) if (canBuy(s, id)) m.push({ type: "buy", id });
  return m;
}

export function racePlay(s, m) {
  const t = [...s.tokens];
  const n = { ...s, tokens: t, turns: s.turns + 1 };
  if (m.type === "take3") range(3).forEach((g) => t[g]++);
  else if (m.type === "take2") t[m.g] += 2;
  else if (m.type === "take1") t[m.g]++;
  else if (m.type === "trade") {
    t[m.g]--;
    t[m.h]++;
  } else {
    const card = POOL[m.id];
    price(s, m.id).forEach((p, g) => (t[g] -= p));
    n.disc = s.disc.map((d, g) => d + (g === card.bonus ? 1 : 0));
    n.points = s.points + card.points;
    n.bought = [...s.bought, m.id];
  }
  return n;
}

export const moveName = (m) =>
  m.type === "take3" ? "take one of each gem" : m.type === "take2" ? `take two ${GEMS[m.g]}` : m.type === "take1" ? `take one ${GEMS[m.g]}`
    : m.type === "trade" ? `trade one ${GEMS[m.g]} for one ${GEMS[m.h]}` : `buy card #${m.id + 1}`;

// Beam search over turns: a line it finds is a real upper bound, not a proof of optimality.
export function bestLine(s0, width = 250, maxTurns = 40) {
  let beam = [{ s: s0, line: [] }];
  const value = (s) => s.points * 8 + total(s.disc) * 5 + total(s.tokens) + Math.min(...s.disc);
  for (let d = 0; d <= maxTurns; d++) {
    const done = beam.find((x) => x.s.points >= GOAL);
    if (done) return { turns: done.line.length, line: done.line };
    const next = new Map();
    for (const { s, line } of beam)
      for (const m of raceMoves(s)) {
        const n = racePlay(s, m);
        const key = n.tokens.join() + "|" + [...n.bought].sort((x, y) => x - y).join();
        if (!next.has(key)) next.set(key, { s: n, line: [...line, m] });
      }
    beam = [...next.values()].sort((x, y) => value(y.s) - value(x.s)).slice(0, width);
    if (!beam.length) break;
  }
  return { turns: null, line: [] };
}

// Counting lower bound on further turns: enough purchases to cover the missing points with
// the best cards left, plus, before the first purchase, take turns (≤ 3 gems each) to afford it.
export function lowerBound(s) {
  const left = s.market.filter((id) => !s.bought.includes(id)).map((id) => POOL[id]);
  let need = GOAL - s.points,
    buys = 0;
  for (const p of left.map((c) => c.points).sort((x, y) => y - x)) {
    if (need <= 0) break;
    need -= p;
    buys++;
  }
  if (need > 0) return Infinity;
  if (!buys) return 0;
  const shortfall = Math.min(...left.map((c) => price(s, c.id).reduce((sum, p, g) => sum + Math.max(0, p - s.tokens[g]), 0)));
  return buys + Math.ceil(shortfall / 3);
}

export function deal(random = Math.random) {
  for (;;) {
    const market = shuffle(POOL, random).slice(0, MARKET).map((c) => c.id).sort((x, y) => x - y);
    const plan = bestLine(newRace(market));
    if (plan.turns !== null) return { market, plan };
  }
}

export const gemRace = {
  id: "gem-race",
  name: "Gem race · fifteen points, fewest turns",
  source: "catalog/Splendor/FifteenPointRace.toml",
  solo: true,
  rules:
    "Reach 15 points in as few turns as possible. Each turn take gems (one of each, two of a kind if the bank still has all 4 of that kind, or just one), trade one gem for another, or buy a card: each card you own is a permanent one-gem discount of its colour, and some give points. You can hold at most 7 gems.",
  mount(view) {
    css();
    const { market, plan } = deal();
    const bound0 = lowerBound(newRace(market));
    let s = newRace(market);
    function draw() {
      view.board.replaceChildren();
      view.clearActions();
      const head = el("div", "gr-head");
      head.append(el("strong", "", `Turn ${s.turns} · ${s.points}/${GOAL} points`));
      GEMS.forEach((name, g) => head.append(el("span", "gr-gem gr-g" + g, `${name}: ${s.tokens[g]} held, discount ${s.disc[g]}, bank ${bank(s, g)}`)));
      view.board.append(head);
      const grid = el("div", "gr-market");
      for (const id of market) {
        const card = POOL[id];
        const owned = s.bought.includes(id);
        const box = el("div", "gr-card gr-g" + card.bonus + (owned ? " gr-owned" : ""));
        box.append(el("strong", "", `#${id + 1} · ${card.points} pt${card.points === 1 ? "" : "s"}`),
          el("small", "", `discount: ${GEMS[card.bonus]}`),
          el("small", "", "cost " + card.cost.map((n, g) => (n ? `${n} ${GEMS[g]}` : "")).filter(Boolean).join(", ")));
        if (owned) box.append(el("small", "gr-tag", "owned"));
        else {
          const btn = view.button("Buy", () => act({ type: "buy", id }), box);
          btn.setAttribute("aria-label", `Buy card ${id + 1}`);
          btn.disabled = !canBuy(s, id) || s.points >= GOAL;
        }
        grid.append(box);
      }
      view.board.append(grid);
      view.describe(`Best line found for this deal: ${plan.turns} turns (beam search, an upper bound, not proved optimal). Counting lower bound: ${bound0} turns.`);
      if (s.points >= GOAL) {
        view.status(`15 points in ${s.turns} turns!`);
        return;
      }
      view.status(`Turn ${s.turns + 1}`);
      for (const m of raceMoves(s).filter((x) => x.type !== "buy")) {
        const name = moveName(m);
        view.button(name[0].toUpperCase() + name.slice(1), () => act(m));
      }
    }
    function act(m) {
      s = racePlay(s, m);
      view.say(`Turn ${s.turns}: ${moveName(m)}.`);
      draw();
    }
    draw();
    return {
      hint() {
        if (s.points >= GOAL) return `Done in ${s.turns} turns; the best line found for this deal takes ${plan.turns}.`;
        const from = bestLine(s);
        const lb = lowerBound(s);
        return (from.turns === null ? "The search found no finish from here. "
          : `Best line found from here: ${from.turns} more turns (total ${s.turns + from.turns}), starting: ${from.line.slice(0, 3).map(moveName).join("; ")}. `) +
          `Counting bound: at least ${lb} more turns. The search is a beam search, so its line is an upper bound only; the challenge asks for the exact minimum over all deals of the full game, matched by a counting lower bound.`;
      },
    };
  },
};

export const games = [blindStacks, wordRace, gemRace];
