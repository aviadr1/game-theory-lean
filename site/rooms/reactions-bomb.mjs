// A deck with one bomb: draw-only odds, and when to spend a skip card.
import { el, range } from "./kit.mjs";
import { btn, card, pct, stats, stepper, won } from "./reactions-ui.mjs";

// ---------- draw only ----------
// With the bomb equally likely in each of n positions and players drawing alternately,
// the first player draws positions 1, 3, 5, …: ⌈n/2⌉ of the n.
export const firstPlayerBombOdds = (n) => Math.ceil(n / 2) / n;
// Where the bomb is (0-based) decides everything: the first player draws it iff it is even.
export const firstDrawsBomb = (bombAt) => bombAt % 2 === 0;
export function simulateDraws(n, rounds, random = Math.random) {
  let hits = 0;
  for (let i = 0; i < rounds; i++) if (firstDrawsBomb(Math.floor(random() * n))) hits++;
  return hits;
}

// ---------- with skips ----------
// k cards left (one is the bomb, equally likely anywhere), the mover holds s skips and the
// other player t. Returns the mover's chance of winning with best play on both sides, and
// the chances after drawing and after skipping.
const memo = new Map();
export function skipValue(k, s, t) {
  const key = k + "," + s + "," + t;
  if (memo.has(key)) return memo.get(key);
  const draw = k <= 1 ? 0 : ((k - 1) / k) * (1 - skipValue(k - 1, t, s).value);
  const skip = s > 0 ? 1 - skipValue(k, t, s - 1).value : null;
  const out = { value: skip === null ? draw : Math.max(draw, skip), draw, skip };
  memo.set(key, out);
  return out;
}
// The DP policy: skip only when it is strictly better than drawing.
export const bestAction = (k, s, t) => {
  const v = skipValue(k, s, t);
  return v.skip !== null && v.skip > v.draw + 1e-12 ? "skip" : "draw";
};

function deckView(parent, n, drawn, bombAt, reveal) {
  const row = el("div", "rx-deck");
  row.setAttribute("aria-label", `${n - drawn} cards left`);
  range(n).forEach((i) => {
    if (i < drawn) card(row, i === bombAt ? "Bomb" : "Safe", "rx-mini " + (i === bombAt ? "rx-bomb" : "rx-safe"));
    else if (reveal && i === bombAt) card(row, "Bomb", "rx-mini rx-bomb rx-dim");
    else card(row, "", "rx-mini rx-down");
  });
  parent.append(row);
}

export const bombDraw = {
  id: "bomb-draw",
  name: "Bomb deck · draw only",
  source: "catalog/ExplodingKittens/DrawOnlyOdds.toml",
  rules:
    "A shuffled deck of n cards hides one bomb. Two players take turns drawing one card; whoever draws the bomb loses the round. The first seat alternates each round.",
  mount(view) {
    const names = view.friend ? ["Player 1", "Player 2"] : ["You", "Computer"];
    let n = view.setup?.deckSize ?? 6,
      deal = null, // { bombAt, drawn, first }
      rounds = 0,
      firstHits = 0,
      sims = 0,
      simHits = 0,
      wins = [0, 0];
    const mover = () => (deal.first + deal.drawn) % 2;
    function newDeal() {
      deal = { bombAt: Math.floor(Math.random() * n), drawn: 0, first: rounds % 2 };
      view.say(`${names[deal.first]} ${names[deal.first] === "You" ? "draw" : "draws"} first.`);
      bots();
    }
    function drawOne() {
      const who = mover();
      const boom = deal.drawn === deal.bombAt;
      deal.drawn++;
      if (boom) {
        rounds++;
        if (who === deal.first) firstHits++;
        wins[1 - who]++;
        deal.over = who;
      }
      return `${names[who]} ${names[who] === "You" ? "draw" : "draws"} ${boom ? "the bomb!" : "a safe card."}`;
    }
    function bots(prefix = "") {
      let said = prefix;
      while (!view.friend && deal && deal.over === undefined && mover() === 1) said += " " + drawOne();
      if (said.trim()) view.say(said.trim());
      draw();
    }
    function draw() {
      view.board.replaceChildren();
      view.clearActions();
      const table = el("div", "rx-table");
      const setup = el("div", "rx-row");
      stepper(setup, "Cards in the deck (n)", n, 2, 12, (v) => {
        if (v !== n) { n = v; rounds = firstHits = sims = simHits = 0; deal = null; wins = [0, 0]; }
        draw();
      });
      table.append(setup);
      if (deal) deckView(table, n, deal.drawn, deal.bombAt, deal.over !== undefined);
      const exact = firstPlayerBombOdds(n);
      stats(table, [
        ["Exact: first player draws the bomb", `⌈${n}/2⌉/${n} = ${pct(exact)}`],
        ["Played rounds: first player drew it", rounds ? `${firstHits}/${rounds} = ${pct(firstHits / rounds)}` : "—"],
        ["Simulated rounds", sims ? `${simHits}/${sims} = ${pct(simHits / sims)}` : "—"],
        ["Rounds won", `${names[0]} ${wins[0]} · ${names[1]} ${wins[1]}`],
      ]);
      btn(table, "Simulate 1000 rounds", () => {
        simHits += simulateDraws(n, 1000);
        sims += 1000;
        draw();
      });
      view.board.append(table);
      if (!deal || deal.over !== undefined) {
        view.status(deal ? won(names[1 - deal.over]) : "Shuffle to start");
        view.button(deal ? "Next round" : "Shuffle and deal", newDeal);
        return;
      }
      view.status(names[mover()] === "You" ? "Your draw" : `${names[mover()]} to draw`);
      view.describe(`${n - deal.drawn} cards left, so the next card is the bomb with chance 1/${n - deal.drawn}.`);
      view.button("Draw a card", () => bots(drawOne()));
    }
    view.say("");
    if (view.setup?.deckSize) newDeal();
    else draw();
    return {
      hint() {
        return (
          `Nothing you do changes the odds: the shuffle fixes the bomb's position, uniform over the ${n} cards, and the first player draws positions 1, 3, 5, …, which is ⌈n/2⌉ = ${Math.ceil(n / 2)} of them. ` +
          `So the first player draws it with probability ${Math.ceil(n / 2)}/${n} (exactly 1/2 for even n, slightly more for odd n). ` +
          "This is elementary probability; writing it as a Lean proof is this open challenge, which needs chance nodes in the framework."
        );
      },
    };
  },
};

const poss = (name) => (name === "You" ? "Your" : name + "’s");

export const bombSkip = {
  id: "bomb-skip",
  name: "Bomb deck · with skip cards",
  source: "catalog/ExplodingKittens/SkipTiming.toml",
  rules:
    "A shuffled deck hides one bomb. On your turn either draw a card (the bomb loses) or spend a skip card to end your turn without drawing. Skip counts are public.",
  mount(view) {
    const names = view.friend ? ["Player 1", "Player 2"] : ["You", "Computer"];
    let n = view.setup?.deckSize ?? 6,
      skips = [...(view.setup?.skips ?? [1, 1])],
      firstSeat = 0,
      g = null, // { bombAt, drawn, turn, skips:[..], over }
      score = [0, 0];
    const left = () => n - g.drawn;
    function begin() {
      g = { bombAt: Math.floor(Math.random() * n), drawn: 0, turn: firstSeat, skips: [...skips], over: null };
      view.say(`${names[firstSeat]} ${names[firstSeat] === "You" ? "move" : "moves"} first.`);
      bots();
    }
    function act(m) {
      const p = g.turn,
        you = names[p] === "You";
      if (m === "skip") {
        g.skips[p]--;
        g.turn = 1 - p;
        return `${names[p]} ${you ? "skip" : "skips"}.`;
      }
      const boom = g.drawn === g.bombAt;
      g.drawn++;
      if (boom) {
        g.over = 1 - p;
        score[1 - p]++;
      } else g.turn = 1 - p;
      return `${names[p]} ${you ? "draw" : "draws"} ${boom ? "the bomb!" : "a safe card."}`;
    }
    function bots(prefix = "") {
      let said = prefix;
      while (!view.friend && g && g.over === null && g.turn === 1)
        said += " " + act(bestAction(left(), g.skips[1], g.skips[0]));
      if (said.trim()) view.say(said.trim());
      draw();
    }
    function table3(parent, mySkips, theirSkips) {
      // The DP for the mover at every deck size, with the current skip counts.
      const t = el("table", "rx-dp");
      t.append(el("caption", "", `DP for the player to move with ${mySkips} skip${mySkips === 1 ? "" : "s"} against ${theirSkips}`));
      const head = el("tr");
      for (const h of ["Cards left", "Win if draw", "Win if skip", "Best"]) head.append(el("th", "", h));
      t.append(head);
      for (let k = 1; k <= n; k++) {
        const v = skipValue(k, mySkips, theirSkips);
        const tr = el("tr", g && g.over === null && k === left() ? "rx-now" : "");
        for (const c of [String(k), pct(v.draw), v.skip === null ? "—" : pct(v.skip), v.skip !== null && Math.abs(v.skip - v.draw) < 1e-12 ? "either" : bestAction(k, mySkips, theirSkips)]) tr.append(el("td", "", c));
        t.append(tr);
      }
      parent.append(t);
    }
    function draw() {
      view.board.replaceChildren();
      view.clearActions();
      const table = el("div", "rx-table");
      if (!g || g.over !== null) {
        const setup = el("div", "rx-setup");
        stepper(setup, "Cards in the deck", n, 2, 10, (v) => { n = v; draw(); });
        stepper(setup, `${poss(names[0])} skips`, skips[0], 0, 3, (v) => { skips = [v, skips[1]]; draw(); });
        stepper(setup, `${poss(names[1])} skips`, skips[1], 0, 3, (v) => { skips = [skips[0], v]; draw(); });
        const t = btn(setup, `${names[firstSeat]} ${names[firstSeat] === "You" ? "go" : "goes"} first`, () => { firstSeat = 1 - firstSeat; draw(); }, "rx-toggle");
        t.setAttribute("aria-label", `Switch who goes first: now ${names[firstSeat]}`);
        table.append(setup);
      }
      if (g) {
        deckView(table, n, g.drawn, g.bombAt, g.over !== null);
        stats(table, [
          [`${poss(names[0])} skips`, String(g.skips[0])],
          [`${poss(names[1])} skips`, String(g.skips[1])],
          ["Matches", `${names[0]} ${score[0]} · ${names[1]} ${score[1]}`],
        ]);
      }
      const p = g && g.over === null ? g.turn : firstSeat;
      const mySkips = g && g.over === null ? g.skips[p] : skips[p];
      const theirSkips = g && g.over === null ? g.skips[1 - p] : skips[1 - p];
      table3(table, mySkips, theirSkips);
      table.append(el("p", "rx-note", "Computed by dynamic programming over (cards left, skips, skips), not proved in Lean."));
      view.board.append(table);
      if (!g || g.over !== null) {
        view.status(g ? won(names[g.over]) : "Set the deck and skips");
        const v = skipValue(n, skips[firstSeat], skips[1 - firstSeat]).value;
        view.describe(`With best play, the first mover (${names[firstSeat]}) wins ${pct(v)} of the time.`);
        view.button(g ? "Play again" : "Shuffle and start", begin);
        return;
      }
      view.describe(`${left()} cards left: the top card is the bomb with chance 1/${left()}.`);
      view.status(names[g.turn] === "You" ? "Your move" : `${names[g.turn]} to move`);
      view.button("Draw a card", () => bots(act("draw")));
      if (g.skips[g.turn] > 0) view.button(`Play a skip (${g.skips[g.turn]} left)`, () => bots(act("skip")));
    }
    view.say("");
    if (view.setup?.deckSize) begin();
    else draw();
    return {
      hint() {
        if (!g || g.over !== null)
          return "The computer plays the exact optimum of this model, found by dynamic programming over (cards left, your skips, its skips). The general rule is this open challenge, so the tables here are computed for these small sizes, not proved.";
        const v = skipValue(left(), g.skips[g.turn], g.skips[1 - g.turn]);
        const best = bestAction(left(), g.skips[g.turn], g.skips[1 - g.turn]);
        const skipRows = range(n).map((i) => i + 1).filter((k) => bestAction(k, g.skips[g.turn], g.skips[1 - g.turn]) === "skip");
        return (
          `DP (computed, not proved): drawing now wins ${pct(v.draw)}` + (v.skip === null ? "; you have no skip." : `, skipping wins ${pct(v.skip)}, so ${best}.`) +
          (skipRows.length ? ` With these skip counts, skipping is strictly better at ${skipRows.join(", ")} cards left.` : " With these skip counts, skipping is never strictly better.") +
          " Pattern in the computed tables (decks up to 10, up to 3 skips each): skipping is strictly better exactly when you hold more skips than your opponent and the cards left are at most the difference; otherwise drawing is at least as good."
        );
      },
    };
  },
};

export const bombGames = [bombDraw, bombSkip];
