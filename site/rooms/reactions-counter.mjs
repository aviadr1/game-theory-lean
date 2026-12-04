// Counter-card stacks: a two-player counter war (with and without final counters) and a
// three-player reaction stack with passive trigger cards.
import { el, range } from "./kit.mjs";
import { btn, card, stepper, won } from "./reactions-ui.mjs";

// ---------- counter war: rules as pure functions (mirrors Games/UnstableUnicorns/NeighWar.lean) ----------
// a, sa: counters and final counters of the card's owner ("first"); b, sb: the opponent's ("second").
// turn: who must answer (the player currently losing the exchange). over: null, true (card
// resolved) or false (card cancelled). played: the reactions on the stack, bottom to top.

export const warStart = (a, b, sa = 0, sb = 0) => ({ a, b, sa, sb, turn: "second", over: null, played: [] });
const mine = (s) => (s.turn === "first" ? s.a : s.b);
const mySuper = (s) => (s.turn === "first" ? s.sa : s.sb);
export function warMoves(s) {
  if (s.over !== null) return [];
  return ["pass", ...(mine(s) > 0 ? ["counter"] : []), ...(mySuper(s) > 0 ? ["final"] : [])];
}
export function warPlay(s, m) {
  if (!warMoves(s).includes(m)) throw new Error("illegal move " + m);
  const first = s.turn === "first";
  if (m === "pass") return { ...s, over: s.turn === "second" };
  const played = [...s.played, { by: s.turn, kind: m }];
  if (m === "counter")
    return first ? { ...s, a: s.a - 1, turn: "second", played } : { ...s, b: s.b - 1, turn: "first", played };
  return first ? { ...s, sa: s.sa - 1, over: true, played } : { ...s, sb: s.sb - 1, over: false, played };
}
// Exact minimax: does the card's owner get the card through from here?
const memo = new Map();
export function ownerWins(s) {
  if (s.over !== null) return s.over;
  const key = [s.a, s.b, s.sa, s.sb, s.turn].join();
  if (!memo.has(key)) {
    const outcomes = warMoves(s).map((m) => ownerWins(warPlay(s, m)));
    memo.set(key, s.turn === "first" ? outcomes.some(Boolean) : outcomes.every(Boolean));
  }
  return memo.get(key);
}
// The proved rule (Solutions/UnstableUnicorns/NeighWar.lean) and the catalog's condition
// for final counters (Problems/UnstableUnicorns/SuperNeighWar.lean).
export const counterWarRule = (a, b) => b <= a;
export const finalWarRule = (a, b, sa, sb) => sb === 0 && (sa > 0 || b <= a);
// Mid-exchange: the player who must answer wins iff they hold a final counter, or the other
// side holds none and they have strictly more counters.
export function answererWins(s) {
  const other = s.turn === "first" ? { n: s.b, f: s.sb } : { n: s.a, f: s.sa };
  return mySuper(s) > 0 || (other.f === 0 && mine(s) > other.n);
}
// The exact bot: a winning move if one exists (pass first, then counter, then final, so it
// spends as little as possible); when every move loses, fight on with a counter.
export function warBest(s) {
  const moves = warMoves(s);
  const meFirst = s.turn === "first";
  const good = moves.filter((m) => ownerWins(warPlay(s, m)) === meFirst);
  if (good.length) return good[0];
  return moves.includes("counter") ? "counter" : moves.includes("final") ? "final" : "pass";
}

function makeWar({ id, name, source, rules, finals }) {
  return {
    id,
    name,
    source,
    rules,
    mount(view) {
      const names = view.friend ? { first: "Player 1", second: "Player 2" } : null;
      let hands = view.setup?.hands ?? (finals ? { a: 2, b: 2, sa: 1, sb: 0 } : { a: 2, b: 2, sa: 0, sb: 0 }),
        youOwn = !view.setup?.hands,
        s = null,
        score = { you: 0, them: 0 };
      const who = (side) => names ? names[side] : (side === "first") === youOwn ? "You" : "Computer";
      const human = (side) => view.friend || who(side) === "You";
      const verb = (side, v) => who(side) + " " + (who(side) === "You" ? v : v + "s");

      function begin() {
        s = warStart(hands.a, hands.b, hands.sa, hands.sb);
        view.say(`${verb("first", "play")} an action card.`);
        botTurns();
      }
      function act(m) {
        const side = s.turn;
        s = warPlay(s, m);
        const said = m === "pass"
          ? `${verb(side, "pass")}.`
          : m === "counter" ? `${verb(side, "play")} a counter-card.` : `${verb(side, "play")} a final counter.`;
        return said;
      }
      function botTurns(prefix = "") {
        let said = prefix;
        while (s.over === null && !human(s.turn)) said += " " + act(warBest(s));
        if (said.trim()) view.say(said.trim());
        if (s.over !== null) {
          const w = s.over ? "first" : "second";
          if (!view.friend) who(w) === "You" ? score.you++ : score.them++;
        }
        draw();
      }

      function drawSetup() {
        view.status("Set the hands");
        const box = el("div", "rx-setup");
        const set = (k) => (v) => { hands = { ...hands, [k]: v }; draw(); };
        const ownerName = view.friend ? "Player 1 (card owner)" : youOwn ? "You (card owner)" : "Computer (card owner)";
        const oppName = view.friend ? "Player 2" : youOwn ? "Computer" : "You";
        stepper(box, `${ownerName}: counters`, hands.a, 0, 5, set("a"));
        if (finals) stepper(box, `${ownerName}: final counters`, hands.sa, 0, 2, set("sa"));
        stepper(box, `${oppName}: counters`, hands.b, 0, 5, set("b"));
        if (finals) stepper(box, `${oppName}: final counters`, hands.sb, 0, 2, set("sb"));
        const row = el("div", "rx-row");
        btn(row, "Random hands", () => {
          const r = (n) => Math.floor(Math.random() * (n + 1));
          hands = { a: r(4), b: r(4), sa: finals ? r(1) : 0, sb: finals ? r(1) : 0 };
          draw();
        });
        if (!view.friend) {
          const t = btn(row, youOwn ? "You play the card" : "You answer the card", () => { youOwn = !youOwn; draw(); }, "rx-toggle");
          t.setAttribute("aria-label", "Switch seat: currently " + (youOwn ? "you play the card" : "you answer the card"));
        }
        box.append(row);
        view.board.append(box);
        view.button("Start", begin);
      }

      function hand(parent, side) {
        const n = side === "first" ? s.a : s.b,
          f = side === "first" ? s.sa : s.sb;
        const h = el("div", "rx-hand" + (s.over === null && s.turn === side ? " rx-active" : ""));
        h.append(el("strong", "", who(side) + (side === "first" ? " · card owner" : " · opponent")));
        const fan = el("div", "rx-fan");
        range(n).forEach(() => card(fan, "C", "rx-mini rx-counter"));
        range(f).forEach(() => card(fan, "F", "rx-mini rx-final"));
                h.append(fan, el("small", "", `${n} counter${n === 1 ? "" : "s"}` + (finals ? `, ${f} final` : "")));
        parent.append(h);
      }

      function draw() {
        view.board.replaceChildren();
        view.clearActions();
        if (!s) return drawSetup();
        const table = el("div", "rx-table rx-war");
        hand(table, "second");
        const stack = el("ol", "rx-stack");
        stack.setAttribute("aria-label", "The stack, top first");
        const items = [{ by: "first", kind: "action" }, ...s.played];
        // Which items are live: resolve from the top, each live reaction cancels the one below.
        const live = items.map(() => true);
        for (let i = items.length - 1; i > 0; i--) if (live[i]) live[i - 1] = false;
        items.forEach((it, i) => {
          const li = el("li", `rx-card rx-${it.kind}` + (live[i] ? "" : " rx-cancelled"));
          li.append(el("strong", "", it.kind === "action" ? "Action card" : it.kind === "counter" ? "Counter" : "Final counter"));
          li.append(el("span", "", `${who(it.by)}${i ? (it.kind === "final" ? " · cannot be countered" : " · cancels the card below") : ""}`));
          stack.prepend(li);
        });
        table.append(stack);
        hand(table, "first");
        view.board.append(table);

        if (s.over !== null) {
          const w = s.over ? "first" : "second";
          view.status(won(who(w)));
          view.describe(`The action card ${s.over ? "resolves" : "is cancelled"}.` + (view.friend ? "" : ` Matches: you ${score.you}, computer ${score.them}.`));
          view.button("Play again, same hands", begin);
          view.button("Change hands", () => { s = null; view.describe(""); draw(); });
          return;
        }
        view.describe(`If nobody answers, the card ${live[0] ? "resolves" : "is cancelled"}.`);
        view.status(who(s.turn) === "You" ? "Your answer" : `${who(s.turn)} to answer`);
        for (const m of warMoves(s)) {
          const label = m === "pass" ? "Pass (let the stack resolve)"
            : m === "counter" ? `Play a counter-card (${mine(s)} left)` : `Play a final counter (${mySuper(s)} left)`;
          view.button(label, () => botTurns(act(m)));
        }
      }
      view.say("");
      if (view.setup?.hands) begin();
      else draw();
      return {
        hint() {
          const base = finals
            ? "This challenge's condition (formalized; checked by minimax for small hands, general Lean proof still open): the owner gets the card through iff the opponent holds no final counter and the owner holds one or at least as many counters (sb = 0 and (sa > 0 or b ≤ a)). The computer plays exact minimax on these hands."
            : "Proved in Lean (this challenge is solved): with a counters for the card's owner and b for the opponent, the card resolves exactly when b ≤ a. The computer plays exact minimax, which agrees with that rule.";
          if (!s) {
            const ok = finals ? finalWarRule(hands.a, hands.b, hands.sa, hands.sb) : counterWarRule(hands.a, hands.b);
            return `${base} With these hands the owner ${ok ? "wins" : "loses"} against best play.`;
          }
          if (s.over !== null) return base;
          const m = mine(s), o = s.turn === "first" ? s.b : s.a;
          const wins = answererWins(s);
          const best = warBest(s);
          return `${base} Now ${who(s.turn) === "You" ? "you" : who(s.turn)} must answer holding ${m} counter${m === 1 ? "" : "s"} against ${o}` +
            (finals ? ` (final counters: ${mySuper(s)} vs ${s.turn === "first" ? s.sb : s.sa})` : "") +
            `: the answerer ${wins ? "wins" : "loses"} with best play` +
            (wins ? ` — ${best === "counter" ? "play a counter-card" : best === "final" ? "play a final counter" : "pass"}.` : ", whatever they do.");
        },
      };
    },
  };
}

export const counterWar = makeWar({
  id: "counter-war",
  name: "Counter war · last counter wins",
  source: "catalog/UnstableUnicorns/NeighWar.toml",
  rules:
    "One player plays an action card. Whoever is currently losing the exchange may answer with a counter-card, which cancels the card below it, or pass. When someone passes, the stack resolves from the top.",
  finals: false,
});

export const counterWarSuper = makeWar({
  id: "counter-war-super",
  name: "Counter war · with final counters",
  source: "catalog/UnstableUnicorns/SuperNeighWar.toml",
  rules:
    "As in the counter war, but a final counter cannot itself be countered: playing one ends the exchange in your favour. Whoever is losing the exchange answers or passes.",
  finals: true,
});

// ---------- reaction stack with passive triggers ----------
// Seats 0 (You, who plays the action card), 1 and 2 (bots that oppose it).
// Passive cards sit face up on the table in front of a seat:
//   Echo   (once per chain) whenever another player plays a counter-card from hand, draw a counter-card.
//   Tax    whenever someone plays a counter-card from hand against your card, they discard a counter-card.
//   Mirror whenever any counter is put on the stack against your card, put a free counter on top against it.
export const PASSIVES = ["Echo", "Tax", "Mirror"];
export const PASSIVE_TEXT = {
  Echo: "Once per chain: when another player plays a counter-card, draw one.",
  Tax: "When someone counters your card, they discard a counter-card.",
  Mirror: "When anything counters your card, put a free counter on top against it.",
};
export const SEATS = 3;
export const side = (seat) => (seat === 0 ? 0 : 1);

export function newChain({ hands, passives }) {
  return {
    hands: [...hands],
    passives: passives.map((p) => [...p]),
    used: [],
    stack: [{ kind: "action", owner: 0 }],
    queue: [],
    phase: "react",
    passed: [],
    seen: [],
    steps: 0,
    outcome: null,
    note: "You play your action card.",
  };
}
// Triggers caused by putting `item` on top of `below`, in seat order from the action's owner.
export function triggersFor(s, item, below) {
  const out = [];
  for (const seat of range(SEATS)) {
    const has = (p) => s.passives[seat].includes(p);
    if (has("Echo") && item.kind === "counter" && item.owner !== seat && !s.used.includes(seat))
      out.push({ seat, card: "Echo" });
    if (has("Tax") && item.kind === "counter" && below.owner === seat && item.owner !== seat)
      out.push({ seat, card: "Tax", payer: item.owner });
    if (has("Mirror") && below.owner === seat && item.owner !== seat) out.push({ seat, card: "Mirror" });
  }
  return out;
}
// Seats that may answer the top of the stack now: the other side, holding a counter, in
// seat order after the top card's owner, and not yet passed in this window.
export function eligible(s) {
  const top = s.stack.at(-1);
  return range(SEATS)
    .map((k) => (top.owner + 1 + k) % SEATS)
    .filter((p) => side(p) !== side(top.owner) && s.hands[p] > 0 && !s.passed.includes(p));
}
export const asking = (s) => (s.phase === "react" ? eligible(s)[0] ?? null : null);
// Resolve from the top: each live counter cancels the card below it.
export function liveItems(stack) {
  const live = stack.map(() => true);
  for (let i = stack.length - 1; i > 0; i--) if (live[i]) live[i - 1] = false;
  return live;
}

// One step of the procedure. In the "react" phase with someone being asked, pass choice
// "counter" or "pass"; every other step is forced, so the outcome is a function of the choices.
export function chainStep(s, choice) {
  s = { ...s, hands: [...s.hands], stack: [...s.stack], queue: [...s.queue], passed: [...s.passed], used: [...s.used], steps: s.steps + 1 };
  if (s.phase === "triggers") {
    if (!s.queue.length) {
      s.phase = "react";
      s.seen = [];
      s.note = "All triggers are done; players may answer the top card.";
      return s;
    }
    const t = s.queue.shift();
    if (t.card === "Echo") {
      s.hands[t.seat]++;
      s.used.push(t.seat);
      s.note = `Echo (seat ${t.seat}) draws a counter-card.`;
    } else if (t.card === "Tax") {
      s.hands[t.payer] = Math.max(0, s.hands[t.payer] - 1);
      s.note = `Tax (seat ${t.seat}) makes seat ${t.payer} discard a counter-card.`;
    } else {
      const below = s.stack.at(-1);
      const item = { kind: "free", owner: t.seat };
      s.stack.push(item);
      s.queue.push(...triggersFor(s, item, below));
      s.note = `Mirror (seat ${t.seat}) puts a free counter on top.`;
    }
    // Trigger processing is forced; if its whole state comes back with nothing spent, it repeats forever.
    const key = JSON.stringify([s.hands, s.used, s.queue, s.stack.at(-1).owner, s.stack.at(-1).kind]);
    if (s.seen.includes(key)) {
      s.phase = "loop";
      s.note = "The same situation came back with nothing spent: these triggers would fire forever.";
    } else s.seen = [...s.seen, key];
    return s;
  }
  if (s.phase === "react") {
    const p = eligible(s)[0];
    if (p === undefined) {
      s.phase = "done";
      s.outcome = liveItems(s.stack)[0];
      s.note = `Everyone passed. The stack resolves from the top: the action card ${s.outcome ? "resolves" : "is cancelled"}.`;
      return s;
    }
    if (choice !== "counter" && choice !== "pass") throw new Error("seat " + p + " must choose");
    if (choice === "pass") {
      s.passed.push(p);
      s.note = `Seat ${p} passes.`;
      return s;
    }
    s.hands[p]--;
    const below = s.stack.at(-1);
    const item = { kind: "counter", owner: p };
    s.stack.push(item);
    s.queue = triggersFor(s, item, below);
    s.passed = [];
    s.seen = [];
    s.phase = "triggers";
    s.note = `Seat ${p} plays a counter-card.`;
    return s;
  }
  return s;
}
// The bots always answer a card from the other side when they can.
export const stackBot = () => "counter";

export const PRESETS = {
  quiet: { hands: [2, 1, 1], passives: [["Echo"], ["Tax"], []] },
  mirror: { hands: [1, 2, 1], passives: [["Mirror"], ["Echo"], ["Tax"]] },
  loop: { hands: [1, 1, 0], passives: [["Mirror"], ["Mirror"], []] },
};

export const counterStack = {
  id: "counter-stack",
  name: "Reaction stack · triggers and loops",
  source: "catalog/UnstableUnicorns/DeadlockFreedom.toml",
  solo: true,
  rules:
    "Build each seat's hand of counter-cards and its passive trigger cards, then play your action card and step through the resolution: triggers fire in seat order, then the other side may counter the top card. See whether the stack resolves, and how.",
  mount(view) {
    const SEAT_NAMES = ["You", "Left bot", "Right bot"];
    let config = structuredClone(PRESETS.mirror),
      s = null;

    function drawSetup() {
      view.status("Build the table");
      view.describe("Passive cards: " + PASSIVES.map((p) => `${p}: ${PASSIVE_TEXT[p]}`).join("\n"));
      const box = el("div", "rx-seats rx-setup");
      range(SEATS).forEach((seat) => {
        const sbox = el("div", "rx-seat");
        sbox.append(el("strong", "", SEAT_NAMES[seat] + (seat === 0 ? " · plays the action" : " · opposes it")));
        stepper(sbox, `${SEAT_NAMES[seat]} counters`, config.hands[seat], 0, 3, (v) => { config.hands[seat] = v; draw(); });
        const row = el("div", "rx-row");
        for (const p of PASSIVES) {
          const on = config.passives[seat].includes(p);
          const b = btn(row, p, () => {
            config.passives[seat] = on ? config.passives[seat].filter((x) => x !== p) : [...config.passives[seat], p];
            draw();
          }, "rx-toggle");
          b.setAttribute("aria-pressed", String(on));
          b.setAttribute("aria-label", `${SEAT_NAMES[seat]}: ${p} card ${on ? "on" : "off"}`);
        }
        sbox.append(row);
        box.append(sbox);
      });
      const pre = el("div", "rx-row");
      for (const [k, label] of [["quiet", "Preset: no Mirror"], ["mirror", "Preset: one Mirror"], ["loop", "Preset: two Mirrors"]])
        btn(pre, label, () => { config = structuredClone(PRESETS[k]); draw(); });
      box.append(pre);
      view.board.append(box);
      view.button("Play your action card", () => {
        s = newChain(config);
        view.describe("");
        view.say(s.note);
        draw();
      });
    }

    function advance(choice) {
      s = chainStep(s, choice);
      view.say(s.note);
      draw();
    }
    const needsYou = () => asking(s) === 0;
    function botStep() {
      const p = asking(s);
      advance(p === null ? undefined : stackBot(s, p));
    }

    function draw() {
      view.board.replaceChildren();
      view.clearActions();
      if (!s) return drawSetup();
      const table = el("div", "rx-table");
      const seats = el("div", "rx-seats");
      range(SEATS).forEach((seat) => {
        const sb = el("div", "rx-seat" + (asking(s) === seat ? " rx-active" : ""));
        sb.append(el("strong", "", SEAT_NAMES[seat]));
        sb.append(el("span", "", `${s.hands[seat]} counter${s.hands[seat] === 1 ? "" : "s"} in hand`));
        sb.append(el("small", "", s.passives[seat].length
          ? s.passives[seat].map((p) => p + (p === "Echo" && s.used.includes(seat) ? " (used)" : "")).join(", ")
          : "no passive cards"));
        seats.append(sb);
      });
      table.append(seats);
      const stack = el("ol", "rx-stack");
      stack.setAttribute("aria-label", "The stack, top first");
      const live = liveItems(s.stack);
      const shown = s.stack.length > 12 ? s.stack.length - 12 : 0;
      s.stack.slice(shown).forEach((it, j) => {
        const i = j + shown;
        const li = el("li", `rx-card rx-${it.kind === "free" ? "counter rx-free" : it.kind}` + (live[i] ? "" : " rx-cancelled"));
        li.append(el("strong", "", it.kind === "action" ? "Action card" : it.kind === "free" ? "Free counter (Mirror)" : "Counter-card"));
        li.append(el("span", "", SEAT_NAMES[it.owner]));
        stack.prepend(li);
      });
      if (shown) stack.append(el("li", "rx-note", `… ${shown} more below`));
      table.append(stack);
      if (s.queue.length) table.append(el("p", "rx-note", "Waiting triggers: " + s.queue.map((t) => `${SEAT_NAMES[t.seat]}’s ${t.card}`).join(", ")));
      view.board.append(table);

      if (s.phase === "done" || s.phase === "loop") {
        view.status(s.phase === "loop" ? "Loop: it never ends" : s.outcome ? "Your action resolves" : "Your action is cancelled");
        view.describe(s.phase === "loop"
          ? "Two Mirrors on opposite sides answer each other forever, so this card set has no deadlock-free resolution once one of them is countered."
          : `Resolved after ${s.steps} steps with a single outcome.`);
        view.button("Replay this table", () => { s = newChain(config); view.describe(""); draw(); });
        view.button("Edit the table", () => { s = null; draw(); });
        return;
      }
      if (needsYou()) {
        view.status("Answer the top card?");
        view.button(`Play a counter-card (${s.hands[0]} left)`, () => advance("counter"));
        view.button("Pass", () => advance("pass"));
      } else {
        view.status(s.phase === "triggers" ? "Triggers firing" : "Reaction window");
        view.button("Step", botStep);
        view.button("Run until you must choose", () => {
          let guard = 500;
          while (guard-- && (s.phase === "triggers" || s.phase === "react") && !needsYou()) {
            const p = asking(s);
            s = chainStep(s, p === null ? undefined : stackBot(s, p));
          }
          view.say(s.note);
          draw();
        });
      }
    }
    view.say("");
    draw();
    return {
      hint() {
        return (
          "Each step is forced except a player's choice to counter or pass, and triggers fire in a fixed seat order, so the same choices always give the same outcome. " +
          "Termination in this toy card set: every counter-card played spends a card from hand, Echo refunds at most one per seat per chain, and a Mirror only answers a counter against its owner. " +
          "With Mirrors on at most one side the chain always ends (checked exhaustively in tests for hands up to 2 and every choice); two Mirrors on opposite sides feed each other, so countering one of their cards loops. " +
          "This is our own small model; the challenge itself, about real card sets, is still open."
        );
      },
    };
  },
};

export const counterGames = [counterWar, counterWarSuper, counterStack];
