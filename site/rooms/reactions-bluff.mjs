// Bug-card bluffing: one pass (a 2×2 zero-sum game) and a three-player chain with peeking.
import { el, range } from "./kit.mjs";
import { btn, card, pct, stats, won } from "./reactions-ui.mjs";

export const KINDS = ["Beetle", "Moth"];
export const other = (kind) => (kind === KINDS[0] ? KINDS[1] : KINDS[0]);

// ---------- one pass: rules as pure functions ----------

// Payoff to the passer: +1 when the receiver guesses wrong (and takes the card), −1 otherwise.
export const passerPayoff = (lie, callTrue) => (lie === callTrue ? 1 : -1);
// Expected payoff to the passer when the passer lies with probability p and the
// receiver calls "true" with probability q.
export const expectedPayoff = (p, q) => (1 - 2 * p) * (1 - 2 * q);
// What a best response gains per round against a player who leans with rate p: |1 − 2p|.
export const exploitGain = (p) => Math.abs(1 - 2 * p);

// +1 if the observed rate count/total is clearly above 1/2, −1 if clearly below, else 0.
export function bias(count, total, margin = 0.1, minRounds = 6) {
  if (total < minRounds) return 0;
  const r = count / total;
  return r > 0.5 + margin ? 1 : r < 0.5 - margin ? -1 : 0;
}

// The computer as passer: lie or not. At equilibrium it lies half the time; with exploit
// on, it best-responds to a clear bias in how often you call "true".
export function computerLies({ exploit = false, calls = 0, trueCalls = 0 } = {}, random = Math.random) {
  const b = exploit ? bias(trueCalls, calls) : 0;
  if (b === 1) return true; // you call "true" too often: lie
  if (b === -1) return false; // you call "false" too often: tell the truth
  return random() < 0.5;
}

// The computer as receiver: call "true" or not, symmetric to computerLies.
export function computerCallsTrue({ exploit = false, passes = 0, lies = 0 } = {}, random = Math.random) {
  const b = exploit ? bias(lies, passes) : 0;
  if (b === 1) return false; // you lie too often: call "false"
  if (b === -1) return true; // you tell the truth too often: call "true"
  return random() < 0.5;
}

// ---------- the chain: rules as pure functions ----------

// A round: the passer holds a card; seen lists players who know what it is.
export function newRound(starter, kind) {
  return { card: kind, passer: starter, receiver: null, claim: null, seen: [starter], chain: [], over: null };
}
// Players the current holder may pass to (never someone who has already seen the card).
export const passTargets = (round, players = 3) =>
  range(players).filter((p) => !round.seen.includes(p) && p !== round.receiver);
export function pass(round, to, claim) {
  const from = round.receiver ?? round.passer;
  return {
    ...round,
    passer: from,
    receiver: to,
    claim,
    seen: round.receiver === null ? round.seen : [...round.seen, round.receiver],
    chain: [...round.chain, { from, to, claim }],
  };
}
// The receiver may peek and pass on only if someone has not seen the card yet.
export const canPassOn = (round, players = 3) => passTargets(round, players).length > 0;
// The receiver calls the claim "true" or "false"; whoever was wrong takes the card.
export function call(round, callTrue) {
  const right = (round.claim === round.card) === callTrue;
  return { ...round, over: { callTrue, right, taker: right ? round.passer : round.receiver } };
}
export const LOSE_AT = 3; // holding this many cards of one kind loses the match
export const loser = (piles) => piles.findIndex((pile) => KINDS.some((k) => pile[k] >= LOSE_AT));

// A heuristic bot for the chain (the chain's equilibrium is an open problem).
export const chainBot = {
  claim: (kind, random = Math.random) => (random() < 0.5 ? kind : other(kind)),
  target: (round, random = Math.random) => {
    const options = passTargets(round);
    return options[Math.floor(random() * options.length)];
  },
  // Pass on more readily when taking the claimed kind would put you one card from losing.
  passOn: (round, pile, random = Math.random) =>
    canPassOn(round) && random() < (pile[round.claim] >= LOSE_AT - 1 ? 0.7 : 0.35),
  callTrue: (random = Math.random) => random() < 0.5,
};

// ---------- drawing ----------

function bug(parent, kind, faceDown = false) {
  const c = card(parent, "", "rx-bug " + (faceDown ? "rx-down" : kind === KINDS[0] ? "rx-beetle" : "rx-moth"));
  if (faceDown) {
    c.append(el("span", "rx-card-back", "?"));
    c.setAttribute("aria-label", "face-down card");
  } else {
    const svg =
      kind === KINDS[0]
        ? '<svg viewBox="0 0 40 40" aria-hidden="true"><ellipse cx="20" cy="22" rx="10" ry="13" /><circle cx="20" cy="8" r="4.5" /><path d="M20 10v25M10 17l-6-4M10 23H3M10 29l-6 4M30 17l6-4M30 23h7M30 29l6 4" /></svg>'
        : '<svg viewBox="0 0 40 40" aria-hidden="true"><path d="M20 12 5 6l4 16 11-4zM20 12l15-6-4 16-11-4zM20 18 9 24l5 9 6-11zM20 18l11 6-5 9-6-11z" /><path d="M20 10v24M18 9l-4-6M22 9l4-6" /></svg>';
    c.insertAdjacentHTML("afterbegin", svg);
    c.append(el("span", "rx-card-name", kind));
    c.setAttribute("aria-label", kind + " card");
  }
  return c;
}

// ---------- game: one pass ----------

const poss = (name) => (name === "You" ? "Your" : name + "’s");

export const bluffPass = {
  id: "bluff-pass",
  name: "Bug bluff · one pass",
  source: "catalog/CockroachPoker/SinglePass.toml",
  rules:
    "The passer secretly gets a Beetle or a Moth, slides it face down and names a bug, truthfully or not. The receiver calls the claim “true” or “false”. Whoever is wrong takes the card (−1); the other scores +1.",
  mount(view) {
    const names = view.friend ? ["Player 1", "Player 2"] : ["You", "Computer"];
    // Per-player tallies (index 0 = You / Player 1).
    const t = [0, 1].map(() => ({ score: 0, passes: 0, lies: 0, calls: 0, trueCalls: 0 }));
    let exploit = view.setup?.exploit ?? false,
      phase = "role", // role → claim → gate → call → reveal
      passer = 0,
      kind = null,
      claim = null,
      callTrue = null,
      rounds = 0;
    const lie = () => claim !== kind;

    function startRound(p, openingCard) {
      passer = p;
      kind = openingCard ?? KINDS[Math.random() < 0.5 ? 0 : 1];
      claim = callTrue = null;
      if (!view.friend && passer === 1) {
        claim = computerLies({ exploit, ...t[0] }) ? other(kind) : kind;
        phase = "call";
      } else phase = view.friend ? "gate-pass" : "claim";
      draw();
    }
    function finish() {
      const pay = passerPayoff(lie(), callTrue);
      const r = 1 - passer;
      t[passer].score += pay;
      t[r].score -= pay;
      t[passer].passes++;
      if (lie()) t[passer].lies++;
      t[r].calls++;
      if (callTrue) t[r].trueCalls++;
      rounds++;
      phase = "reveal";
      const taker = pay === 1 ? names[r] : names[passer];
      view.say(`${names[passer]} said “${claim}” (${lie() ? "a lie" : "the truth"}); ${names[r]} called “${callTrue ? "true" : "false"}”. ${taker} ${taker === "You" ? "take" : "takes"} the card.`);
      draw();
    }
    function claimMade(c) {
      claim = c;
      if (view.friend) phase = "gate-call";
      else {
        callTrue = computerCallsTrue({ exploit, ...t[0] });
        return finish();
      }
      draw();
    }

    function draw() {
      view.board.replaceChildren();
      view.clearActions();
      const table = el("div", "rx-table");
      const r = 1 - passer;
      if (phase === "role") {
        view.status(view.friend ? "Player 1 passes first" : "Choose your seat");
        table.append(el("p", "rx-note", "Play as many rounds as you like. The computer mixes 50/50 unless you let it exploit you."));
      } else {
        const slot = el("div", "rx-slot");
        slot.append(el("span", "rx-label", `${names[passer]} → ${names[r]}`));
        const showFace = phase === "reveal" || (phase === "claim" && (view.friend || passer === 0));
        bug(slot, kind, !showFace);
        if (claim) slot.append(el("p", "rx-claim", `“This is a ${claim}.”`));
        if (callTrue !== null) slot.append(el("p", "rx-claim", `Called: “${callTrue ? "true" : "false"}”`));
        table.append(slot);
      }
      // Stats panel.
      const me = t[0];
      const rows = [
        ["Rounds", String(rounds)],
        [`${poss(names[0])} net score`, (me.score > 0 ? "+" : "") + me.score],
        [`${poss(names[0])} lie rate`, me.passes ? `${pct(me.lies / me.passes)} of ${me.passes}` : "—"],
        [`${poss(names[0])} “true” calls`, me.calls ? `${pct(me.trueCalls / me.calls)} of ${me.calls}` : "—"],
      ];
      if (view.friend)
        rows.push(
          [`${poss(names[1])} lie rate`, t[1].passes ? `${pct(t[1].lies / t[1].passes)} of ${t[1].passes}` : "—"],
          [`${poss(names[1])} “true” calls`, t[1].calls ? `${pct(t[1].trueCalls / t[1].calls)} of ${t[1].calls}` : "—"],
        );
      stats(table, rows);
      if (!view.friend) {
        const tog = btn(table, `Computer exploits your bias: ${exploit ? "on" : "off"}`, () => {
          exploit = !exploit;
          draw();
        }, "rx-toggle");
        tog.setAttribute("aria-pressed", String(exploit));
        table.append(el("p", "rx-note", exploit
          ? "On: after 6 rounds, if your lie rate or “true” rate drifts more than 10 points from 50%, the computer plays the pure best response."
          : "Off: the computer plays the 50/50 equilibrium, so nothing you do changes your expected score (0 per round)."));
      }
      view.board.append(table);

      if (phase === "role" || phase === "reveal") {
        if (phase === "reveal") view.status(rounds + (rounds === 1 ? " round played" : " rounds played"));
        if (view.friend) view.button(`Next round: ${names[rounds % 2]} passes`, () => startRound(rounds % 2));
        else {
          view.button("Next round as passer", () => startRound(0));
          view.button("Next round as receiver", () => startRound(1));
        }
      } else if (phase === "gate-pass" || phase === "gate-call") {
        const who = phase === "gate-pass" ? passer : r;
        view.status(`Hand the device to ${names[who]}`);
        view.describe(phase === "gate-pass" ? "The passer will see the card." : "The receiver sees only the claim.");
        view.button(`I am ${names[who]}: continue`, () => {
          phase = phase === "gate-pass" ? "claim" : "call";
          view.describe("");
          draw();
        });
      } else if (phase === "claim") {
        view.status(`${names[passer] === "You" ? "You pass" : names[passer] + " passes"}: name a bug`);
        for (const k of KINDS) view.button(`Say “${k}”${k === kind ? " (truth)" : " (lie)"}`, () => claimMade(k));
      } else if (phase === "call") {
        view.status(`${names[r] === "You" ? "Your call" : names[r] + "’s call"}: is it a ${claim}?`);
        for (const v of [true, false])
          view.button(`Call “${v ? "true" : "false"}”`, () => {
            callTrue = v;
            finish();
          });
      }
    }
    view.describe("");
    if (view.setup?.card) startRound(0, view.setup.card);
    else draw();
    return {
      hint() {
        const me = t[0];
        const p = me.passes ? me.lies / me.passes : 0.5,
          q = me.calls ? me.trueCalls / me.calls : 0.5;
        return (
          "Proved in Lean (the one-pass challenge, solved): one pass has no pure equilibrium, and lying half the time against a 50/50 caller is an equilibrium worth 0. " +
          "That every equilibrium is exactly 50/50 is the standard minimax fact stated in the companion bluff-rate challenge (formalized, not yet proved in the repo). " +
          `Why: if you lie with rate p and the caller says “true” with rate q, your expected score is (1−2p)(1−2q). Your lie rate so far is ${pct(p)} and your “true” rate ${pct(q)}, ` +
          `so a best-responding opponent would gain ${exploitGain(p).toFixed(2)} per passing round and ${exploitGain(q).toFixed(2)} per calling round from you. Toss a mental coin.`
        );
      },
    };
  },
};

// ---------- game: the chain ----------

export const bluffChain = {
  id: "bluff-chain",
  name: "Bug bluff · chain of three",
  source: "catalog/CockroachPoker/Cascade.toml",
  rules:
    "Three players. The passer slides a secret Beetle or Moth to someone and names a bug. The receiver either calls “true”/“false” (whoever is wrong takes the card) or peeks and passes it to a player who has not seen it, with a new claim. Hold 3 cards of one kind and you lose.",
  mount(view) {
    const names = view.friend ? ["Player 1", "Player 2", "Player 3"] : ["You", "Left bot", "Right bot"];
    const human = (p) => view.friend || p === 0;
    const piles = range(3).map(() => Object.fromEntries(KINDS.map((k) => [k, 0])));
    let round = null,
      peeked = false, // the current human receiver has looked at the card
      gate = null, // friend mode: who must take the device
      starter = 0,
      lost = -1,
      log = [];

    function deal() {
      round = newRound(starter, KINDS[Math.random() < 0.5 ? 0 : 1]);
      peeked = false;
      gate = view.friend ? starter : null;
      log = [];
      runBots();
    }
    // The player whose decision is next.
    const actor = () => (round.receiver === null ? round.passer : round.receiver);
    function doPass(to, claim) {
      const from = actor();
      round = pass(round, to, claim);
      log.push(`${names[from]} → ${names[to]}: “${claim}”`);
      peeked = false;
      if (view.friend) gate = to;
    }
    function doCall(v) {
      round = call(round, v);
      const o = round.over;
      piles[o.taker][round.card]++;
      log.push(`${names[round.receiver]} called “${v ? "true" : "false"}”. It was a ${round.card}. ${names[o.taker]} ${o.taker === 0 && !view.friend ? "take" : "takes"} it.`);
      view.say(log.at(-1));
      lost = loser(piles);
      starter = o.taker;
    }
    function runBots() {
      let guard = 10;
      while (round && !round.over && !human(actor()) && guard--) {
        const a = actor();
        if (round.receiver === null || chainBot.passOn(round, piles[a])) {
          // a bot passer (or a bot peeking) knows the card
          doPass(chainBot.target(round), chainBot.claim(round.card));
        } else doCall(chainBot.callTrue());
      }
      draw();
    }

    function draw() {
      view.board.replaceChildren();
      view.clearActions();
      const wrap = el("div", "rx-table");
      const seats = el("div", "rx-seats");
      range(3).forEach((p) => {
        const s = el("div", "rx-seat" + (round && !round.over && actor() === p ? " rx-active" : ""));
        s.append(el("strong", "", names[p]));
        s.append(el("span", "", KINDS.map((k) => `${k}s ${piles[p][k]}`).join(" · ")));
        seats.append(s);
      });
      wrap.append(seats);
      if (round) {
        const slot = el("div", "rx-slot");
        const a = actor();
        const canSee = round.over || (gate === null && human(a) && (round.receiver === null || peeked));
        bug(slot, round.card, !canSee);
        wrap.append(slot);
        const ol = el("ol", "rx-chain");
        ol.setAttribute("aria-label", "Claims so far");
        for (const line of log) ol.append(el("li", "", line));
        wrap.append(ol);
      }
      view.board.append(wrap);

      if (lost >= 0) {
        view.status(`${names[lost]} ${lost === 0 && !view.friend ? "lose" : "loses"}!`);
        view.describe(`${names[lost]} collected ${LOSE_AT} of one kind.`);
        return;
      }
      if (!round || round.over) {
        view.status(round ? "Round over" : "Ready");
        view.button(`Deal: ${names[starter]} ${starter === 0 && !view.friend ? "pass" : "passes"} first`, deal);
        return;
      }
      const a = actor();
      if (gate !== null) {
        view.status(`Hand the device to ${names[gate]}`);
        view.button(`I am ${names[gate]}: continue`, () => {
          gate = null;
          draw();
        });
        return;
      }
      const me = names[a] === "You";
      if (round.receiver === null || peeked) {
        view.status(me ? "Pass the card: pick who and what to say" : `${names[a]}: pass the card`);
        for (const to of passTargets(round))
          for (const k of KINDS)
            view.button(`To ${names[to]}: “${k}”${k === round.card ? "" : " (lie)"}`, () => {
              doPass(to, k);
              runBots();
            });
      } else {
        view.status(`${me ? "You" : names[a]} received “${round.claim}”`);
        for (const v of [true, false])
          view.button(`Call “${v ? "true" : "false"}”`, () => {
            doCall(v);
            runBots();
          });
        if (canPassOn(round))
          view.button("Peek and pass it on", () => {
            peeked = true;
            draw();
          });
      }
    }
    view.say("");
    if (view.setup?.claim) {
      round = pass(newRound(1, KINDS[Math.random() < 0.5 ? 0 : 1]), 0, view.setup.claim);
      gate = view.friend ? 0 : null;
      log.push(`${names[1]} → ${names[0]}: “${round.claim}”`);
    }
    draw();
    return {
      hint() {
        const where = round && !round.over && round.receiver !== null ? ` The claim in front of you came after ${round.chain.length} pass${round.chain.length > 1 ? "es" : ""}.` : "";
        return (
          "With a single pass, lying and calling 50/50 is the proved equilibrium (the solved one-pass challenge). Once receivers may peek and pass on, the equilibrium pass-vs-call frequencies for 3 players are an open problem (this challenge), so the bots here are heuristic: they lie and call 50/50 and pass on 35% of the time (70% when one more card of the claimed kind would knock them out). " +
          "Peeking turns you into an informed passer, but the last player in the chain must call blind, and every claim before theirs is cheap talk." + where
        );
      },
    };
  },
};

export const bluffGames = [bluffPass, bluffChain];
