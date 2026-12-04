// Two role-claim games: the single claim-and-challenge duel of Games/Coup/Challenge.lean, and a small
// original card game showing why a player who never bluffs can be exploited.
import { el, rng, shuffle } from "./kit.mjs";
import { cardEl, curtain, panel, pct, signed, usePokerStyles } from "./poker-common.mjs";

/* ---------------- Claim duel (Games/Coup/Challenge.lean) ---------------- */

// The 2×2 game singleClaimGame p q gain penalty: claimant rows Honest / Bluff, challenger columns
// Accept / Challenge, payoffs to the claimant scaled by q.
export function claimMatrix({ p, q, gain, penalty }) {
  return [
    [p * gain, p * (gain + penalty)],
    [q * gain, p * (gain + penalty) - (q - p) * penalty],
  ];
}
// The mixed equilibrium when bluffing is punishable, p(gain + 2·penalty) < q(gain + penalty):
// without the role the claimant bluffs with probability bluff; the challenger challenges with
// probability challenge; value is the claimant's expected payoff per round (unscaled).
export function claimEquilibrium({ p, q, gain, penalty }) {
  return {
    punishable: p * (gain + 2 * penalty) < q * (gain + penalty),
    bluff: (p * penalty) / ((q - p) * (gain + penalty)),
    challenge: gain / (gain + penalty),
    scaledValue: (p * gain * (gain + 2 * penalty)) / (gain + penalty),
    value: (p * gain * (gain + 2 * penalty)) / (gain + penalty) / q,
  };
}
// Claimant's payoff for one round.
export function claimPayoff({ gain, penalty }, holds, claims, challenged) {
  if (!claims) return 0;
  if (!challenged) return gain;
  return holds ? gain + penalty : -penalty;
}
export const PRESETS = [
  { p: 1, q: 5, gain: 2, penalty: 3 },
  { p: 1, q: 3, gain: 2, penalty: 2 },
  { p: 2, q: 5, gain: 3, penalty: 2 },
  { p: 1, q: 2, gain: 1, penalty: 1 },
];
export const DUEL_ROUNDS = 20;
const frac = (x) => {
  for (let d = 1; d <= 60; d++) if (Math.abs(x * d - Math.round(x * d)) < 1e-9) return `${Math.round(x * d)}/${d}`;
  return x.toFixed(3);
};

export const claimDuel = {
  id: "claim-duel",
  name: "Claim duel · bluff or challenge",
  source: "Games/Coup/Challenge.lean",
  rules:
    "Each round the claimant secretly holds the role with the prior chance shown, then may claim it; the other player allows or challenges. An allowed claim scores the gain; a challenge costs the loser the penalty (an honest claimant also keeps the gain). Roles swap every round for 20 rounds.",
  mount(view) {
    usePokerStyles();
    const random = rng(Date.now());
    let preset = 0,
      round,
      totals,
      claimantSum,
      holds,
      claims,
      last;
    const P = () => PRESETS[preset];
    const name = (pl) => (view.friend ? `Player ${pl + 1}` : pl === 0 ? "You" : "Computer");
    const claimant = () => round % 2; // player 0 claims on even rounds... starts with player 0
    function reset() {
      round = 0;
      totals = [0, 0];
      claimantSum = 0;
      last = "";
      start();
    }
    function start() {
      if (round >= DUEL_ROUNDS) return draw("over");
      holds = random() < P().p / P().q;
      claims = null;
      const c = claimant();
      if (!view.friend && c === 1) {
        const eq = claimEquilibrium(P());
        claims = holds || random() < eq.bluff;
        if (!claims) return settle(false);
        return draw("judge");
      }
      if (view.friend) curtain(view, name(c), () => draw("claim"), "Only the claimant may see whether they hold the role.");
      else draw("claim");
    }
    function choose(claim) {
      claims = claim;
      if (!claims) return settle(false);
      if (!view.friend) return settle(random() < claimEquilibrium(P()).challenge);
      curtain(view, name(1 - claimant()), () => draw("judge"), "Decide whether to challenge the claim.");
    }
    function settle(challenged) {
      const u = claimPayoff(P(), holds, claims, challenged);
      const c = claimant();
      totals[c] += u;
      totals[1 - c] -= u;
      claimantSum += u;
      last = !claims
        ? `${name(c)} did not claim: 0 points.`
        : `${name(c)} claimed and ${challenged ? "was challenged" : "was allowed"}. ${name(c)} ${holds ? "held" : "did not hold"} the role: claimant ${signed(u)}.`;
      round++;
      draw("result");
    }
    function draw(phase) {
      view.board.replaceChildren();
      view.clearActions();
      const pr = P();
      const eq = claimEquilibrium(pr);
      const setup = el("div", "pk-row");
      const label = el("label", "pk-select", "Parameters ");
      const sel = el("select");
      PRESETS.forEach((x, i) => {
        const o = el("option", "", `prior ${x.p}/${x.q}, gain ${x.gain}, penalty ${x.penalty}`);
        o.value = i;
        sel.append(o);
      });
      sel.value = preset;
      sel.addEventListener("change", () => {
        preset = +sel.value;
        reset();
      });
      label.append(sel);
      setup.append(label);
      const c = claimant();
      const seats = el("div", "pk-seats pk-two");
      for (const pl of [0, 1]) {
        const box = el("div", "pk-seat" + (phase !== "over" && phase !== "result" && (phase === "claim" ? pl === c : pl !== c) ? " pk-active" : ""));
        const role = phase === "over" ? "" : pl === (phase === "result" ? 1 - c : c) ? "claimant" : "challenger";
        box.append(el("strong", "", name(pl)), el("small", "", role), el("small", "pk-chips", `total ${signed(totals[pl])}`));
        seats.append(box);
      }
      const roleCard = el("div", "pk-boardcard");
      const seeCard = phase === "claim" || phase === "result";
      roleCard.append(
        el("small", "", "Claimant's role card"),
        cardEl(seeCard ? (holds ? "✓" : "✗") : null, holds && seeCard ? "pk-good" : "", seeCard ? (holds ? "holds the role" : "does not hold the role") : "hidden role card"),
      );
      const stats = panel("Theory vs practice", "pk-log");
      const avg = round ? claimantSum / round : 0;
      stats.append(
        el("p", "", `Equilibrium: without the role, bluff ${frac(eq.bluff)} of the time; challenge ${frac(eq.challenge)} of claims.`),
        el("p", "", `Value to the claimant: p·gain·(gain+2·penalty)/(gain+penalty)/q = ${frac(eq.value)} ≈ ${eq.value.toFixed(3)} per round.`),
        el("p", "", `Claimant's running average over ${round} round${round === 1 ? "" : "s"}: ${round ? avg.toFixed(3) : "—"}.`),
      );
      view.board.append(setup, seats, roleCard, stats);
      view.describe(`Round ${Math.min(round + (phase === "result" || phase === "over" ? 0 : 1), DUEL_ROUNDS)} of ${DUEL_ROUNDS}. Prior ${pr.p}/${pr.q}, gain ${pr.gain}, penalty ${pr.penalty}.`);
      if (phase === "over") {
        const d = totals[0] - totals[1];
        view.status(d === 0 ? "Match over: a tie" : `Match over: ${name(d > 0 ? 0 : 1)} ${d > 0 && !view.friend ? "win" : "wins"}`);
        view.say(last);
        return;
      }
      if (phase === "result") {
        view.status(round >= DUEL_ROUNDS ? "Last round played" : "Round over");
        view.say(last);
        view.button(round >= DUEL_ROUNDS ? "See the result" : "Next round", start);
        return;
      }
      if (phase === "claim") {
        view.status(`${name(c)}: claim or not?`);
        view.say(holds ? "You hold the role." : "You do not hold the role.");
        view.button(holds ? "Claim the role (honest)" : "Claim the role (bluff)", () => choose(true));
        view.button("Don’t claim (score 0)", () => choose(false));
        return;
      }
      view.status(`${name(1 - c)}: challenge?`);
      view.say(`${name(c)} claims the role.`);
      view.button("Challenge", () => settle(true));
      view.button("Allow", () => settle(false));
    }
    reset();
    return {
      hint() {
        const eq = claimEquilibrium(P());
        return (
          `In this 2×2 game neither pure strategy is stable: never bluffing lets the challenger always allow, and always bluffing invites a challenge. At equilibrium the claimant bluffs ${frac(eq.bluff)} of the time without the role and the challenger challenges ${frac(eq.challenge)} = gain/(gain+penalty) of claims, which makes the other side indifferent. ` +
          `The value p·gain·(gain+2·penalty)/((gain+penalty)·q) = ${frac(eq.value)} per round is what the ChallengeEquilibrium challenge asks you to prove. ` +
          (view.friend ? "" : "The computer plays that equilibrium mix, so whatever you do (short of declining an honest claim) the claimant's long-run average tends to the value.")
        );
      },
    };
  },
};

/* ---------------- Claim cards: never bluffing is exploitable ---------------- */

export const ROLES = ["Banker", "Collector", "Clerk"];
export const ROLE_POWER = ["take 3 coins", "take 2 coins from the other player", "no special action"];
export const CLAIM_DECK = [0, 0, 1, 1, 2, 2];
export const GOAL = 7;
export const LIVES = 2;

export function newGame(random = Math.random, first = 0, ownRole) {
  const cards = [...CLAIM_DECK];
  if (ownRole !== undefined) cards.splice(cards.indexOf(ownRole), 1);
  const deck = shuffle(cards, random);
  return { hands: [ownRole ?? deck.pop(), deck.pop()], deck, coins: [0, 0], lives: [LIVES, LIVES], turn: first, winner: -1 };
}
// Actions: "work" (+1 coin, cannot be challenged) or "claim0" / "claim1" (claim Banker / Collector).
export const ACTIONS = ["work", "claim0", "claim1"];
function gain(s, me, role) {
  if (role === 0) s.coins[me] += 3;
  else {
    const take = Math.min(2, s.coins[1 - me]);
    s.coins[1 - me] -= take;
    s.coins[me] += take;
  }
}
function redraw(s, me, random) {
  s.deck.push(s.hands[me]);
  s.deck = shuffle(s.deck, random);
  s.hands[me] = s.deck.pop();
}
function checkWin(s) {
  for (const p of [0, 1]) if (s.lives[p] <= 0) s.winner = 1 - p;
  if (s.winner < 0) for (const p of [0, 1]) if (s.coins[p] >= GOAL) s.winner = p;
}
// Play one turn. challenged only matters for claims. Returns the new state and what happened.
export function playTurn(s0, action, challenged, random = Math.random) {
  const s = structuredClone(s0);
  const me = s.turn;
  let event;
  if (action === "work") {
    s.coins[me] += 1;
    event = "work";
  } else {
    const role = +action.slice(5);
    const honest = s.hands[me] === role;
    if (!challenged) {
      gain(s, me, role);
      event = "allowed";
    } else if (honest) {
      s.lives[1 - me] -= 1;
      gain(s, me, role);
      event = "caught-challenger";
    } else {
      s.lives[me] -= 1;
      event = "caught-bluff";
    }
  }
  redraw(s, me, random); // every turn ends with a fresh card
  checkWin(s);
  if (s.winner < 0) s.turn = 1 - me;
  return { state: s, event };
}

// Computer styles. "honest" never claims a role it lacks; "mixed" sometimes bluffs; "bluffer" is
// the exploiting strategy: it claims Banker every turn and never challenges an honest opponent.
export const STYLES = { honest: "always honest", mixed: "mixed (bluffs sometimes)" };
export function chooseAction(style, s, random = Math.random) {
  const me = s.turn;
  const card = s.hands[me];
  if (card === 1 && s.coins[1 - me] >= 2) return "claim1";
  // The bluffer avoids bluffing a game-winning claim, which its opponent would surely challenge.
  if (style === "bluffer") return card === 0 || s.coins[me] + 3 < GOAL ? "claim0" : "work";
  if (card === 0) return "claim0";
  if (style === "mixed" && random() < 0.4) return random() < 0.75 || s.coins[1 - me] < 2 ? "claim0" : "claim1";
  return "work";
}
// Should `style`, holding its own card, challenge the claim of `role` by the player to move?
export function chooseChallenge(style, s, role, random = Math.random) {
  if (style === "bluffer") return false;
  const me = 1 - s.turn;
  const after = structuredClone(s);
  gain(after, s.turn, role);
  if (after.coins[s.turn] >= GOAL && s.lives[me] > 1) return true; // the claim would end the game
  // With a copy of the role in hand the claim is less likely to be true.
  return random() < (s.hands[me] === role ? 0.5 : 0.2);
}
// Simulate whole games between two styles; returns how often style a wins.
export function simulate(a, b, games, random = Math.random) {
  let wins = 0;
  for (let g = 0; g < games; g++) {
    let s = newGame(random, g % 2);
    const style = [a, b];
    for (let t = 0; t < 200 && s.winner < 0; t++) {
      const act = chooseAction(style[s.turn], s, random);
      const ch = act !== "work" && chooseChallenge(style[1 - s.turn], s, +act.slice(5), random);
      s = playTurn(s, act, ch, random).state;
    }
    if (s.winner === 0) wins++;
  }
  return wins / games;
}

export const claimCards = {
  id: "claim-reduced",
  name: "Claim cards · is honesty exploitable?",
  source: "catalog/Coup/HonestPlayIsExploitable.toml",
  rules:
    "You each hold one hidden role card (Banker, Collector or Clerk). On your turn take 1 coin, or claim a role: Banker takes 3 coins, Collector takes 2 of the other player's. The other player may challenge: whoever was wrong loses a life. Every turn ends with a fresh card. First to 7 coins wins; lose both lives and you are out.",
  mount(view) {
    usePokerStyles();
    const random = rng(Date.now());
    let style = "honest",
      s,
      pending = null,
      log = [],
      sims = null;
    const tally = { honest: [0, 0], mixed: [0, 0] };
    const name = (pl) => (view.friend ? `Player ${pl + 1}` : pl === 0 ? "You" : "Computer");
    const verb = (pl, a, b) => (name(pl) === "You" ? a : b);
    function begin() {
      s = newGame(random, 0, view.setup?.ownRole);
      log = [];
      next();
    }
    function next() {
      pending = null;
      if (s.winner >= 0) return draw(null);
      if (!view.friend && s.turn === 1) {
        const act = chooseAction(style, s, random);
        if (act === "work") return turn(act, false);
        pending = act;
        return draw(0);
      }
      if (view.friend) curtain(view, name(s.turn), () => draw(s.turn));
      else draw(0);
    }
    function claim(act) {
      if (act === "work") return turn(act, false);
      if (!view.friend) return turn(act, chooseChallenge(style, s, +act.slice(5), random));
      pending = act;
      curtain(view, name(1 - s.turn), () => draw(1 - s.turn), `${name(s.turn)} claims ${ROLES[+act.slice(5)]}. Decide whether to challenge.`);
    }
    function turn(act, challenged) {
      const me = s.turn;
      const role = act === "work" ? -1 : +act.slice(5);
      const held = s.hands[me];
      const r = playTurn(s, act, challenged, random);
      s = r.state;
      const line =
        r.event === "work"
          ? `${name(me)} ${verb(me, "take", "takes")} 1 coin.`
          : r.event === "allowed"
            ? `${name(me)} ${verb(me, "claim", "claims")} ${ROLES[role]}; allowed.`
            : r.event === "caught-challenger"
              ? `${name(me)} ${verb(me, "claim", "claims")} ${ROLES[role]}; challenged, and it was true: the challenger loses a life.`
              : `${name(me)} ${verb(me, "claim", "claims")} ${ROLES[role]}; challenged, and it was a bluff (${ROLES[held]}): the claimant loses a life.`;
      log.unshift(line);
      if (s.winner >= 0 && !view.friend) tally[style][s.winner === 0 ? 0 : 1]++;
      next();
    }
    function draw(viewer) {
      view.board.replaceChildren();
      view.clearActions();
      const over = s.winner >= 0;
      if (!view.friend) {
        const row = el("div", "pk-row");
        const label = el("label", "pk-select", "Computer style ");
        const sel = el("select");
        for (const [k, v] of Object.entries(STYLES)) {
          const o = el("option", "", v);
          o.value = k;
          sel.append(o);
        }
        sel.value = style;
        sel.addEventListener("change", () => {
          style = sel.value;
          begin();
        });
        label.append(sel);
        row.append(label);
        view.board.append(row);
      }
      const seats = el("div", "pk-seats pk-two");
      for (const pl of [0, 1]) {
        const box = el("div", "pk-seat" + (!over && s.turn === pl ? " pk-active" : ""));
        const up = pl === viewer || over;
        box.append(
          el("strong", "", name(pl)),
          cardEl(up ? ROLES[s.hands[pl]] : null, "pk-wide", up ? "role card " + ROLES[s.hands[pl]] : "hidden role card"),
          el("small", "", `coins ${s.coins[pl]} / ${GOAL}`),
          el("small", "", `lives ${"♥".repeat(s.lives[pl])}${"♡".repeat(LIVES - s.lives[pl])}`),
        );
        seats.append(box);
      }
      const history = panel("Log", "pk-log");
      const ol = el("ol");
      for (const line of log.slice(0, 6)) ol.append(el("li", "", line));
      if (!log.length) ol.append(el("li", "", "No turns yet."));
      history.append(ol);
      view.board.append(seats, history);
      if (!view.friend) {
        const box = panel("Running tally", "pk-log");
        box.append(
          el("p", "", `You vs always honest: ${tally.honest[0]}–${tally.honest[1]} · you vs mixed: ${tally.mixed[0]}–${tally.mixed[1]}`),
          el("p", "", sims ? sims : "Simulate many games between computer styles to compare:"),
        );
        view.board.append(box);
        const b = view.button("Simulate 1000 games", () => {
          const sr = rng(Date.now());
          const vh = simulate("bluffer", "honest", 1000, sr);
          const hh = simulate("honest", "honest", 1000, sr);
          const vm = simulate("bluffer", "mixed", 1000, sr);
          sims = `Over 1000 games each: the bluffer beats always-honest ${pct(vh)} of the time and mixed ${pct(vm)}; honest vs honest comes out ${pct(hh)}–${pct(1 - hh)}.`;
          draw(viewer);
        }, box);
        b.className = "pk-inline";
      }
      view.describe(ROLES.map((r, i) => `${r}: ${ROLE_POWER[i]}`).join(" · ") + ". Deck: two of each.");
      if (over) {
        view.status(`${name(s.winner)} ${verb(s.winner, "win!", "wins!")}`);
        view.say(log[0] || "");
        return;
      }
      view.say(log[0] || `${name(s.turn)} ${verb(s.turn, "go", "goes")} first.`);
      if (pending) {
        const role = +pending.slice(5);
        view.status(view.friend ? `${name(viewer)}: challenge?` : "Challenge?");
        view.say(`${name(s.turn)} ${verb(s.turn, "claim", "claims")} ${ROLES[role]} (${ROLE_POWER[role]}).`);
        view.button("Challenge", () => turn(pending, true));
        view.button("Allow", () => turn(pending, false));
        return;
      }
      view.status(view.friend ? `${name(viewer)}: your turn` : "Your turn");
      view.button("Take 1 coin (safe)", () => claim("work"));
      view.button(`Claim Banker: take 3${s.hands[s.turn] === 0 ? "" : " (bluff)"}`, () => claim("claim0"));
      view.button(`Claim Collector: take ${Math.min(2, s.coins[1 - s.turn])}${s.hands[s.turn] === 1 ? "" : " (bluff)"}`, () => claim("claim1"));
    }
    begin();
    return {
      hint() {
        return (
          "Against the always-honest style every claim it makes is true, so never challenge it, and claim Banker on almost every turn whatever you hold: it challenges only now and then (about 1 claim in 5, more if it holds a Banker itself), so your bluffs mostly pay 3 coins. Don't bluff a game-winning claim, though: it always challenges those. " +
          "The Simulate button pits exactly that bluffing strategy against the honest bot, and it wins about 60% of games, but only about half its games against the mixed style, which bluffs too. " +
          "These bots and numbers are heuristic simulations of a small original game; the HonestPlayIsExploitable challenge asks for a proof in a reduced role-claiming card game."
        );
      },
    };
  },
};
