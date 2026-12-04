// The three-player one-life standoff of Games/Coup/ThreePlayer.lean, played over several rounds,
// with an optional mediator that draws a correlated equilibrium and whispers each player's part.
import { el, range, rng } from "./kit.mjs";
import { curtain, panel, pick, signed, usePokerStyles } from "./poker-common.mjs";

// Actions: 0 = attack left (player i+1), 1 = attack right (player i+2), 2 = hold fire.
export const target = (i, a) => (a === 2 ? -1 : (i + 1 + a) % 3);
export function survivors(acts) {
  const alive = [true, true, true];
  acts.forEach((a, i) => {
    if (a !== 2) alive[target(i, a)] = false;
  });
  return alive;
}
// standoffShare: sole survivor +4, two survivors +1 each (the dead player −2), 0 or 3 survivors 0.
export function payoffs(acts) {
  const alive = survivors(acts);
  const n = alive.filter(Boolean).length;
  if (n === 0 || n === 3) return [0, 0, 0];
  return alive.map((s) => (n === 1 ? (s ? 4 : -2) : s ? 1 : -2));
}
// A non-product correlated equilibrium: with probability 1/2 everyone attacks left, otherwise
// everyone attacks right. Each player then gets 0 (a symmetric 1/3 share).
export const MEDIATOR = [
  { acts: [0, 0, 0], weight: 1 / 2 },
  { acts: [1, 1, 1], weight: 1 / 2 },
];
export function recommend(random = Math.random) {
  return MEDIATOR[pick(MEDIATOR.map((m) => m.weight), random)].acts;
}
// Expected payoff of player i for action a when told `told` and everyone else obeys.
export function deviationValue(i, told, a) {
  let num = 0,
    den = 0;
  for (const m of MEDIATOR)
    if (m.acts[i] === told) {
      const acts = [...m.acts];
      acts[i] = a;
      num += m.weight * payoffs(acts)[i];
      den += m.weight;
    }
  return num / den;
}

// Heuristic bot without a mediator (kingmaker style): mostly shoot whoever leads the match.
export function botChoice(i, scores, random = Math.random) {
  const [l, r] = [target(i, 0), target(i, 1)];
  const lead = scores[l] === scores[r] ? (random() < 0.5 ? 0 : 1) : scores[l] > scores[r] ? 0 : 1;
  const x = random();
  return x < 0.6 ? lead : x < 0.85 ? 1 - lead : 2;
}

export const ROUNDS = 6;

export const standoff3 = {
  id: "standoff-3",
  name: "Three-way standoff · with a mediator",
  source: "Games/Coup/ThreePlayer.lean",
  rules:
    "Three players secretly choose to attack one of the others or hold fire; then everything happens at once. A sole survivor scores +4; with two survivors each gets +1 and the fallen −2; if nobody or everybody survives, all get 0. Highest total after 6 rounds wins.",
  mount(view) {
    usePokerStyles();
    const random = rng(Date.now());
    const scores = [0, 0, 0];
    let round = 0,
      mediator = true,
      told,
      chosen,
      last = null;
    const name = (i) => (view.friend ? `Player ${i + 1}` : i === 0 ? "You" : `Computer ${i}`);
    const actLabel = (i, a) => (a === 2 ? "Hold fire" : `Attack ${name(target(i, a))}`);
    function start() {
      if (round >= ROUNDS) return draw(null);
      told = round === 0 && view.setup?.recommendation !== undefined
        ? MEDIATOR.find(profile => profile.acts[0] === view.setup.recommendation).acts
        : recommend(random);
      chosen = [null, null, null];
      if (!view.friend) {
        for (const i of [1, 2]) chosen[i] = mediator ? told[i] : botChoice(i, scores, random);
        return draw(0);
      }
      ask(0);
    }
    function ask(i) {
      curtain(view, name(i), () => draw(i), mediator ? "The mediator will whisper your recommendation." : "Choose in secret.");
    }
    function choose(i, a) {
      chosen[i] = a;
      const nextI = chosen.indexOf(null);
      if (nextI >= 0) return ask(nextI);
      const pay = payoffs(chosen);
      pay.forEach((x, j) => (scores[j] += x));
      last = { acts: chosen, pay, alive: survivors(chosen), told, mediator };
      round++;
      draw(null);
    }
    function draw(viewer) {
      view.board.replaceChildren();
      view.clearActions();
      const row = el("div", "pk-row");
      const t = el("button", "pk-inline", `Mediator: ${mediator ? "on" : "off"}`);
      t.type = "button";
      t.setAttribute("aria-pressed", String(mediator));
      t.addEventListener("click", () => {
        mediator = !mediator;
        if (viewer != null) for (const i of [1, 2]) chosen[i] = mediator ? told[i] : botChoice(i, scores, random);
        draw(viewer);
      });
      // Switch only between rounds, or while choosing against the computer.
      t.disabled = round >= ROUNDS || (viewer != null && view.friend);
      row.append(t, el("small", "", mediator ? "Bots obey the mediator's secret recommendations." : "Bots play a heuristic: mostly shoot the leader."));
      view.board.append(row);
      const seats = el("div", "pk-seats pk-three");
      for (const i of range(3)) {
        const box = el("div", "pk-seat" + (viewer == null && last && !last.alive[i] ? " pk-out" : ""));
        box.append(el("strong", "", name(i)), el("small", "pk-chips", `score ${signed(scores[i])}`));
        if (last) box.append(el("small", "", `${viewer == null ? "" : "Last round: "}${actLabel(i, last.acts[i])}${last.mediator ? (last.acts[i] === last.told[i] ? " (as told)" : " (ignored the mediator)") : ""}`), el("small", "pk-delta", `${last.alive[i] ? "survived" : "eliminated"} · ${signed(last.pay[i])}`));
        seats.append(box);
      }
      view.board.append(seats);
      const info = panel(mediator ? "The mediator" : "Payoffs", "pk-log");
      if (mediator)
        info.append(
          el("p", "", "Each round the mediator flips a fair coin: heads, everyone is told to attack their left neighbour; tails, their right. You only hear your own part."),
          el("p", "", "Told “attack X”, you know the third player is aiming at you. Hold fire or switch target and you still fall, and you hand someone else the round (−2 instead of 0). Obeying is a best reply: a correlated equilibrium worth 0 to everyone."),
        );
      else info.append(el("p", "", "Sole survivor +4; two survivors +1 each and the fallen −2; nobody or everybody survives: 0 each. Holding fire is not safe: if both others hold, attacking would have paid +1."));
      view.board.append(info);
      view.describe(`Round ${Math.min(round + (viewer == null ? 0 : 1), ROUNDS)} of ${ROUNDS}.`);
      if (viewer == null) {
        if (last) view.say(`Last round: ${range(3).filter((i) => !last.alive[i]).map(name).join(", ") || "nobody"} fell.`);
        if (round === 0) {
          view.status("Ready?");
          view.say("Each player will choose in secret.");
          view.button("Start round 1", start);
          return;
        }
        if (round >= ROUNDS) {
          const best = Math.max(...scores);
          const top = range(3).filter((i) => scores[i] === best).map(name);
          view.status(top.length > 1 ? `Match over: ${top.join(" and ")} tie` : `Match over: ${top[0]} ${top[0] === "You" ? "win" : "wins"}`);
          return;
        }
        view.status("Round over");
        view.button("Next round", start);
        return;
      }
      view.status(view.friend ? `${name(viewer)}: choose in secret` : "Choose your action");
      if (mediator) view.say(`The mediator whispers to ${view.friend ? name(viewer) : "you"}: “${actLabel(viewer, told[viewer])}”.`);
      else view.say(last ? `Last round: ${range(3).filter((i) => !last.alive[i]).map(name).join(", ") || "nobody"} fell.` : "No mediator: you are on your own.");
      for (const a of [0, 1, 2]) view.button(actLabel(viewer, a), () => choose(viewer, a));
    }
    if (view.friend) draw(null);
    else start();
    return {
      hint() {
        return (
          "Mutual truce is not stable: if both others hold fire, attacking one of them leaves two survivors and earns you +1 instead of 0 (the Lean file proves all-hold is not a Nash equilibrium). " +
          "The mediator's coin flip between “all attack left” and “all attack right” is a correlated equilibrium: whoever deviates still falls and only crowns someone else (−2 instead of 0). It is not a product of independent mixes, since no two players ever attack in different directions; the ThreePlayerCorrelatedEq challenge asks for a kernel-checked equilibrium of this kind with 0 for everyone. " +
          "Without the mediator the bots are heuristic kingmakers: the trailing players gang up on the leader."
        );
      },
    };
  },
};
