// Three-player Kuhn poker, as in Games/KuhnPoker3/Rules.lean: a 4-card deck (J < Q < K < A),
// ante 1, one betting round with bet size 1 and no raises.
import { el, range, rng, shuffle } from "./kit.mjs";
import { cardEl, curtain, panel, signed, usePokerStyles } from "./poker-common.mjs";

export const RANKS = ["J", "Q", "K", "A"];
export const SEATS = 3;

// A history is a string over c (check), b (bet), f (fold), k (call).
// Before any bet, seats act 0, 1, 2; after a bet, the two other seats answer in turn.
export function toAct(h) {
  const bi = h.indexOf("b");
  if (bi < 0) return h.length < 3 ? h.length : -1;
  const answered = h.length - bi - 1;
  return answered < 2 ? (bi + 1 + answered) % 3 : -1;
}
export const legal = (h) => (toAct(h) < 0 ? [] : h.includes("b") ? ["f", "k"] : ["c", "b"]);
export const ACTION = { c: "check", b: "bet 1", f: "fold", k: "call 1" };

// Chips each seat put in, who is still in, and the net result of a finished hand.
export function stakes(h) {
  const put = [1, 1, 1],
    live = [true, true, true];
  const bi = h.indexOf("b");
  if (bi >= 0) {
    put[bi] = 2;
    for (let r = 0; r < h.length - bi - 1; r++) {
      const p = (bi + 1 + r) % 3;
      if (h[bi + 1 + r] === "k") put[p] = 2;
      else live[p] = false;
    }
  }
  return { put, live };
}
export function payoff(h, cards) {
  const { put, live } = stakes(h);
  let w = -1;
  for (let p = 0; p < 3; p++) if (live[p] && (w < 0 || cards[p] > cards[w])) w = p;
  const pot = put[0] + put[1] + put[2];
  return put.map((x, p) => (p === w ? pot - x : -x));
}
export const deals = () => {
  const out = [];
  for (const a of range(4)) for (const b of range(4)) for (const c of range(4)) if (a !== b && b !== c && a !== c) out.push([a, b, c]);
  return out;
};

// An exact behavioural Nash equilibrium, from the one-parameter-per-seat family of Szafron, Gibson
// and Sturtevant (2013); we found it with CFR, snapped it to fractions, and
// tests/room-poker.test.mjs checks by brute force that no seat gains by deviating.
// Key: seat:card:history → probability of the aggressive action (bet, or call). Missing keys are 0.
export const EQUILIBRIUM = {
  // Seat 1 never opens. It calls a bet with A, and with K half the time when seat 3 folded.
  "0:2:cbf": 1 / 2, "0:3:cbf": 1, "0:3:cbk": 1, "0:3:ccb": 1,
  // Seat 2 bluffs J 1/6 and Q 1/4 after a check, slow-plays A 1/6 of the time.
  "1:0:c": 1 / 6, "1:1:c": 1 / 4, "1:3:c": 5 / 6,
  "1:3:b": 1, "1:2:ccbf": 5 / 6, "1:3:ccbf": 1, "1:3:ccbk": 1,
  // Seat 3 bets Q half the time when checked to (a bluff against J), A always.
  "2:1:cc": 1 / 2, "2:3:cc": 1,
  "2:2:bf": 11 / 20, "2:3:bf": 1, "2:3:bk": 1, "2:3:cb": 1,
};
export const infoKey = (seat, card, h) => `${seat}:${card}:${h}`;
export const aggressive = (strategy, seat, card, h) => strategy[infoKey(seat, card, h)] ?? 0;
export function botAction(seat, card, h, random = Math.random, strategy = EQUILIBRIUM) {
  const [passive, aggro] = legal(h);
  return random() < aggressive(strategy, seat, card, h) ? aggro : passive;
}

// Exact expected payoffs (per hand) of a profile, averaging the 24 deals.
export function expected(strategy = EQUILIBRIUM) {
  const go = (h, d) => {
    const p = toAct(h);
    if (p < 0) return payoff(h, d);
    const s = aggressive(strategy, p, d[p], h);
    const [x, y] = legal(h).map((a) => go(h + a, d));
    return x.map((v, i) => (1 - s) * v + s * y[i]);
  };
  const all = deals();
  return all.map((d) => go("", d)).reduce((a, v) => a.map((x, i) => x + v[i] / all.length), [0, 0, 0]);
}

export const HANDS = 12;

export const kuhn3 = {
  id: "kuhn-3",
  name: "Three-player Kuhn poker · J Q K A",
  source: "Games/KuhnPoker3/Rules.lean",
  rules:
    "Three players ante 1 chip and each get one card from J, Q, K, A. Going round, each may check or bet 1; once someone bets, the others call 1 or fold. The highest card still in takes the pot; seats rotate each hand over 12 hands.",
  mount(view) {
    usePokerStyles();
    const random = rng(Date.now());
    const chips = [0, 0, 0]; // by player (0 = you / Player 1)
    let hand = 0,
      cards,
      h,
      log;
    // Player at a seat this hand: seats rotate so everyone plays every position.
    const firstSeat = view.setup?.seat ?? 0;
    const playerAt = (seat) => (seat + hand + 3 - firstSeat) % 3;
    const seatOf = (player) => (player + firstSeat + 3 - hand % 3) % 3;
    const name = (pl) => (view.friend ? `Player ${pl + 1}` : pl === 0 ? "You" : `Computer ${pl}`);
    const human = (pl) => view.friend || pl === 0;

    function deal() {
      const rank = hand === 0 ? view.setup?.privateRank : undefined;
      cards = shuffle(range(4).filter(c => c !== rank), random);
      if (rank !== undefined) cards.splice(firstSeat, 0, rank);
      cards = cards.slice(0, 3);
      h = "";
      log = [];
      advance();
    }
    function act(a) {
      record(toAct(h), a);
      advance();
    }
    function advance() {
      while (toAct(h) >= 0 && !human(playerAt(toAct(h)))) {
        const seat = toAct(h);
        record(seat, botAction(seat, cards[seat], h, random));
      }
      const seat = toAct(h);
      if (seat < 0) return finish();
      if (view.friend) curtain(view, name(playerAt(seat)), () => draw(playerAt(seat)));
      else draw(0);
    }
    function record(seat, a) {
      log.push(`${name(playerAt(seat))}: ${ACTION[a]}`);
      h += a;
    }
    function finish() {
      const pay = payoff(h, cards);
      range(3).forEach((s) => (chips[playerAt(s)] += pay[s]));
      hand++;
      draw(null, pay);
    }
    // viewer: player whose card is face up (null = showdown, all shown).
    function draw(viewer, pay) {
      view.board.replaceChildren();
      view.clearActions();
      const done = !!pay;
      const { put, live } = stakes(h);
      const table = el("div", "pk-seats pk-three");
      for (const seat of range(3)) {
        const pl = done ? (seat + hand - 1) % 3 : playerAt(seat);
        const box = el("div", "pk-seat" + (!live[seat] ? " pk-out" : "") + (!done && toAct(h) === seat ? " pk-active" : ""));
        const show = done ? live[seat] || pl === viewer : pl === viewer;
        box.append(
          el("strong", "", name(pl)),
          el("small", "", `Seat ${seat + 1}${seat === 0 ? " · acts first" : ""}`),
          cardEl(show || (done && !view.friend && pl === 0) ? RANKS[cards[seat]] : null),
          el("small", "", `in pot: ${put[seat]}${live[seat] ? "" : " · folded"}`),
          el("small", "pk-chips", `match: ${signed(chips[pl])} chips`),
        );
        if (done) box.append(el("small", "pk-delta", `this hand ${signed(pay[seat])}`));
        table.append(box);
      }
      const history = panel("This hand", "pk-log");
      const ol = el("ol");
      for (const line of log) ol.append(el("li", "", line));
      if (!log.length) ol.append(el("li", "", "No actions yet."));
      history.append(ol);
      view.board.append(table, history);
      view.describe(`Hand ${Math.min(hand + (done ? 0 : 1), HANDS)} of ${HANDS}. Pot ${put.reduce((a, b) => a + b, 0)}.`);
      if (done) {
        const winSeat = pay.findIndex((x) => x > 0);
        const winner = name((winSeat + hand - 1) % 3);
        view.say(`${winner} ${winner === "You" ? "win" : "wins"} the pot of ${put.reduce((a, b) => a + b, 0)}.`);
        if (hand >= HANDS) {
          const best = Math.max(...chips);
          const top = range(3).filter((p) => chips[p] === best).map(name);
          view.status(top.length > 1 ? `Match over: ${top.join(" and ")} tie` : `Match over: ${top[0]} ${top[0] === "You" ? "win" : "wins"}`);
          view.describe(`Final chips: ${range(3).map((p) => `${name(p)} ${signed(chips[p])}`).join(", ")}.`);
        } else {
          view.status("Hand over");
          view.button("Deal next hand", deal);
        }
        return;
      }
      view.status(view.friend ? `${name(viewer)}: your move` : "Your move");
      view.say(log.length ? log[log.length - 1] + "." : "Cards are dealt.");
      for (const a of legal(h)) view.button(ACTION[a][0].toUpperCase() + ACTION[a].slice(1), () => act(a));
    }
    deal();
    return {
      hint() {
        const seat = toAct(h);
        const own = seat >= 0 && !view.friend ? cards[seat] : null;
        const here =
          own != null && seat === seatOf(0)
            ? ` Right now (seat ${seat + 1}, holding ${RANKS[own]}) the equilibrium plays “${ACTION[legal(h)[1]]}” with probability ${+aggressive(EQUILIBRIUM, seat, own, h).toFixed(3)}.`
            : "";
        return (
          "The computer plays an exact Nash equilibrium (checked by brute force in the tests): seat 1 never opens; seat 2 bluff-bets J 1/6 and Q 1/4 of the time after a check; seat 3 bets Q half the time when checked to. Calls are mostly A-only; K calls a bet only after the other player folded (1/2, 5/6 or 11/20 of the time, depending on the seat). " +
          "Against it no single player can gain, so expect to lose a little in seat 1 (−1/32 chip per hand) and in seat 2 (−1/48), and win in seat 3 (+5/96). " +
          "Unlike two-player poker, three-player equilibria are not interchangeable: mixing strategies from two different equilibria can leave a player exploitable, which is what the NonInterchangeableNash challenge asks you to prove." +
          here
        );
      },
    };
  },
};
