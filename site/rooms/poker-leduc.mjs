// Leduc hold'em, as in Games/LeducPoker/Rules.lean: six cards (two each of J, Q, K), one private
// card each, one public board card, two betting rounds (bet 2 then 4, at most bet + raise).
import { el, rng, shuffle } from "./kit.mjs";
import { cardEl, curtain, panel, signed, usePokerStyles } from "./poker-common.mjs";

export const RANKS = ["J", "Q", "K"];
export const DECK = [0, 0, 1, 1, 2, 2];
export const BET = [2, 4];
export const ACTION = { c: "check", b: "bet", k: "call", r: "raise", f: "fold" };

// Seat 0 acts first in both rounds. Round histories (as in R1End): cc, bk, cbk, brk, cbrk end the
// round; any f ends the hand.
export function toAct(rh) {
  if (rh.endsWith("f") || ["cc", "bk", "cbk", "brk", "cbrk"].includes(rh)) return -1;
  return rh.length % 2;
}
export function legal(rh) {
  if (toAct(rh) < 0) return [];
  const bets = [...rh].filter((a) => a === "b" || a === "r").length;
  if (bets === 0) return ["c", "b"];
  return bets < 2 ? ["f", "k", "r"] : ["f", "k"];
}

// A hand state: cards [seat0, seat1, board], round 0/1, histories per round, chips put in.
export function newHand(cards) {
  return { cards, round: 0, hist: ["", ""], put: [1, 1], over: false, folder: -1 };
}
export function apply(s, a) {
  const n = structuredClone(s);
  const seat = toAct(n.hist[n.round]);
  const other = n.put[1 - seat];
  if (a === "b" || a === "r") n.put[seat] = other + BET[n.round];
  if (a === "k") n.put[seat] = other;
  n.hist[n.round] += a;
  if (a === "f") {
    n.over = true;
    n.folder = seat;
  } else if (toAct(n.hist[n.round]) < 0) {
    if (n.round === 0) n.round = 1;
    else n.over = true;
  }
  return n;
}
export const actor = (s) => (s.over ? -1 : toAct(s.hist[s.round]));
// Hand strength used at showdown: a pair with the board beats everything else.
export const score = (card, board) => (card === board ? 10 : 0) + card;
export function result(s) {
  if (s.folder >= 0) return s.folder === 0 ? [-s.put[0], s.put[0]] : [s.put[1], -s.put[1]];
  const [a, b, board] = s.cards;
  const d = Math.sign(score(a, board) - score(b, board));
  const v = d * s.put[0];
  return [v, 0 - v];
}

// Probability that `card` beats / ties a uniformly random unseen opponent card (board known or not).
export function odds(card, board = null) {
  const rest = [...DECK];
  rest.splice(rest.indexOf(card), 1);
  if (board != null) rest.splice(rest.indexOf(board), 1);
  let win = 0,
    tie = 0;
  for (const o of rest) {
    if (board == null) {
      win += o < card ? 1 : 0;
      tie += o === card ? 1 : 0;
    } else {
      const d = score(card, board) - score(o, board);
      win += d > 0 ? 1 : 0;
      tie += d === 0 ? 1 : 0;
    }
  }
  return { win: win / rest.length, tie: tie / rest.length };
}

// Heuristic bot: bets and raises with strong hands, calls with middling ones, bluffs a little.
// It is NOT an equilibrium strategy.
export function botAction(s, random = Math.random) {
  const seat = actor(s);
  const card = s.cards[seat];
  const { win, tie } = odds(card, s.round ? s.cards[2] : null);
  const eq = win + tie / 2;
  const opts = legal(s.hist[s.round]);
  const r = random();
  if (opts.includes("c")) {
    if (eq > 0.7 || r < 0.15) return "b";
    return "c";
  }
  if (opts.includes("r") && (eq > 0.8 || (eq > 0.5 && r < 0.25))) return "r";
  if (eq >= 0.4 || r < 0.2) return "k";
  return "f";
}

export const HANDS = 10;

export const leduc = {
  id: "leduc",
  name: "Leduc hold'em · six cards, two rounds",
  source: "Games/LeducPoker/Rules.lean",
  rules:
    "Both players ante 1 and get one card from J J Q Q K K. Bet or raise 2 chips in the first round; then a board card is turned up and bets are 4. At most a bet and a raise per round; a pair with the board wins, otherwise the higher card (equal cards split).",
  mount(view) {
    usePokerStyles();
    const random = rng(Date.now());
    const chips = [0, 0]; // by player
    let hand = 0,
      s,
      log,
      current = null; // player whose card is face up right now
    const playerAt = (seat) => (seat + hand) % 2;
    const seatOf = (pl) => (pl + hand) % 2;
    const name = (pl) => (view.friend ? `Player ${pl + 1}` : pl === 0 ? "You" : "Computer");
    const human = (pl) => view.friend || pl === 0;

    function deal() {
      if (hand === 0 && view.setup?.boardRank !== undefined) {
        const deck = [...DECK];
        for (const rank of [view.setup.privateRank, view.setup.boardRank]) deck.splice(deck.indexOf(rank), 1);
        s = newHand([view.setup.privateRank, shuffle(deck, random)[0], view.setup.boardRank]);
        s = apply(apply(s, "c"), "c");
        log = ["Both players checked. Board card: " + RANKS[s.cards[2]]];
      } else {
        s = newHand(shuffle(DECK, random).slice(0, 3));
        log = [];
      }
      advance();
    }
    function record(a) {
      const seat = actor(s);
      const round = s.round;
      s = apply(s, a);
      log.push(`${name(playerAt(seat))}: ${ACTION[a]}${a === "b" || a === "r" ? " " + BET[round] : ""}`);
      if (!s.over && s.round !== round) log.push(`Board card: ${RANKS[s.cards[2]]}`);
    }
    function advance() {
      while (actor(s) >= 0 && !human(playerAt(actor(s)))) record(botAction(s, random));
      if (actor(s) < 0) return finish();
      const pl = playerAt(actor(s));
      current = null;
      if (view.friend) curtain(view, name(pl), () => draw(pl));
      else draw(0);
    }
    function finish() {
      const pay = result(s);
      chips[playerAt(0)] += pay[0];
      chips[playerAt(1)] += pay[1];
      draw(null, pay);
    }
    function draw(viewer, pay) {
      view.board.replaceChildren();
      view.clearActions();
      const done = !!pay;
      const showdown = done && s.folder < 0;
      const row = el("div", "pk-seats pk-two");
      for (const seat of [0, 1]) {
        const pl = playerAt(seat);
        const up = pl === viewer || showdown || (done && !view.friend && pl === 0);
        const box = el("div", "pk-seat" + (s.folder === seat ? " pk-out" : "") + (!done && actor(s) === seat ? " pk-active" : ""));
        box.append(
          el("strong", "", name(pl)),
          el("small", "", seat === 0 ? "acts first this hand" : "acts second"),
          cardEl(up ? RANKS[s.cards[seat]] : null),
          el("small", "", `in pot: ${s.put[seat]}`),
          el("small", "pk-chips", `match: ${signed(chips[pl])}`),
        );
        if (done) box.append(el("small", "pk-delta", `this hand ${signed(pay[seat])}`));
        row.append(box);
      }
      const board = el("div", "pk-boardcard");
      board.append(el("small", "", "Board"), cardEl(s.round > 0 || showdown ? RANKS[s.cards[2]] : null, "", s.round > 0 || showdown ? "board card " + RANKS[s.cards[2]] : "board card, not yet turned"));
      const history = panel("This hand", "pk-log");
      const ol = el("ol");
      for (const line of log) ol.append(el("li", "", line));
      if (!log.length) ol.append(el("li", "", "No actions yet."));
      history.append(ol);
      view.board.append(row, board, history);
      view.describe(`Hand ${Math.min(hand + 1, HANDS)} of ${HANDS} · round ${s.round + 1} · pot ${s.put[0] + s.put[1]}.`);
      if (done) {
        const w = pay[0] > 0 ? 0 : pay[1] > 0 ? 1 : -1;
        view.say(w < 0 ? "Split pot." : `${name(playerAt(w))} ${name(playerAt(w)) === "You" ? "win" : "wins"} ${Math.abs(pay[0])} chip${Math.abs(pay[0]) === 1 ? "" : "s"}${s.folder >= 0 ? " (fold)" : ""}.`);
        current = null;
        hand++;
        if (hand >= HANDS) {
          const d = chips[0] - chips[1];
          view.status(d === 0 ? "Match over: a tie" : `Match over: ${name(d > 0 ? 0 : 1)} ${d > 0 && !view.friend ? "win" : "wins"}`);
          view.describe(`Final chips: ${name(0)} ${signed(chips[0])}, ${name(1)} ${signed(chips[1])}.`);
        } else {
          view.status("Hand over");
          view.button("Deal next hand", deal);
        }
        return;
      }
      view.status(view.friend ? `${name(viewer)}: your move` : "Your move");
      view.say(log.length ? log[log.length - 1] + "." : "Cards are dealt.");
      const bet = BET[s.round];
      const owe = s.put[1 - actor(s)] - s.put[actor(s)];
      const label = { c: "Check", b: `Bet ${bet}`, k: `Call ${owe}`, r: `Raise to ${s.put[1 - actor(s)] + bet}`, f: "Fold" };
      for (const a of legal(s.hist[s.round])) view.button(label[a], () => {
        record(a);
        advance();
      });
      current = viewer;
    }
    deal();
    return {
      hint() {
        const seat = actor(s);
        let here = "";
        if (seat >= 0 && current != null && playerAt(seat) === current) {
          const board = s.round ? s.cards[2] : null;
          const o = odds(s.cards[seat], board);
          here = ` Your ${RANKS[s.cards[seat]]} beats a random unseen card ${Math.round(o.win * 100)}% of the time and ties ${Math.round(o.tie * 100)}% (this ignores what the betting reveals).`;
          if (board != null && s.cards[seat] === board) here += " You have paired the board, and the only other copy is on the table: you cannot lose. Bet and raise.";
        }
        return (
          "The computer is a heuristic (hand-strength) player, not an equilibrium: it bets strong hands, calls middling ones and bluffs about 15% of the time. " +
          "A pair with the board is a lock because each rank has only two copies. The exact equilibrium is the open LeducPoker challenge; floating-point solvers put the first player's value at about −0.0856 chips per hand, so acting first is a slight disadvantage." +
          here
        );
      },
    };
  },
};
