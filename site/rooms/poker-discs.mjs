// Flowers and a skull: an original two-player disc-bluffing game built around the challenge's
// rule that whoever wins the bidding must turn over their own stack first.
import { el, rng, shuffle } from "./kit.mjs";
import { curtain, panel, usePokerStyles } from "./poker-common.mjs";

export const FLOWER = "flower";
export const SKULL = "skull";
export const WIN_POINTS = 2;

export function newGame(starter = 0) {
  return {
    owned: [{ flower: 3, skull: 1 }, { flower: 3, skull: 1 }],
    points: [0, 0],
    stacks: [[], []], // bottom → top
    phase: "place", // place (one disc each) → build → bid → (resolved) → next round
    turn: starter,
    starter,
    bid: 0,
    bidder: -1,
    winner: -1,
    reveal: null,
  };
}
const inHand = (s, p, kind) => s.owned[p][kind] - s.stacks[p].filter((d) => d === kind).length;
export const total = (s) => s.stacks[0].length + s.stacks[1].length;

export function legal(s) {
  if (s.winner >= 0 || s.reveal) return [];
  const p = s.turn;
  const places = [FLOWER, SKULL].filter((k) => inHand(s, p, k) > 0).map((disc) => ({ type: "place", disc }));
  if (s.phase === "place") return places;
  if (s.phase === "build") {
    const bids = [];
    for (let n = 1; n <= total(s); n++) bids.push({ type: "bid", n });
    return [...places, ...bids];
  }
  const raises = [];
  for (let n = s.bid + 1; n <= total(s); n++) raises.push({ type: "bid", n });
  return [...raises, { type: "pass" }];
}

// Turn the discs over: the challenger's whole own stack first (top to bottom), then the other
// stack from the top until `bid` flowers are showing. Stops at the first skull.
// flipped lists [whose, index] pairs, whose = 0 for the own stack and 1 for the other.
export function resolveChallenge(own, other, bid) {
  const flipped = [];
  let flowers = 0;
  for (let i = own.length - 1; i >= 0; i--) {
    flipped.push([0, i]);
    if (own[i] === SKULL) return { success: false, flipped };
    flowers++;
  }
  for (let i = other.length - 1; i >= 0 && flowers < bid; i--) {
    flipped.push([1, i]);
    if (other[i] === SKULL) return { success: false, flipped };
    flowers++;
  }
  return { success: flowers >= bid, flipped };
}

function challenge(s, random) {
  const c = s.bidder;
  const r = resolveChallenge(s.stacks[c], s.stacks[1 - c], s.bid);
  const flipped = r.flipped.map(([w, i]) => [w === 0 ? c : 1 - c, i]);
  s.reveal = { challenger: c, bid: s.bid, success: r.success, flipped, lost: null };
  if (r.success) {
    s.points[c]++;
    if (s.points[c] >= WIN_POINTS) s.winner = c;
  } else {
    // The challenger loses one of their discs at random.
    const discs = [...Array(s.owned[c].flower).fill(FLOWER), ...Array(s.owned[c].skull).fill(SKULL)];
    const lost = discs[Math.floor(random() * discs.length)];
    s.owned[c][lost]--;
    s.reveal.lost = lost;
    if (s.owned[c].flower + s.owned[c].skull === 0) s.winner = 1 - c;
  }
  s.starter = c;
}

export function apply(s0, m, random = Math.random) {
  const s = structuredClone(s0);
  const p = s.turn;
  if (m.type === "place") {
    s.stacks[p].push(m.disc);
    if (s.phase === "place" && s.stacks[1 - p].length > 0) s.phase = "build";
    s.turn = 1 - p;
  } else if (m.type === "bid") {
    s.phase = "bid";
    s.bid = m.n;
    s.bidder = p;
    s.turn = 1 - p;
    if (m.n === total(s)) challenge(s, random);
  } else challenge(s, random); // pass
  return s;
}
export function nextRound(s0) {
  const s = structuredClone(s0);
  return { ...s, stacks: [[], []], phase: "place", turn: s.starter, bid: 0, bidder: -1, reveal: null };
}

// Heuristic computer player (not optimal): it bids what its own skull-free stack guarantees,
// bluffs a low opening bid when its skull is down, and rarely stretches beyond its own stack.
export function botMove(s, random = Math.random) {
  const p = s.turn;
  const mine = s.stacks[p];
  const skullDown = mine.includes(SKULL);
  const opts = legal(s);
  const place = (prefer) => opts.find((m) => m.type === "place" && m.disc === prefer) || opts.find((m) => m.type === "place");
  if (s.phase === "place") return place(random() < 0.3 ? SKULL : FLOWER);
  if (s.phase === "build") {
    const canPlace = opts.some((m) => m.type === "place");
    if (skullDown) return canPlace && random() < 0.5 ? place(FLOWER) : { type: "bid", n: 1 };
    if (canPlace && (mine.length < 2 || random() < 0.4)) return place(random() < 0.25 ? SKULL : FLOWER);
    return { type: "bid", n: Math.max(1, mine.length) };
  }
  if (skullDown) return { type: "pass" };
  if (s.bid + 1 <= mine.length) return { type: "bid", n: mine.length };
  if (s.bid + 1 <= mine.length + 1 && s.bid + 1 <= total(s) && random() < 0.35) return { type: "bid", n: s.bid + 1 };
  return { type: "pass" };
}

const ICON = { flower: "✿", skull: "☠" };

export const skullBid = {
  id: "skull-bid",
  name: "Flowers and a skull · bid and reveal",
  source: "catalog/Skull/OwnStackFirst.toml",
  rules:
    "Each player owns three flower discs and one skull. Both place a disc face down, then take turns adding a disc or bidding how many flowers can be turned over; the other raises or passes. The top bidder turns over their own stack first, then the other's from the top: all flowers scores a point (two wins), a skull costs them a disc.",
  mount(view) {
    usePokerStyles();
    const random = rng(Date.now());
    let s = newGame(0);
    if (view.setup?.ownStack) {
      const hidden = shuffle([FLOWER, FLOWER, FLOWER, SKULL], random);
      for (const disc of view.setup.ownStack) {
        s = apply(s, { type: "place", disc }, random);
        s = apply(s, { type: "place", disc: hidden.pop() }, random);
      }
    }
    let current = null;
    const name = (p) => (view.friend ? `Player ${p + 1}` : p === 0 ? "You" : "Computer");
    const verb = (p, a, b) => (name(p) === "You" ? a : b);
    let log = [];
    function describe(p, m) {
      if (m.type === "place") return `${name(p)} ${verb(p, "add", "adds")} a disc.`;
      if (m.type === "bid") return `${name(p)} ${verb(p, "bid", "bids")} ${m.n}.`;
      return `${name(p)} ${verb(p, "pass", "passes")}.`;
    }
    function play(m) {
      log.unshift(describe(s.turn, m));
      s = apply(s, m, random);
      advance();
    }
    function advance() {
      while (!view.friend && s.turn === 1 && !s.reveal && s.winner < 0) {
        const m = botMove(s, random);
        log.unshift(describe(1, m));
        s = apply(s, m, random);
      }
      current = null;
      if (s.reveal || s.winner >= 0) return draw(null);
      if (view.friend) curtain(view, name(s.turn), () => draw(s.turn));
      else draw(0);
    }
    function mat(p, viewer) {
      const box = el("div", "pk-seat" + (!s.reveal && s.turn === p ? " pk-active" : ""));
      const o = s.owned[p];
      box.append(el("strong", "", name(p)), el("small", "", `points ${s.points[p]} / ${WIN_POINTS} · discs ${o.flower + o.skull}`));
      const stack = el("div", "pk-stack");
      const flippedHere = new Set(s.reveal ? s.reveal.flipped.filter(([w]) => w === p).map(([, i]) => i) : []);
      s.stacks[p].forEach((d, i) => {
        const shown = flippedHere.has(i);
        const mine = p === viewer || !!s.reveal;
        const disc = el("span", "pk-disc" + (shown ? " pk-flipped pk-" + d : mine ? " pk-peek pk-" + d : ""), shown || mine ? ICON[d] : "");
        disc.setAttribute("role", "img");
        disc.setAttribute("aria-label", shown ? `${d}, turned over` : mine ? `${d}, face down` : "face-down disc");
        stack.append(disc);
      });
      if (!s.stacks[p].length) stack.append(el("small", "", "no discs placed"));
      box.append(stack);
      if (p === viewer) box.append(el("small", "", `in hand: ${ICON.flower}×${inHand(s, p, FLOWER)} ${ICON.skull}×${inHand(s, p, SKULL)}`));
      return box;
    }
    function draw(viewer) {
      current = viewer;
      view.board.replaceChildren();
      view.clearActions();
      const seats = el("div", "pk-seats pk-two");
      seats.append(mat(0, viewer), mat(1, viewer));
      const info = panel("Table", "pk-log");
      info.append(el("p", "", `Discs on the table: ${total(s)}. ${s.bid ? `High bid: ${s.bid} by ${name(s.bidder)}.` : "No bid yet."}`));
      const ol = el("ol");
      for (const line of log.slice(0, 5)) ol.append(el("li", "", line));
      info.append(ol);
      view.board.append(seats, info);
      view.describe("Stacks are shown bottom to top; the right-most disc is the top.");
      if (s.reveal) {
        const r = s.reveal;
        const c = r.challenger;
        const seq = r.flipped.map(([w, i]) => ICON[s.stacks[w][i]]).join(" ");
        view.say(
          r.success
            ? `${name(c)} turned over ${seq} and made the bid of ${r.bid}: a point.`
            : `${name(c)} turned over ${seq}: a skull! ${name(c)} ${verb(c, "lose", "loses")} a disc${view.friend || c === 0 ? ` (a ${r.lost})` : ""}.`,
        );
        if (s.winner >= 0) {
          view.status(`${name(s.winner)} ${verb(s.winner, "win!", "wins!")}`);
          return;
        }
        view.status(r.success ? "Bid made" : "Bid failed");
        view.button("Next round", () => {
          s = nextRound(s);
          log = [];
          advance();
        });
        return;
      }
      view.status(view.friend ? `${name(viewer)}: your move` : "Your move");
      view.say(log[0] || (s.phase === "place" ? "Place your first disc face down." : ""));
      for (const m of legal(s)) {
        const label = m.type === "place" ? `Place a ${m.disc} ${ICON[m.disc]}` : m.type === "pass" ? "Pass" : `${s.phase === "bid" ? "Raise to" : "Bid"} ${m.n}`;
        view.button(label, () => play(m));
      }
    }
    advance();
    return {
      hint() {
        let here = "";
        if (current != null && !s.reveal && s.winner < 0) {
          const mine = s.stacks[current];
          if (mine.length && !mine.includes(SKULL)) here = ` Your stack is all flowers, so any bid up to ${mine.length} is a sure point.`;
          else if (mine.includes(SKULL)) here = " Your skull is in your own stack, so if you end up turning over, you lose a disc: let the other player win the bidding.";
        }
        return (
          "Because the top bidder turns over their own stack first, two lines are forced: with no skull in your own stack and a bid no larger than your own stack, you score for sure; with your skull in your own stack, any challenge you make fails. " +
          "So a skull at home is a trap for an opponent who outbids you, and a bid above your own stack is a bet on the other player's top discs. The computer bids heuristically (safe bids plus a little bluffing); optimal bidding thresholds are the open part of the OwnStackFirst challenge." +
          here
        );
      },
    };
  },
};
