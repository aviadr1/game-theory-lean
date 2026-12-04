// Cap set puzzles in F_3^3 (27 cards) and F_3^4 (81 cards).
// Card c has attributes digits(c) in base 3: count, shape, colour, and (in F_3^4) fill.
import { el, range, redraw } from "./boards-kit.mjs";
import { useStyles } from "./kit.mjs";

export const digits = (c, dim) => range(dim).map((k) => Math.floor(c / 3 ** k) % 3);
export const card = (ds) => ds.reduce((sum, d, k) => sum + (((d % 3) + 3) % 3) * 3 ** k, 0);
// The unique third card on the line through a and b: each attribute sums to 0 mod 3
// (all the same, or all different).
export const third = (a, b, dim) => card(digits(a, dim).map((x, k) => 6 - x - digits(b, dim)[k]));
export const isLine = (a, b, c, dim) => a !== b && third(a, b, dim) === c;

// The pair of chosen cards that completes a line with `c`, or null.
export function lineWith(chosen, c, dim) {
  for (let i = 0; i < chosen.length; i++)
    for (let j = i + 1; j < chosen.length; j++) if (third(chosen[i], chosen[j], dim) === c) return [chosen[i], chosen[j]];
  return null;
}
export function blocked(chosen, dim) {
  const out = new Set();
  for (let i = 0; i < chosen.length; i++) for (let j = i + 1; j < chosen.length; j++) out.add(third(chosen[i], chosen[j], dim));
  return out;
}
export const isCap = (list, dim) =>
  new Set(list).size === list.length && list.every((c, i) => !lineWith(list.slice(0, i), c, dim));

// A 9-cap in F_3^3: colour = count² + shape² (mod 3). Along any line that is not vertical the
// right side is a non-degenerate quadratic, so no three of these points are collinear.
export const cap9 = range(27).filter((c) => {
  const [x, y, z] = digits(c, 3);
  return z === (x * x + y * y) % 3;
});
// The 20-cap of Games/CapSet/Rules.lean (cap4_20): coordinates (a, b, c, d) → digits.
export const cap20 = [
  ...range(9).map((i) => card([0, i % 3, Math.floor(i / 3), (i % 3) ** 2 + Math.floor(i / 3) ** 2])),
  ...range(9).map((i) => card([1, i % 3, Math.floor(i / 3), 2 * ((i % 3) ** 2 + Math.floor(i / 3) ** 2) + 1])),
  card([2, 0, 0, 0]),
  card([2, 0, 0, 1]),
];

// Depth-first search for a cap of size `target` containing `chosen`. Returns the cap, null if
// none exists, or undefined if the time budget (ms) ran out first.
export function complete(chosen, dim, target, ms = 250) {
  const n = 3 ** dim,
    end = Date.now() + ms,
    ban = new Uint8Array(n),
    list = [...chosen];
  for (const c of blocked(chosen, dim)) ban[c]++;
  for (const c of chosen) ban[c]++;
  let out = false;
  function go(from) {
    if (list.length === target) return true;
    if (Date.now() > end) return (out = true), false;
    const free = [];
    for (let c = from; c < n; c++) if (!ban[c]) free.push(c);
    if (list.length + free.length < target) return false;
    for (const c of free) {
      const added = list.map((d) => third(c, d, dim));
      for (const x of added) ban[x]++;
      ban[c]++;
      list.push(c);
      if (go(c + 1)) return true;
      list.pop();
      ban[c]--;
      for (const x of added) ban[x]--;
      if (out) return false;
    }
    return false;
  }
  if (go(0)) return list;
  return out ? undefined : null;
}

// Images of a known cap under translations, coordinate permutations and sign changes
// (all affine maps, so they are caps too). Returns the first image containing `chosen`.
export function fitCopy(base, chosen, dim) {
  const perms = (xs) => (xs.length < 2 ? [xs] : xs.flatMap((x, i) => perms(xs.filter((_, j) => j !== i)).map((p) => [x, ...p])));
  const pts = base.map((c) => digits(c, dim)),
    want = chosen.map((c) => digits(c, dim));
  for (const p of perms(range(dim)))
    for (let signs = 0; signs < 2 ** dim; signs++) {
      const map = (v) => p.map((k, i) => (signs >> i) & 1 ? 3 - v[k] : v[k]);
      const image = pts.map(map);
      const set = new Set(image.map(card));
      // Translate so that the first chosen card lands on each image point in turn.
      for (const anchor of want.length ? image : [image[0]]) {
        const shift = want.length ? anchor.map((x, i) => x - want[0][i]) : range(dim).map(() => 0);
        if (want.every((v) => set.has(card(v.map((x, i) => x + shift[i])))))
          return [...set].map((c) => card(digits(c, dim).map((x, i) => x - shift[i])));
      }
    }
  return null;
}

const shapes = ["circle", "triangle", "square"];
const colours = ["coral", "teal", "violet"];
const hues = ["#e4572e", "#178f84", "#7b4fb5"];
const fills = ["solid", "striped", "open"];
export function cardName(c, dim) {
  const [n, s, col, f] = digits(c, dim);
  return `${n + 1} ${colours[col]}${dim > 3 ? " " + fills[f] : ""} ${shapes[s]}${n ? "s" : ""}`;
}

const NS = "http://www.w3.org/2000/svg";
const svg = (tag, attrs) => {
  const node = document.createElementNS(NS, tag);
  for (const [k, v] of Object.entries(attrs)) node.setAttribute(k, v);
  return node;
};
function art(c, dim) {
  const [n, s, col, f = 0] = digits(c, dim);
  const root = svg("svg", { viewBox: "0 0 40 56", "aria-hidden": "true", focusable: "false" });
  const paint = { stroke: hues[col], "stroke-width": 2.2, fill: f === 0 ? hues[col] : f === 1 ? `url(#bd-hatch-${col})` : "none" };
  range(n + 1).forEach((k) => {
    const cy = 28 + (k - n / 2) * 15;
    const shape =
      s === 0
        ? svg("circle", { cx: 20, cy, r: 6, ...paint })
        : s === 1
          ? svg("polygon", { points: `20,${cy - 6.5} 27,${cy + 5.5} 13,${cy + 5.5}`, ...paint })
          : svg("rect", { x: 14, y: cy - 6, width: 12, height: 12, ...paint });
    root.append(shape);
  });
  return root;
}
function hatches() {
  const root = svg("svg", { width: 0, height: 0, "aria-hidden": "true", class: "bd-defs" });
  const defs = svg("defs", {});
  hues.forEach((h, i) => {
    const p = svg("pattern", { id: `bd-hatch-${i}`, width: 3, height: 3, patternUnits: "userSpaceOnUse" });
    p.append(svg("rect", { width: 3, height: 1.3, fill: h }));
    defs.append(p);
  });
  root.append(defs);
  return root;
}

function capGame(id, dim, target, source, extra) {
  const n = 3 ** dim;
  return {
    id,
    name: `Cap set · ${n} cards, find ${target}`,
    source,
    solo: true,
    rules:
      `Pick ${target} cards with no line among them. Three cards form a line when, for every attribute (count, shape, colour${dim > 3 ? ", fill" : ""}), they are all the same or all different. A card that would complete a line is rejected; tap a chosen card to put it back.`,
    mount(view) {
      useStyles(import.meta.url, "boards.css");
      let chosen = [],
        flash = [],
        showBlocked = false;
      function draw() {
        redraw(view, () => {
          const ban = blocked(chosen, dim);
          view.board.append(hatches());
          const deck = el("div", "bd-cards bd-cards-" + dim);
          deck.setAttribute("role", "group");
          deck.setAttribute("aria-label", "Cards");
          range(n).forEach((c) => {
            const b = el("button", "bd-card bd-cell");
            b.type = "button";
            b.dataset.cell = c;
            const on = chosen.includes(c);
            if (on) b.classList.add("bd-on");
            if (flash.includes(c)) b.classList.add("bd-flash");
            if (showBlocked && !on && ban.has(c)) b.classList.add("bd-ban");
            b.setAttribute("aria-pressed", String(on));
            b.setAttribute("aria-label", cardName(c, dim) + (showBlocked && !on && ban.has(c) ? ", would complete a line" : ""));
            b.append(art(c, dim));
            b.addEventListener("click", () => pick(c));
            deck.append(b);
          });
          view.board.append(deck);
          view.button(showBlocked ? "Hide blocked cards" : "Show blocked cards", () => {
            showBlocked = !showBlocked;
            draw();
          });
          if (chosen.length)
            view.button("Clear all", () => {
              chosen = [];
              flash = [];
              view.say("Cleared.");
              draw();
            });
          const open = range(n).filter((c) => !chosen.includes(c) && !ban.has(c)).length;
          view.status(
            chosen.length >= target
              ? `Cap of ${chosen.length} found!`
              : !open
                ? `Stuck at ${chosen.length}`
                : `${chosen.length} of ${target} cards`,
          );
          view.describe(
            `${chosen.length} chosen · ${open} cards still safe to add.` +
              (chosen.length >= target
                ? ` No ${target + 1}th card fits: ${extra}`
                : !open
                  ? " Every remaining card completes a line. Put a card back to continue."
                  : ""),
          );
        });
      }
      function pick(c) {
        flash = [];
        if (chosen.includes(c)) {
          chosen = chosen.filter((d) => d !== c);
          view.say(`Put back ${cardName(c, dim)}.`);
        } else {
          const pair = lineWith(chosen, c, dim);
          if (pair) {
            flash = [...pair, c];
            view.say(`Rejected: ${cardName(c, dim)} completes a line with ${cardName(pair[0], dim)} and ${cardName(pair[1], dim)}.`);
          } else {
            chosen = [...chosen, c];
            view.say(`Added ${cardName(c, dim)}.`);
          }
        }
        draw();
      }
      draw();
      return {
        hint() {
          const found = fitCopy(dim === 3 ? cap9 : cap20, chosen, dim) || complete(chosen, dim, target, dim === 3 ? 1500 : 250);
          const next = found?.find((c) => !chosen.includes(c));
          const base =
            dim === 3
              ? "A known 9-card answer: colour ≡ count² + shape² (mod 3) (coordinates 0, 1, 2). Every 10 cards contain a line (Bose 1947); the challenge is to prove that in Lean. "
              : "A known 20-card answer (cap4_20 in Games/CapSet/Rules.lean), numbering shapes circle/triangle/square, colours coral/teal/violet and fills solid/striped/open as 0, 1, 2: the 9 one-symbol cards with fill ≡ shape² + colour², the 9 two-symbol cards with fill ≡ 2(shape² + colour²) + 1, and the solid and the striped card with three coral circles. Pellegrino (1970) showed 21 is impossible. In larger decks the maxima are 45 (F_3^5) and 112 (F_3^6); for F_3^7 only 236 ≤ r ≤ 288 is known, and the challenge asks for ≤ 287. ";
          if (chosen.length >= target) return base + "You have reached the maximum.";
          if (next !== undefined) return `Try ${cardName(next, dim)}: a search found a ${target}-cap containing your cards. ` + base;
          if (found === null) return `Your ${chosen.length} cards are not part of any ${target}-cap (exhaustive search). Put some back. ` + base;
          return `The quick search could not decide whether your cards extend to ${target}. ` + base;
        },
      };
    },
  };
}

export const cap3 = capGame(
  "cap-3",
  3,
  9,
  "catalog/CapSet/Dim3Exact.toml",
  "the maximum cap in F_3^3 has 9 cards.",
);
export const cap4 = capGame(
  "cap-4",
  4,
  20,
  "catalog/CapSet/Dim4Exact.toml",
  "the maximum cap in F_3^4 has 20 cards.",
);
