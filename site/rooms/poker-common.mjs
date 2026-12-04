// Shared helpers for the "Bluffing and betting" room games (poker-*.mjs).
import { el } from "./kit.mjs";

export const signed = (x) => (x > 0 ? "+" : x < 0 ? "−" : "") + Math.abs(+x.toFixed(3));
export const pct = (x) => Math.round(x * 100) + "%";

// Sample an index from a list of non-negative weights.
export function pick(weights, random = Math.random) {
  const total = weights.reduce((a, b) => a + b, 0);
  let r = random() * total;
  for (let i = 0; i < weights.length; i++) if ((r -= weights[i]) < 0) return i;
  return weights.length - 1;
}

// A playing card. face = text shown, or null for a face-down card.
export function cardEl(face, extra = "", label) {
  const c = el("span", "pk-card" + (face == null ? " pk-down" : "") + (extra ? " " + extra : ""), face == null ? "" : face);
  c.setAttribute("role", "img");
  c.setAttribute("aria-label", label || (face == null ? "face-down card" : "card " + face));
  return c;
}

// Pass-and-play privacy screen: hide everything until the named player is ready.
export function curtain(view, who, go, note = "Everyone else, please look away.") {
  view.board.replaceChildren();
  view.clearActions();
  const box = el("div", "pk-curtain");
  box.append(el("p", "pk-big", `Pass the device to ${who}.`), el("p", "", note));
  view.board.append(box);
  view.status(`${who}, take the device`);
  view.button(`I am ${who}: show my hand`, go);
}

// A small labelled panel used for scores and logs.
export function panel(title, cls = "") {
  const box = el("div", "pk-panel " + cls);
  if (title) box.append(el("h3", "pk-h", title));
  return box;
}

// All poker-*.mjs games share one stylesheet.
import { useStyles } from "./kit.mjs";
export const usePokerStyles = () => useStyles(import.meta.url, "poker.css");
