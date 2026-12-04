// Small DOM helpers shared by the "Bluffs, counters and bombs" plug-ins (reactions-*.mjs).
import { el } from "./kit.mjs";

export const pct = (x) => (Number.isFinite(x) ? (100 * x).toFixed(1) + "%" : "—");

// A real <button> inside the board.
export function btn(parent, text, onClick, className = "", aria) {
  const b = el("button", className, text);
  b.type = "button";
  if (aria) b.setAttribute("aria-label", aria);
  b.addEventListener("click", onClick);
  parent.append(b);
  return b;
}

// "label  [−] value [+]" with accessible names; calls onChange(newValue).
export function stepper(parent, label, value, min, max, onChange) {
  const box = el("div", "rx-stepper");
  box.append(el("span", "rx-stepper-label", label));
  const minus = btn(box, "−", () => onChange(Math.max(min, value - 1)), "rx-step", `Decrease ${label}`);
  const out = el("output", "rx-stepper-value", String(value));
  out.setAttribute("aria-live", "polite");
  box.append(out);
  const plus = btn(box, "+", () => onChange(Math.min(max, value + 1)), "rx-step", `Increase ${label}`);
  minus.disabled = value <= min;
  plus.disabled = value >= max;
  parent.append(box);
  return box;
}

// A face-up or face-down card drawn with CSS only.
export function card(parent, text, className = "") {
  const c = el("div", "rx-card " + className, text);
  parent.append(c);
  return c;
}

// A labelled row of stat tiles: [[label, value], ...].
export function stats(parent, rows) {
  const box = el("dl", "rx-stats");
  for (const [k, v] of rows) {
    const item = el("div", "rx-stat");
    item.append(el("dt", "", k), el("dd", "", v));
    box.append(item);
  }
  parent.append(box);
  return box;
}

export const won = (name) => name + (name === "You" ? " win!" : " wins!");
