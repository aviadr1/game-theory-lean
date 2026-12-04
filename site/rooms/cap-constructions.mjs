// Check finite constructions for the higher-dimensional cap-set challenges.
import { el, range } from "./kit.mjs";
import { cap9, cap20, third } from "./boards-cap.mjs";

const vector = (point, dimension) => point.toString(3).padStart(dimension, "0");

export function checkConstruction(text, dimension) {
  const format = new RegExp(`^[012]{${dimension}}$`);
  const points = new Set();
  for (const word of text.trim().split(/\s+/).filter(Boolean)) {
    if (!format.test(word)) return { error: `Enter exactly ${dimension} digits (0, 1 or 2) per point.` };
    const point = parseInt(word, 3);
    if (points.has(point)) return { error: `Point ${word} appears twice.` };
    points.add(point);
  }
  // Each pair determines exactly one third point. Keep the witness if it is in the set.
  const list = [...points];
  const excluded = new Set(points);
  for (let i = 0; i < list.length; i++) {
    for (let j = 0; j < i; j++) {
      const c = third(list[i], list[j], dimension);
      if (points.has(c)) {
        const line = [list[j], list[i], c].map(p => vector(p, dimension));
        return { error: `Line found: ${line.join(" + ")} = 0 coordinate by coordinate modulo 3.` };
      }
      excluded.add(c);
    }
  }
  return { size: list.length, next: range(3 ** dimension).find(p => !excluded.has(p)) };
}

function construction(dimension, target, problem) {
  const base = dimension === 6 ? cap9 : cap20;
  const copies = dimension === 5 ? [0, 1] : cap9;
  const stride = 3 ** (dimension === 6 ? 3 : 4);
  const product = copies.flatMap(b => base.map(a => a + b * stride));
  return {
    id: `cap-${dimension}`, name: `Cap constructions · ${dimension} coordinates`, solo: true,
    source: `catalog/CapSet/${problem}.toml`,
    purpose: `Check candidate sets in all ${3 ** dimension} points of the space.`,
    rules: `Enter one ${dimension}-digit ternary vector per point. Three different points form a line when their coordinates sum to zero modulo three. Edit the starting construction or paste your own.`,
    mount(view) {
      const field = el("textarea");
      field.rows = 7;
      field.style.width = "100%";
      field.setAttribute("aria-label", "Candidate points");
      field.spellcheck = false;
      field.value = product.map(p => vector(p, dimension)).join(" ");
      view.board.append(field);
      function check() {
        const result = checkConstruction(field.value, dimension);
        view.status(result.error ? "Revise the construction" : `Verified cap of ${result.size} points`);
        view.describe(result.error ?? (result.size >= target
          ? `This construction reaches the target of ${target} points. It gives a lower bound.`
          : `Construction target: ${target}. ${result.next === undefined ? "Every outside point completes a line. Try exchanging points." : "An outside point can be added safely."}`));
        return result;
      }
      field.addEventListener("input", () => { view.status("Edited · check your points"); view.describe(""); });
      view.button("Check construction", check);
      check();
      return { hint() {
        const result = check();
        if (result.error) return result.error;
        return result.next === undefined ? "This cap is maximal under adding one point. Remove points before trying a different extension." : `Try adding ${vector(result.next, dimension)}. No two chosen points complete a line with it.`;
      } };
    },
  };
}

export const capConstructions = [
  construction(5, 45, "Dim5Exact"),
  construction(6, 112, "Dim6Exact"),
  construction(7, 288, "Dim7UpperBound"),
];
