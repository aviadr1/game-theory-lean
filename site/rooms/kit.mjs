// Shared helpers for game-room plug-ins (site/rooms/*.mjs).
//
// A plug-in game is an object { id, name, source, rules, solo?, mount(view) }.
// mount(view) draws the game into view.board, adds buttons with view.button(),
// and reports progress with view.status() / view.say() / view.describe().
// It may return { hint() → string } to fill the "Reveal strategy hint" box.
// `purpose` is the one-line learning objective shown under the game name.
// view.friend is true when the player chose "Friend on this device".
// Keep the rules, bots and scoring in plain functions so tests/room-*.test.mjs can
// check them in Node without a DOM; mount() should only wire them to the page.

export const range = (n) => Array.from({ length: n }, (_, i) => i);

export function el(tag, className, text) {
  const node = document.createElement(tag);
  if (className) node.className = className;
  if (text !== undefined) node.textContent = text;
  return node;
}

// Load a stylesheet that sits next to the plug-in, keeping the release version
// (?v=<sha>) that the Pages build adds to module URLs.
const loaded = new Set();
export function useStyles(moduleUrl, file) {
  const href = new URL(file, moduleUrl);
  href.search = new URL(moduleUrl).search;
  if (loaded.has(href.href)) return;
  loaded.add(href.href);
  const link = el("link");
  link.rel = "stylesheet";
  link.href = href.href;
  document.head.append(link);
}

// Deterministic randomness for tests: rng(seed) returns a function like Math.random.
export function rng(seed = Date.now()) {
  let s = seed >>> 0 || 1;
  return () => {
    s ^= s << 13;
    s ^= s >>> 17;
    s ^= s << 5;
    return (s >>> 0) / 4294967296;
  };
}

export function shuffle(list, random = Math.random) {
  const out = [...list];
  for (let i = out.length - 1; i > 0; i--) {
    const j = Math.floor(random() * (i + 1));
    [out[i], out[j]] = [out[j], out[i]];
  }
  return out;
}
