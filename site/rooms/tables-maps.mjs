// Maps and drawings: tile placement with feature merges, route cutting on a small
// map (max-flow = min-cut), and freehand Sprouts. Rules are pure functions; mount()
// only wires them to the page.
import { el, range, rng, shuffle, useStyles } from "./kit.mjs";

const SVG = "http://www.w3.org/2000/svg";
function svg(tag, attrs = {}, text) {
  const node = document.createElementNS(SVG, tag);
  for (const [k, v] of Object.entries(attrs)) node.setAttribute(k, v);
  if (text !== undefined) node.textContent = text;
  return node;
}
const seatName = (view, p) => (view.friend ? `Player ${p + 1}` : p === 0 ? "You" : "Computer");
const winLine = (name) => name + (name === "You" ? " win!" : " wins!");
// Lexicographic "a > b" for equal-length number arrays.
const greater = (a, b) => {
  for (let k = 0; k < a.length; k++) if (a[k] !== b[k]) return a[k] > b[k];
  return false;
};

// ───────────────────────── tile-farms ─────────────────────────
// A tile has four edges [north, east, south, west], each a road "R", field "F" or
// town "T". Edges of the same kind on one tile belong to one feature; touching edges
// of neighbouring tiles must match and join their features.
export const TILE_KINDS = ["TFFF", "TRRF", "FRFR", "FRRF", "TTFF", "TFTF", "RRRF", "TRFR", "FFRR", "TTTF"];
export const SIZE = 5;
export const MARKERS = 4;
export const FEATURE = { R: "road", F: "field", T: "town" };
const DR = [-1, 0, 1, 0],
  DC = [0, 1, 0, -1];

// Rotate a tile k quarter turns clockwise.
export const rotate = (tile, k) => range(4).map((i) => tile[(i - k + 16) % 4]).join("");

export function newTiles(random = Math.random) {
  const deck = shuffle(range(18).map((i) => TILE_KINDS[i % TILE_KINDS.length]), random);
  const board = Array(SIZE * SIZE).fill(null);
  board[12] = "TRFR";
  return { board, deck, markers: [], left: [MARKERS, MARKERS], turn: 0 };
}

export function fits(board, cell, tile) {
  if (board[cell]) return false;
  const r = Math.floor(cell / SIZE),
    c = cell % SIZE;
  let touches = false;
  for (let d = 0; d < 4; d++) {
    const rr = r + DR[d],
      cc = c + DC[d];
    if (rr < 0 || cc < 0 || rr >= SIZE || cc >= SIZE) continue;
    const other = board[rr * SIZE + cc];
    if (!other) continue;
    touches = true;
    if (other[(d + 2) % 4] !== tile[d]) return false;
  }
  return touches;
}

// Every legal placement {cell, rot} of tile on board.
export const placements = (board, tile) =>
  range(SIZE * SIZE).flatMap((cell) => range(4).filter((rot) => fits(board, cell, rotate(tile, rot))).map((rot) => ({ cell, rot })));

// Union-find over edge nodes cell*4+side: returns find(node), a canonical feature id.
export function features(board) {
  const parent = range(SIZE * SIZE * 4);
  const find = (x) => (parent[x] === x ? x : (parent[x] = find(parent[x])));
  const join = (a, b) => (parent[find(a)] = find(b));
  board.forEach((tile, cell) => {
    if (!tile) return;
    for (let a = 0; a < 4; a++) for (let b = a + 1; b < 4; b++) if (tile[a] === tile[b]) join(cell * 4 + a, cell * 4 + b);
    const r = Math.floor(cell / SIZE),
      c = cell % SIZE;
    if (c + 1 < SIZE && board[cell + 1]) join(cell * 4 + 1, (cell + 1) * 4 + 3);
    if (r + 1 < SIZE && board[cell + SIZE]) join(cell * 4 + 2, (cell + SIZE) * 4 + 0);
  });
  return find;
}

// Sides of the tile at `cell` where `player` may put a marker: one per feature, unclaimed only.
export function markerOptions(state, cell, player) {
  if (state.left[player] === 0) return [];
  const find = features(state.board);
  const claimed = new Set(state.markers.map((m) => find(m.cell * 4 + m.side)));
  const seen = new Set();
  return range(4).filter((side) => {
    const f = find(cell * 4 + side);
    if (claimed.has(f) || seen.has(f)) return false;
    seen.add(f);
    return true;
  });
}

// Place the top tile (already rotated) at cell, and a marker on `side` (null = none).
export function placeTile(state, cell, tile, side) {
  if (!fits(state.board, cell, tile)) throw new Error("illegal placement");
  const board = [...state.board];
  board[cell] = tile;
  const next = { ...state, board, deck: state.deck.slice(1), markers: [...state.markers], left: [...state.left] };
  if (side !== null && side !== undefined) {
    if (!markerOptions(next, cell, state.turn).includes(side)) throw new Error("illegal marker");
    next.markers.push({ cell, side, player: state.turn });
    next.left[state.turn]--;
  }
  next.turn = 1 - state.turn;
  return next;
}

// Discard drawn tiles that fit nowhere, so the top tile is always playable.
export function settle(state) {
  let s = state;
  const discarded = [];
  while (s.deck.length && !placements(s.board, s.deck[0]).length) {
    discarded.push(s.deck[0]);
    s = { ...s, deck: s.deck.slice(1) };
  }
  return { state: s, discarded };
}

// Feature summaries: kind, tiles, markers per player.
export function summary(board, markers) {
  const find = features(board);
  const map = new Map();
  board.forEach((tile, cell) => {
    if (!tile) return;
    for (let s = 0; s < 4; s++) {
      const f = find(cell * 4 + s);
      if (!map.has(f)) map.set(f, { id: f, kind: tile[s], cells: new Set(), count: [0, 0] });
      map.get(f).cells.add(cell);
    }
  });
  for (const m of markers) map.get(find(m.cell * 4 + m.side)).count[m.player]++;
  return [...map.values()];
}
// Each feature scores its tile count (towns double) for the player(s) with most markers in it.
export function scores(board, markers) {
  const out = [0, 0];
  for (const f of summary(board, markers)) {
    const top = Math.max(...f.count);
    if (!top) continue;
    const value = f.cells.size * (f.kind === "T" ? 2 : 1);
    for (const p of [0, 1]) if (f.count[p] === top) out[p] += value;
  }
  return out;
}

// Greedy heuristic: maximise (own score − opponent score) as if the game ended now.
export function tileBot(state, random = Math.random) {
  const me = state.turn;
  let best = null,
    bestValue = -Infinity;
  for (const { cell, rot } of placements(state.board, state.deck[0])) {
    const tile = rotate(state.deck[0], rot);
    const board = state.board.map((t, i) => (i === cell ? tile : t));
    for (const side of [null, ...markerOptions({ ...state, board }, cell, me)]) {
      const markers = side === null ? state.markers : [...state.markers, { cell, side, player: me }];
      const sc = scores(board, markers);
      const value = sc[me] - sc[1 - me] - (side === null ? 0 : 0.6) + random() * 0.3;
      if (value > bestValue) [best, bestValue] = [{ cell, rot, side }, value];
    }
  }
  return best;
}

const TRI = ["30,30 0,0 60,0", "30,30 60,0 60,60", "30,30 60,60 0,60", "30,30 0,60 0,0"];
const MARK_AT = [
  [30, 13],
  [47, 30],
  [30, 47],
  [13, 30],
];
const SIDE_NAME = ["north", "east", "south", "west"];
function tileSvg(tile, marks = []) {
  const s = svg("svg", { viewBox: "0 0 60 60", "aria-hidden": "true", class: "tf-tile" });
  for (let i = 0; i < 4; i++) s.append(svg("polygon", { points: TRI[i], class: "tf-" + tile[i] }));
  for (let i = 0; i < 4; i++)
    if (tile[i] === "R") s.append(svg("line", { x1: 30, y1: 30, x2: [30, 60, 30, 0][i], y2: [0, 30, 60, 30][i], class: "tf-road" }));
  for (const m of marks) {
    const [x, y] = MARK_AT[m.side];
    s.append(svg("circle", { cx: x, cy: y, r: 7, class: "tf-mark p" + m.player }));
    s.append(svg("text", { x, y: y + 3.5, class: "tf-mark-text" }, String(m.player + 1)));
  }
  return s;
}
const describeTile = (t) => range(4).map((i) => `${SIDE_NAME[i]} ${FEATURE[t[i]]}`).join(", ");

export const tileFarms = {
  id: "tile-farms",
  name: "Tile farms · edges, merges and markers",
  source: "catalog/Carcassonne/MeepleLock.toml",
  rules:
    "Place the drawn tile next to the map so every touching edge matches (road, field or town); rotate it first if needed. " +
    "Then you may put one of your 4 markers on a feature of that tile, but only if nobody has a marker anywhere in that connected feature. " +
    "When the tiles run out, each feature scores its tile count (towns double) for whoever has most markers in it.",
  mount(view) {
    useStyles(import.meta.url, "tables-maps.css");
    let { state } = settle(newTiles(view.setup ? rng(view.setup.seed) : Math.random));
    for (const [cell, rotation, side] of view.setup?.placements ?? []) {
      state = settle(placeTile(state, cell, rotate(state.deck[0], rotation), side)).state;
    }
    let rot = 0,
      pending = null,
      log = "";
    const name = (p) => seatName(view, p);
    const pendingBoard = () => state.board.map((t, i) => (i === pending.cell ? pending.tile : t));
    function draw() {
      view.board.replaceChildren();
      view.clearActions();
      const sc = scores(state.board, state.markers);
      const top = state.deck.length ? rotate(state.deck[0], rot) : null;
      const canPlace = !pending && top && (view.friend || state.turn === 0);
      const wrap = el("div", "tf-wrap");
      const grid = el("div", "tf-grid");
      let legalCount = 0;
      state.board.forEach((tile, cell) => {
        const r = Math.floor(cell / SIZE) + 1,
          c = (cell % SIZE) + 1;
        const shown = pending && pending.cell === cell ? pending.tile : tile;
        if (shown) {
          const box = el("div", "tf-cell" + (pending && pending.cell === cell ? " tf-new" : ""));
          box.setAttribute("role", "img");
          const marks = state.markers.filter((m) => m.cell === cell);
          box.setAttribute("aria-label", `Row ${r}, column ${c}: ${describeTile(shown)}` + marks.map((m) => `; ${name(m.player)} marker on ${FEATURE[shown[m.side]]}`).join(""));
          box.append(tileSvg(shown, marks));
          grid.append(box);
        } else if (canPlace && fits(state.board, cell, top)) {
          legalCount++;
          const b = el("button", "tf-cell tf-spot");
          b.type = "button";
          b.setAttribute("aria-label", `Place tile at row ${r}, column ${c}`);
          b.append(tileSvg(top));
          b.addEventListener("click", () => place(cell));
          grid.append(b);
        } else grid.append(el("div", "tf-cell tf-empty"));
      });
      const side = el("div", "tf-side");
      side.append(el("p", "tf-score", `${name(0)} ${sc[0]} · ${name(1)} ${sc[1]}`));
      side.append(el("p", "", `Markers left: ${name(0)} ${state.left[0]}, ${name(1)} ${state.left[1]}. Tiles left: ${state.deck.length}.`));
      if (top && !pending) {
        const prev = el("div", "tf-preview");
        prev.setAttribute("role", "img");
        prev.setAttribute("aria-label", "Tile to place: " + describeTile(top));
        prev.append(tileSvg(top));
        side.append(el("p", "", "Tile to place:"), prev);
      }
      side.append(el("p", "tf-legend", "Green field · pale road · orange town. Circles are markers (1 gold, 2 blue)."));
      wrap.append(grid, side);
      view.board.append(wrap);
      view.say(log);
      if (!state.deck.length) {
        view.status(sc[0] === sc[1] ? "Draw" : winLine(name(sc[0] > sc[1] ? 0 : 1)));
        view.describe(`Final score ${sc[0]}–${sc[1]}.`);
        return;
      }
      if (pending) {
        view.status(`${name(state.turn)}: place a marker?`);
        view.describe("Pick a feature of the new tile that nobody holds yet, or skip.");
        for (const s of markerOptions({ ...state, board: pendingBoard() }, pending.cell, state.turn))
          view.button(`Marker on ${FEATURE[pending.tile[s]]} (${SIDE_NAME[s]})`, () => finish(s));
        view.button("No marker", () => finish(null));
        return;
      }
      view.status(name(state.turn) === "You" ? "Your turn" : `${name(state.turn)}’s turn`);
      view.describe(legalCount ? "Rotate the tile if you like, then pick one of the highlighted squares." : "This rotation fits nowhere; rotate the tile.");
      view.button("Rotate tile ↻", () => {
        rot = (rot + 1) % 4;
        draw();
      });
    }
    function place(cell) {
      pending = { cell, tile: rotate(state.deck[0], rot) };
      if (!markerOptions({ ...state, board: pendingBoard() }, cell, state.turn).length) return finish(null);
      draw();
    }
    function mergeNote(before, after, cell) {
      const find0 = features(before.board),
        find1 = features(after.board);
      const notes = [];
      const done = new Set();
      for (let s = 0; s < 4; s++) {
        const f = find1(cell * 4 + s);
        if (done.has(f)) continue;
        done.add(f);
        const olds = new Set();
        before.board.forEach((t, c) => t && range(4).forEach((k) => find1(c * 4 + k) === f && olds.add(find0(c * 4 + k))));
        const owners = new Set(after.markers.filter((m) => find1(m.cell * 4 + m.side) === f).map((m) => m.player));
        if (olds.size >= 2 && owners.size)
          notes.push(`Merge: ${olds.size} ${FEATURE[after.board[cell][s]]}s joined` + (owners.size === 2 ? " — both players now have markers in it, which only a merge can do." : "."));
      }
      return notes.join(" ");
    }
    function finish(side) {
      const who = name(state.turn);
      const before = state;
      state = placeTile(state, pending.cell, pending.tile, side);
      log = `${who} placed a tile${side === null ? "" : ` and a marker on its ${FEATURE[pending.tile[side]]}`}. ` + mergeNote(before, state, pending.cell);
      pending = null;
      rot = 0;
      advance();
    }
    function advance() {
      const s = settle(state);
      state = s.state;
      if (s.discarded.length) log += ` ${s.discarded.length} tile(s) fit nowhere and were discarded.`;
      if (!view.friend && state.turn === 1 && state.deck.length) {
        const m = tileBot(state);
        const before = state;
        const tile = rotate(state.deck[0], m.rot);
        state = placeTile(state, m.cell, tile, m.side);
        log += ` Computer placed a tile${m.side === null ? "" : ` and a marker on its ${FEATURE[tile[m.side]]}`}. ` + mergeNote(before, state, m.cell);
        return advance();
      }
      draw();
    }
    draw();
    return {
      hint() {
        const sc = scores(state.board, state.markers);
        const shared = summary(state.board, state.markers).filter((f) => f.count[0] && f.count[1]).length;
        return (
          `Score now ${sc[0]}–${sc[1]}. You may only mark an unclaimed feature, so the only way into an opponent's feature is to claim a separate piece and later join the two with a tile. ` +
          "That is the invariant the challenge asks you to prove: a feature gains markers of a new player only through a merge" +
          (shared ? ` (${shared === 1 ? "1 feature is" : `${shared} features are`} shared right now).` : ".") +
          " The computer is a greedy heuristic that scores each placement as if the game ended now."
        );
      },
    };
  },
};

// ───────────────────────── route-cut ─────────────────────────
export const CITIES = [
  { name: "Ash", x: 40, y: 50 },
  { name: "Birch", x: 150, y: 28 },
  { name: "Cove", x: 260, y: 50 },
  { name: "Dune", x: 370, y: 36 },
  { name: "Elm", x: 50, y: 170 },
  { name: "Fern", x: 170, y: 140 },
  { name: "Glen", x: 290, y: 150 },
  { name: "Holt", x: 380, y: 170 },
  { name: "Isle", x: 110, y: 262 },
  { name: "Jet", x: 300, y: 262 },
];
// [cityA, cityB, length]
export const ROUTES = [
  [0, 1, 3], [1, 2, 3], [2, 3, 4], [0, 4, 3], [1, 5, 2], [2, 5, 3], [2, 6, 2], [3, 6, 3], [3, 7, 3], [4, 5, 3],
  [5, 6, 4], [6, 7, 2], [4, 8, 2], [5, 8, 4], [5, 9, 5], [6, 9, 3], [7, 9, 3], [8, 9, 6], [0, 5, 4],
];
// state.owner[i]: null = free, 0 = connector, 1 = blocker.

// Dijkstra: trains the connector still needs (own routes cost 0, blocker routes unusable).
export function shortest(owner, s, t) {
  const n = CITIES.length;
  const d = Array(n).fill(Infinity),
    prev = Array(n).fill(-1),
    done = Array(n).fill(false);
  d[s] = 0;
  for (;;) {
    let u = -1;
    for (let v = 0; v < n; v++) if (!done[v] && d[v] < Infinity && (u < 0 || d[v] < d[u])) u = v;
    if (u < 0) break;
    done[u] = true;
    ROUTES.forEach(([a, b, len], i) => {
      if (owner[i] === 1 || (a !== u && b !== u)) return;
      const v = a === u ? b : a,
        w = d[u] + (owner[i] === 0 ? 0 : len);
      if (w < d[v]) (d[v] = w), (prev[v] = i);
    });
  }
  const path = [];
  if (d[t] < Infinity)
    for (let v = t; v !== s; ) {
      const i = prev[v];
      if (owner[i] !== 0) path.push(i);
      v = ROUTES[i][0] === v ? ROUTES[i][1] : ROUTES[i][0];
    }
  return { cost: d[t], path: path.reverse() };
}

// Max-flow (Edmonds–Karp) = the fewest trains the blocker needs to separate s from t.
// Free routes have capacity = length, connector routes can't be cut (∞), blocker routes are gone.
export function minCut(owner, s, t) {
  const n = CITIES.length;
  const cap = range(n).map(() => Array(n).fill(0));
  ROUTES.forEach(([a, b, len], i) => {
    if (owner[i] === 1) return;
    const c = owner[i] === 0 ? Infinity : len;
    cap[a][b] += c;
    cap[b][a] += c;
  });
  let flow = 0;
  for (;;) {
    const prev = Array(n).fill(-1);
    prev[s] = s;
    const queue = [s];
    while (queue.length && prev[t] < 0) {
      const u = queue.shift();
      for (let v = 0; v < n; v++) if (prev[v] < 0 && cap[u][v] > 0) (prev[v] = u), queue.push(v);
    }
    if (prev[t] < 0) break;
    let push = Infinity;
    for (let v = t; v !== s; v = prev[v]) push = Math.min(push, cap[prev[v]][v]);
    if (push === Infinity) return { value: Infinity, cut: [] };
    for (let v = t; v !== s; v = prev[v]) (cap[prev[v]][v] -= push), (cap[v][prev[v]] += push);
    flow += push;
  }
  // Cities reachable from s in the residual graph form the source side of a minimum cut.
  const seen = new Set([s]),
    queue = [s];
  while (queue.length) {
    const u = queue.shift();
    for (let v = 0; v < n; v++) if (!seen.has(v) && cap[u][v] > 0) seen.add(v), queue.push(v);
  }
  const cut = range(ROUTES.length).filter((i) => owner[i] === null && seen.has(ROUTES[i][0]) !== seen.has(ROUTES[i][1]));
  return { value: flow, cut };
}

// Tickets join cities at least 7 trains apart. Supplies: connector = completion + 5,
// blocker = minimum cut − 1 (so the blocker must make the connector waste trains).
export function newRoute(random = Math.random) {
  const free = ROUTES.map(() => null);
  const pairs = [];
  for (let s = 0; s < CITIES.length; s++) for (let t = s + 1; t < CITIES.length; t++) if (shortest(free, s, t).cost >= 7) pairs.push([s, t]);
  const [s, t] = pairs[Math.floor(random() * pairs.length)];
  return { s, t, owner: free, trains: [shortest(free, s, t).cost + 5, minCut(free, s, t).value - 1], turn: 0 };
}
export const routeMoves = (st, p) => range(ROUTES.length).filter((i) => st.owner[i] === null && ROUTES[i][2] <= st.trains[p]);
export const connected = (st) => shortest(st.owner, st.s, st.t).cost === 0;
// The connector is beaten once their cheapest completion costs more than the trains they hold.
export const cutOff = (st) => shortest(st.owner, st.s, st.t).cost > st.trains[0];
export const routeOver = (st) => connected(st) || cutOff(st) || (!routeMoves(st, 0).length && !routeMoves(st, 1).length);
export const routeWinner = (st) => (connected(st) ? 0 : 1);
export function claim(st, i) {
  const p = st.turn;
  if (!routeMoves(st, p).includes(i)) throw new Error("illegal claim");
  const owner = [...st.owner];
  owner[i] = p;
  const trains = [...st.trains];
  trains[p] -= ROUTES[i][2];
  const next = { ...st, owner, trains, turn: 1 - p };
  if (!routeMoves(next, next.turn).length) next.turn = p; // nothing affordable: the other side passes
  return next;
}
// Heuristic blocker: prefer a claim that cuts the connector off, else one that raises their
// cheapest completion most, then one that keeps a full block affordable, then min-cut routes, then cheap ones.
export function blockerMove(st) {
  const inCut = new Set(minCut(st.owner, st.s, st.t).cut);
  let best = null,
    bestKey = null;
  for (const i of routeMoves(st, 1)) {
    const owner = [...st.owner];
    owner[i] = 1;
    const after = shortest(owner, st.s, st.t).cost;
    const left = st.trains[1] - ROUTES[i][2];
    const key = [after > st.trains[0] ? 1 : 0, Math.min(after, 99), minCut(owner, st.s, st.t).value <= left ? 1 : 0, inCut.has(i) ? 1 : 0, -ROUTES[i][2]];
    if (!bestKey || greater(key, bestKey)) (best = i), (bestKey = key);
  }
  return best;
}

export const routeCut = {
  id: "route-cut",
  name: "Route cut · connect or block a ticket",
  source: "catalog/TicketToRide/CutThreshold.toml",
  rules:
    "The connector must join the two ticket cities with their own routes; the blocker claims routes to stop them. " +
    "Players alternate claiming one free route, paying its length in trains from their own supply. " +
    "The blocker wins once the connector's cheapest completion costs more trains than they have left.",
  mount(view) {
    useStyles(import.meta.url, "tables-maps.css");
    let st = newRoute();
    let log = "";
    const role = ["Connector", "Blocker"];
    const name = (p) => (view.friend ? `${role[p]} (Player ${p + 1})` : p === 0 ? "You" : "Computer");
    const label = (i) => `${CITIES[ROUTES[i][0]].name}–${CITIES[ROUTES[i][1]].name} (${ROUTES[i][2]})`;
    function act(i) {
      log = `${name(st.turn)} claimed ${label(i)}.`;
      st = claim(st, i);
      if (!view.friend)
        while (st.turn === 1 && !routeOver(st)) {
          const m = blockerMove(st);
          log += ` Computer blocked ${label(m)}.`;
          st = claim(st, m);
        }
      draw();
    }
    function draw() {
      view.board.replaceChildren();
      view.clearActions();
      const over = routeOver(st);
      const sp = shortest(st.owner, st.s, st.t),
        mc = minCut(st.owner, st.s, st.t);
      const map = svg("svg", { viewBox: "0 0 420 290", class: "rc-map", role: "img", "aria-label": `Map of ${CITIES.length} cities; ticket ${CITIES[st.s].name} to ${CITIES[st.t].name}.` });
      const onPath = new Set(sp.path);
      ROUTES.forEach(([a, b, len], i) => {
        const A = CITIES[a],
          B = CITIES[b];
        const cls = "rc-route " + (st.owner[i] === 0 ? "own0" : st.owner[i] === 1 ? "own1" : onPath.has(i) ? "free path" : "free");
        const line = svg("line", { x1: A.x, y1: A.y, x2: B.x, y2: B.y, class: cls });
        if (!over && (view.friend || st.turn === 0) && routeMoves(st, st.turn).includes(i)) {
          line.classList.add("rc-pick");
          line.addEventListener("click", () => act(i));
        }
        map.append(line);
        map.append(svg("circle", { cx: (A.x + B.x) / 2, cy: (A.y + B.y) / 2, r: 8, class: "rc-badge" }));
        map.append(svg("text", { x: (A.x + B.x) / 2, y: (A.y + B.y) / 2 + 4, class: "rc-len" }, String(len)));
      });
      CITIES.forEach((c, i) => {
        const ticket = i === st.s || i === st.t;
        map.append(svg("circle", { cx: c.x, cy: c.y, r: ticket ? 11 : 7, class: "rc-city" + (ticket ? " ticket" : "") }));
        map.append(svg("text", { x: c.x, y: c.y - 14, class: "rc-name" }, c.name));
      });
      const info = el("div", "rc-info");
      info.append(
        el("p", "rc-ticket", `Ticket: ${CITIES[st.s].name} → ${CITIES[st.t].name}`),
        el("p", "", `Trains left: ${name(0)} ${st.trains[0]}, ${name(1)} ${st.trains[1]}.`),
        el("p", "", `Connector still needs ${sp.cost === Infinity ? "∞ (cut off)" : sp.cost} trains. Blocking completely needs ${mc.value === Infinity ? "∞ (already joined)" : mc.value} trains (minimum cut).`),
        el("p", "rc-legend", "Gold = connector, red = blocker, dashed = cheapest completion."),
      );
      view.board.append(map, info);
      view.say(log);
      if (over) {
        view.status(winLine(name(routeWinner(st))));
        view.describe(routeWinner(st) === 0 ? "The ticket is connected." : "The connector can no longer afford any completion of the ticket.");
        return;
      }
      view.status(view.friend ? `${name(st.turn)} to move` : "Your turn");
      view.describe(`Claim a route to ${st.turn === 0 ? "connect" : "block"}: tap a line on the map or use a button below.`);
      for (const i of routeMoves(st, st.turn)) view.button(label(i), () => act(i));
    }
    draw();
    return {
      hint() {
        const sp = shortest(st.owner, st.s, st.t),
          mc = minCut(st.owner, st.s, st.t);
        return (
          `Cheapest completion: ${sp.cost} more trains${sp.path.length ? " via " + sp.path.map(label).join(", ") : ""} (Dijkstra). ` +
          `Minimum cut: ${mc.value} trains${mc.cut.length ? ` (${mc.cut.map(label).join(", ")})` : ""}, computed exactly by max-flow; by the max-flow min-cut theorem no cheaper block exists. ` +
          "A route you claim can never be cut, so claim routes that lie both on the minimum cut and on your cheapest path. The computer blocker is a heuristic, not a perfect player."
        );
      },
    };
  },
};

// ───────────────────────── sprouts-draw ─────────────────────────
export const W = 400,
  H = 300,
  SPOT_R = 7,
  SNAP = 18,
  CLEAR = 6;
export function newSprouts(n) {
  const columns = Math.ceil(Math.sqrt(n * W / H));
  const spots = range(n).map((i) => {
    if (n > 5) {
      const rows = Math.ceil(n / columns);
      return { x: (i % columns + 0.5) * W / columns, y: (Math.floor(i / columns) + 0.5) * H / rows, lives: 3 };
    }
    const angle = (2 * Math.PI * i) / n - Math.PI / 2;
    return { x: W / 2 + 110 * Math.cos(angle), y: H / 2 + 95 * Math.sin(angle), lives: 3 };
  });
  return { n, spots, curves: [], moves: 0 };
}
const sub = (a, b) => ({ x: a.x - b.x, y: a.y - b.y });
const cross = (a, b) => a.x * b.y - a.y * b.x;
const dist = (a, b) => Math.hypot(a.x - b.x, a.y - b.y);
const same = (a, b) => a.x === b.x && a.y === b.y;
const within = (a, b, c) => Math.min(a.x, b.x) <= c.x && c.x <= Math.max(a.x, b.x) && Math.min(a.y, b.y) <= c.y && c.y <= Math.max(a.y, b.y);
// Do segments pq and rs meet? Touching counts, except when they merely share an endpoint
// (lines meet at spots); overlapping collinear segments always count.
export function crosses(p, q, r, s) {
  const d1 = Math.sign(cross(sub(q, p), sub(r, p))),
    d2 = Math.sign(cross(sub(q, p), sub(s, p))),
    d3 = Math.sign(cross(sub(s, r), sub(p, r))),
    d4 = Math.sign(cross(sub(s, r), sub(q, r)));
  if (same(p, r) || same(p, s) || same(q, r) || same(q, s)) {
    if (d1 || d2) return false; // not collinear: the shared endpoint is the only contact
    const shared = same(p, r) || same(p, s) ? p : q;
    const other1 = shared === p ? q : p,
      other2 = same(shared, r) ? s : r;
    return Math.sign(other1.x - shared.x) * Math.sign(other2.x - shared.x) + Math.sign(other1.y - shared.y) * Math.sign(other2.y - shared.y) > 0;
  }
  if (d1 * d2 < 0 && d3 * d4 < 0) return true;
  return (!d1 && within(p, q, r)) || (!d2 && within(p, q, s)) || (!d3 && within(r, s, p)) || (!d4 && within(r, s, q));
}
export function segDist(p, a, b) {
  const ab = sub(b, a),
    len = ab.x * ab.x + ab.y * ab.y;
  const t = len ? Math.max(0, Math.min(1, ((p.x - a.x) * ab.x + (p.y - a.y) * ab.y) / len)) : 0;
  return dist(p, { x: a.x + t * ab.x, y: a.y + t * ab.y });
}
// Nearest spot within snapping distance of p, or −1.
export function spotAt(state, p) {
  let best = -1;
  state.spots.forEach((s, i) => {
    if (dist(s, p) <= SNAP && (best < 0 || dist(s, p) < dist(state.spots[best], p))) best = i;
  });
  return best;
}

// Validate a freehand stroke (list of points). Returns {ok:false, reason} or {ok:true, a, b, poly}.
export function checkCurve(state, stroke) {
  if (stroke.length < 2) return { ok: false, reason: "Draw a longer line." };
  const a = spotAt(state, stroke[0]),
    b = spotAt(state, stroke[stroke.length - 1]);
  if (a < 0) return { ok: false, reason: "Start on a spot." };
  if (b < 0) return { ok: false, reason: "End on a spot." };
  const A = state.spots[a],
    B = state.spots[b];
  if (a === b ? A.lives < 2 : A.lives < 1 || B.lives < 1) return { ok: false, reason: "A spot can have at most 3 lines." };
  let i = 0,
    j = stroke.length - 1;
  while (i <= j && dist(stroke[i], A) < SNAP) i++;
  while (j >= i && dist(stroke[j], B) < SNAP) j--;
  const middle = [];
  for (let k = i; k <= j; k++) if (!middle.length || dist(middle[middle.length - 1], stroke[k]) >= 3) middle.push({ x: stroke[k].x, y: stroke[k].y });
  if (!middle.length) return { ok: false, reason: a === b ? "Draw a loop that leaves the spot." : "Draw a longer line." };
  if (a === b && middle.length < 3) return { ok: false, reason: "Draw a bigger loop." };
  const poly = [{ x: A.x, y: A.y }, ...middle, { x: B.x, y: B.y }];
  const last = poly.length - 2;
  for (let k = 0; k <= last; k++) {
    const p = poly[k],
      q = poly[k + 1];
    if (q.x < 0 || q.y < 0 || q.x > W || q.y > H) return { ok: false, reason: "Stay inside the paper." };
    for (let s = 0; s < state.spots.length; s++) {
      if ((k === 0 && s === a) || (k === last && s === b)) continue;
      if (segDist(state.spots[s], p, q) < CLEAR) return { ok: false, reason: "The line may not pass through a spot." };
    }
    for (const c of state.curves) for (let m = 0; m + 1 < c.length; m++) if (crosses(p, q, c[m], c[m + 1])) return { ok: false, reason: "The line may not cross another line." };
    for (let m = k + 2; m <= last; m++) {
      if (k === 0 && m === last && a === b) continue;
      if (crosses(p, q, poly[m], poly[m + 1])) return { ok: false, reason: "The line may not cross itself." };
    }
  }
  return { ok: true, a, b, poly };
}

// Split the polyline at half its length; the new spot goes there with one life left.
export function applyCurve(state, { a, b, poly }) {
  const lens = poly.slice(1).map((p, k) => dist(poly[k], p));
  let half = lens.reduce((x, y) => x + y, 0) / 2,
    k = 0;
  while (k < lens.length - 1 && half > lens[k]) half -= lens[k++];
  const t = lens[k] ? half / lens[k] : 0;
  const mid = { x: poly[k].x + t * (poly[k + 1].x - poly[k].x), y: poly[k].y + t * (poly[k + 1].y - poly[k].y) };
  const spots = state.spots.map((s) => ({ ...s }));
  spots[a].lives--;
  spots[b].lives--;
  spots.push({ x: mid.x, y: mid.y, lives: 1 });
  const curves = [...state.curves, [...poly.slice(0, k + 1), mid], [mid, ...poly.slice(k + 1)]];
  return { ...state, spots, curves, moves: state.moves + 1 };
}
export const totalLives = (state) => state.spots.reduce((x, s) => x + s.lives, 0);
// Sound end test: no spot can loop (each has ≤ 1 life) and at most one spot has a life left.
// When this is false the game may still be over (1-life spots in different regions); then the
// stuck player presses "No move — I lose".
export const surelyOver = (state) => state.spots.every((s) => s.lives <= 1) && state.spots.filter((s) => s.lives === 1).length <= 1;

export const sproutsDraw = {
  id: "sprouts-draw",
  name: "Sprouts · draw it yourself",
  source: "catalog/Sprouts/SproutsConjecture.toml",
  rules:
    "Draw a line from a spot to another spot, or back to itself, without crossing any line or passing through a spot; a new spot appears in its middle. " +
    "No spot may touch more than 3 lines. Players alternate, and whoever cannot draw a line loses.",
  mount(view) {
    useStyles(import.meta.url, "tables-maps.css");
    let n = view.setup?.spots ?? 2,
      state = newSprouts(n),
      turn = 0,
      loser = null,
      log = "";
    const name = (p) => `Player ${p + 1}`;
    let paper,
      ink,
      stroke = null;
    function toPoint(e) {
      const r = paper.getBoundingClientRect();
      return { x: ((e.clientX - r.left) / r.width) * W, y: ((e.clientY - r.top) / r.height) * H };
    }
    function draw() {
      view.board.replaceChildren();
      view.clearActions();
      paper = svg("svg", {
        viewBox: `0 0 ${W} ${H}`,
        class: "sp-paper",
        role: "img",
        "aria-label": `Sprouts paper: ${state.spots.length} spots, ${state.moves} lines drawn, ${totalLives(state)} lives left.`,
      });
      paper.append(svg("rect", { x: 0, y: 0, width: W, height: H, class: "sp-bg" }));
      for (const c of state.curves) paper.append(svg("polyline", { points: c.map((p) => `${p.x},${p.y}`).join(" "), class: "sp-curve" }));
      for (const s of state.spots) {
        paper.append(svg("circle", { cx: s.x, cy: s.y, r: SPOT_R, class: "sp-spot lives" + s.lives }));
        paper.append(svg("text", { x: s.x + 10, y: s.y - 8, class: "sp-lives" }, String(s.lives)));
      }
      ink = svg("polyline", { points: "", class: "sp-ink" });
      paper.append(ink);
      if (loser === null) {
        paper.addEventListener("pointerdown", (e) => {
          stroke = [toPoint(e)];
          paper.setPointerCapture(e.pointerId);
          ink.setAttribute("points", "");
          e.preventDefault();
        });
        paper.addEventListener("pointermove", (e) => {
          if (!stroke) return;
          stroke.push(toPoint(e));
          ink.setAttribute("points", stroke.map((p) => `${p.x},${p.y}`).join(" "));
        });
        paper.addEventListener("pointerup", (e) => {
          if (!stroke) return;
          stroke.push(toPoint(e));
          const res = checkCurve(state, stroke);
          stroke = null;
          if (!res.ok) {
            ink.setAttribute("points", "");
            view.say("Not allowed: " + res.reason);
            return;
          }
          state = applyCurve(state, res);
          log = `${name(turn)} drew a ${res.a === res.b ? "loop" : "line"}.`;
          turn = 1 - turn;
          if (surelyOver(state)) {
            loser = turn;
            log += ` ${name(turn)} has no legal line (at most one spot can still take a line).`;
          }
          draw();
        });
        paper.addEventListener("pointercancel", () => {
          stroke = null;
          ink.setAttribute("points", "");
        });
      }
      view.board.append(paper, el("p", "sp-key", "The number next to each spot is how many more lines it can take."));
      view.say(log);
      if (loser !== null) {
        view.status(winLine(name(1 - loser)));
        view.describe(`${name(loser)} could not move. Game over after ${state.moves} moves.`);
      } else {
        view.status(`${name(turn)}: draw a line`);
        view.describe(
          `${n} starting spots, move ${state.moves + 1}. Drag from a spot to a spot with mouse, pen or finger. ` +
            (view.friend ? "" : "This game is pass-and-play: there is no computer opponent. ") +
            "Drawing needs a pointer; there is no keyboard way to draw a curve. The game ends by itself only when at most one spot can take a line; otherwise the stuck player presses the button.",
        );
        view.button("No move — I lose", () => {
          loser = turn;
          log = `${name(turn)} found no legal line.`;
          draw();
        });
      }
      for (const k of new Set([2, 3, 4, 5, n])) {
        const b = view.button(`New game: ${k} spots`, () => {
          n = k;
          state = newSprouts(k);
          turn = 0;
          loser = null;
          log = "";
          draw();
        });
        b.setAttribute("aria-pressed", String(k === n));
      }
    }
    draw();
    return {
      hint() {
        const lives = totalLives(state);
        return (
          `Each line uses up exactly one life overall (two at its ends, one given to the new spot), so an n-spot game lasts at most 3n − 1 moves: ${3 * n - 1} here. That bound is proved in Games/Sprouts/Rules.lean. ` +
          `${lives} lives remain, so at most ${Math.max(0, lives - 1)} more moves. ` +
          (n === 63 ? "The conjecture predicts a first-player win from 63 spots. This position is open. " :
            `For this small opening, computer searches give a ${[3, 4, 5].includes(n % 6) ? "first" : "second"}-player win with perfect play. `) +
          "Whether that holds for every n is the open Sprouts conjecture; n = 63 is the smallest unsolved case. " +
          "Practical tip: lines that close off a region strand the spots inside from those outside, which changes the parity of the moves left."
        );
      },
    };
  },
};

export const games = [tileFarms, routeCut, sproutsDraw];
