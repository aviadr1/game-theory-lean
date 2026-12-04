// Hidden-role deduction games: knowledge is what holds in every world (role assignment)
// consistent with the public history. Three small original games:
//   tunnel-deduction  a grid tunnel with one hidden saboteur among three computer miners
//   vote-deduction    five players, two secretly bad; prove who is bad with a certificate
//   night-swap        three players + three centre cards, a fixed night of peeks and swaps
import { el, range, rng, shuffle, useStyles } from "./kit.mjs";

const styles = () => useStyles(import.meta.url, "tables-deduce.css");
const pick = (list, random) => list[Math.floor(random() * list.length)];

// ───────────────────────────── Tunnel deduction ─────────────────────────────
// Cells hold tiles {m, open}: m is a 4-bit exit mask (bit d for direction d = N, E, S, W);
// an open tile connects all its exits, a closed tile (dead end) connects none.
export const ROWS = 5,
  COLS = 9,
  START = 2 * COLS,
  GOAL = 2 * COLS + COLS - 1,
  ROUNDS = 8;
const DR = [-1, 0, 1, 0],
  DC = [0, 1, 0, -1],
  opp = (d) => (d + 2) % 4;
const has = (t, d) => (t.m >> d) & 1;
export function neighbour(i, d) {
  const r = Math.floor(i / COLS) + DR[d],
    c = (i % COLS) + DC[d];
  return r < 0 || r >= ROWS || c < 0 || c >= COLS ? -1 : r * COLS + c;
}
// [exit mask, open, weight]
const KINDS = [
  [15, true, 3], [10, true, 3], [5, true, 2], [3, true, 1], [6, true, 1], [12, true, 1], [9, true, 1],
  [11, true, 1], [14, true, 1], [7, true, 1], [13, true, 1], [15, false, 1], [10, false, 2], [6, false, 1], [12, false, 1],
];
export function drawTile(random) {
  let x = random() * KINDS.reduce((s, k) => s + k[2], 0);
  for (const [m, open, w] of KINDS) if ((x -= w) < 0) return { m, open };
  return { m: 15, open: true };
}
export function emptyGrid() {
  const g = Array(ROWS * COLS).fill(null);
  g[START] = { m: 15, open: true, start: true };
  g[GOAL] = { m: 15, open: true, goal: true };
  return g;
}
// Cells joined to the start through open tiles; connected = the goal is joined.
export function network(grid) {
  const seen = new Set([START]),
    todo = [START];
  let connected = false;
  while (todo.length) {
    const u = todo.pop();
    for (let d = 0; d < 4; d++) {
      const v = neighbour(u, d);
      if (v < 0 || !has(grid[u], d) || !grid[v] || seen.has(v)) continue;
      if (v === GOAL) {
        connected = true;
        continue;
      }
      if (!has(grid[v], opp(d))) continue;
      seen.add(v);
      if (grid[v].open) todo.push(v);
    }
  }
  return { cells: seen, connected };
}
// Empty cells where a tile fits: every edge matches its placed neighbours (the goal
// accepts anything) and one exit joins an open tile of the start's network.
export function legalCells(grid, tile) {
  const { cells } = network(grid);
  return range(ROWS * COLS).filter((i) => {
    if (grid[i]) return false;
    let joined = false;
    for (let d = 0; d < 4; d++) {
      const v = neighbour(i, d);
      if (v < 0 || !grid[v] || v === GOAL) continue;
      if (has(tile, d) !== has(grid[v], opp(d))) return false;
      if (has(tile, d) && cells.has(v) && grid[v].open) joined = true;
    }
    return joined;
  });
}
// Fewest further tiles that could join start to goal (each empty cell costs 1, ignoring
// edge matching): the public measure of progress. Infinity if the goal is cut off.
export function distance(grid) {
  const dist = Array(ROWS * COLS).fill(Infinity),
    done = new Set();
  dist[START] = 0;
  let best = Infinity;
  for (;;) {
    let u = -1;
    for (let i = 0; i < dist.length; i++)
      if (!done.has(i) && dist[i] < Infinity && (u < 0 || dist[i] < dist[u])) u = i;
    if (u < 0) return best;
    done.add(u);
    const t = grid[u];
    if (t && !t.open) continue;
    for (let d = 0; d < 4; d++) {
      const v = neighbour(u, d);
      if (v < 0 || (t && !has(t, d))) continue;
      if (v === GOAL) {
        best = Math.min(best, dist[u]);
        continue;
      }
      const w = grid[v];
      if (w && !has(w, opp(d))) continue;
      const nd = dist[u] + (w ? 0 : 1);
      if (nd < dist[v]) dist[v] = nd;
    }
  }
}
// Honest miners never lengthen the tunnel and only break the tool of a player who
// already lengthened it. A world "saboteur = s" is consistent iff everyone else obeyed.
export function honestViolation(e) {
  return e.kind === "place" ? e.after > e.before : e.kind === "break" ? !e.targetGuilty : false;
}
export const consistentWorlds = (history, candidates) =>
  candidates.filter((s) => history.every((e) => e.player === s || !honestViolation(e)));

export function newTunnel(seed = Date.now()) {
  const random = rng(seed);
  return {
    random,
    grid: emptyGrid(),
    hands: range(4).map(() => range(3).map(() => drawTile(random))),
    broken: [false, false, false, false],
    history: [],
    turn: 0,
    round: 1,
    sab: 1 + Math.floor(random() * 3),
  };
}
export const guilty = (s, p) => s.history.some((e) => e.player === p && e.kind === "place" && e.after > e.before);
export function tunnelOptions(s, p) {
  const before = distance(s.grid),
    out = [];
  if (!s.broken[p])
    s.hands[p].forEach((tile, h) => {
      for (const cell of legalCells(s.grid, tile)) {
        const g = s.grid.slice();
        g[cell] = tile;
        out.push({ kind: "place", hand: h, cell, before, after: distance(g) });
      }
    });
  return out;
}
export function applyTunnel(s, p, move) {
  const e = { ...move, player: p };
  if (move.kind === "place") {
    s.grid[move.cell] = s.hands[p][move.hand];
    s.hands[p][move.hand] = drawTile(s.random);
  } else if (move.kind === "pass") {
    s.hands[p][move.hand ?? 0] = drawTile(s.random);
  } else if (move.kind === "break") {
    e.targetGuilty = guilty(s, move.target);
    s.broken[move.target] = true;
  }
  s.history.push(e);
  s.turn = (p + 1) % 4;
  if (s.turn === 0) s.round++;
  return e;
}
// Heuristic bots. Honest: break a proven culprit's tool sometimes, else the placement
// that shortens the tunnel most (never one that lengthens it). Saboteur: lengthen the
// tunnel about a third of the time, rarely break an innocent tool, otherwise blend in.
export function tunnelBot(s, p) {
  const r = s.random,
    opts = tunnelOptions(s, p);
  if (p === s.sab) {
    const harmful = opts.filter((o) => o.after > o.before);
    if (harmful.length && r() < 0.35) {
      const worst = Math.max(...harmful.map((o) => o.after));
      return pick(harmful.filter((o) => o.after === worst), r);
    }
    const victims = [0, 1, 2, 3].filter((q) => q !== p && !s.broken[q]);
    if (victims.length && r() < 0.12) return { kind: "break", target: pick(victims, r) };
  } else {
    const culprits = [0, 1, 2, 3].filter((q) => q !== p && !s.broken[q] && guilty(s, q));
    if (culprits.length && r() < 0.6) return { kind: "break", target: culprits[0] };
  }
  const fair = opts.filter((o) => o.after <= o.before);
  if (!fair.length) return { kind: "pass", hand: Math.floor(r() * 3) };
  const best = Math.min(...fair.map((o) => o.after));
  return pick(fair.filter((o) => o.after === best), r);
}
export const tunnelOver = (s) =>
  s.round > ROUNDS || network(s.grid).connected || distance(s.grid) === Infinity;

const MINERS = ["You", "Miner 1", "Miner 2", "Miner 3"];
const NS = "http://www.w3.org/2000/svg";
function svgEl(tag, attrs) {
  const n = document.createElementNS(NS, tag);
  for (const [k, v] of Object.entries(attrs)) n.setAttribute(k, v);
  return n;
}
function tileSvg(t) {
  const svg = svgEl("svg", { viewBox: "0 0 40 40", "aria-hidden": "true" });
  const ends = [[20, 0], [40, 20], [20, 40], [0, 20]];
  const k = t.open ? 1 : 0.55;
  for (let d = 0; d < 4; d++)
    if (has(t, d)) {
      const [x, y] = ends[d];
      svg.append(svgEl("line", { x1: x, y1: y, x2: x + (20 - x) * k, y2: y + (20 - y) * k }));
    }
  svg.append(svgEl("circle", t.open ? { cx: 20, cy: 20, r: 3.5 } : { cx: 20, cy: 20, r: 7, class: "rock" }));
  return svg;
}
const DIRS = ["N", "E", "S", "W"];
const tileName = (t) => (t.open ? "open " : "dead-end ") + DIRS.filter((_, d) => has(t, d)).join("");
function describeEvent(e) {
  const who = MINERS[e.player];
  if (e.kind === "pass") return `${who} discarded.`;
  if (e.kind === "break")
    return `${who} broke ${MINERS[e.target]}’s tool${e.targetGuilty ? "" : " (they had never lengthened the tunnel!)"}.`;
  const r = Math.floor(e.cell / COLS) + 1,
    c = (e.cell % COLS) + 1;
  const fmt = (x) => (x === Infinity ? "∞" : x);
  return `${who} placed at row ${r}, col ${c}: distance ${fmt(e.before)} → ${fmt(e.after)}${e.after > e.before ? " (lengthened!)" : ""}.`;
}

export const tunnelDeduction = {
  id: "tunnel-deduction",
  name: "Tunnel deduction · find the hidden saboteur",
  source: "catalog/Saboteur/Deduction.toml",
  solo: true,
  rules:
    "You and three computer miners lay path tiles from the start (left) toward the goal (right); one miner is secretly a saboteur. Honest miners never make the tunnel longer and only break the tool of someone who already did. Accuse the saboteur at any time; you must once the tunnel is done or after 8 rounds.",
  mount(view) {
    styles();
    const s = newTunnel(view.setup?.seed);
    for (let i = 0; i < (view.setup?.historyTurns ?? 0) && !tunnelOver(s); i++)
      applyTunnel(s, s.turn, tunnelBot(s, s.turn));
    let selected = 0,
      ended = null;
    // You know you are honest, so the worlds are "saboteur = Miner 1, 2 or 3".
    const worlds = () => consistentWorlds(s.history, [1, 2, 3]);
    function botsUntilYou() {
      const said = [];
      while (s.turn !== 0 && !tunnelOver(s))
        said.push(describeEvent(applyTunnel(s, s.turn, tunnelBot(s, s.turn))));
      return said;
    }
    function act(move) {
      const said = [describeEvent(applyTunnel(s, 0, move)), ...botsUntilYou()];
      view.say(said.join(" "));
      draw();
    }
    function draw() {
      view.board.replaceChildren();
      view.clearActions();
      const W = worlds();
      const wrap = el("div", "td-wrap");
      const grid = el("div", "td-grid");
      grid.setAttribute("role", "group");
      grid.setAttribute("aria-label", "Tunnel grid, 5 rows by 9 columns");
      const live = ended === null && !tunnelOver(s);
      // You play honestly: only placements that do not lengthen the tunnel are offered.
      const mine = live ? tunnelOptions(s, 0).filter((o) => o.hand === selected && o.after <= o.before) : [];
      const legal = new Map(mine.map((o) => [o.cell, o]));
      const net = network(s.grid).cells;
      s.grid.forEach((t, i) => {
        const b = el("button", "td-cell");
        b.type = "button";
        const where = `row ${Math.floor(i / COLS) + 1} col ${(i % COLS) + 1}`;
        if (t) {
          b.append(tileSvg(t));
          if (t.start) b.classList.add("start");
          if (t.goal) b.classList.add("goal");
          if (net.has(i)) b.classList.add("net");
          b.disabled = true;
          b.setAttribute("aria-label", `${where}: ${t.start ? "start" : t.goal ? "goal" : tileName(t) + " tile"}`);
        } else if (legal.has(i)) {
          b.classList.add("legal");
          b.setAttribute("aria-label", `Place selected tile at ${where}`);
          b.addEventListener("click", () => act(legal.get(i)));
        } else {
          b.disabled = true;
          b.setAttribute("aria-label", `${where}: empty`);
        }
        grid.append(b);
      });
      const side = el("div", "td-side");
      const d = distance(s.grid);
      side.append(el("p", "td-dist", `Distance to goal: ${d === Infinity ? "cut off" : d + " tiles"} · round ${Math.min(s.round, ROUNDS)} of ${ROUNDS}`));
      const hand = el("div", "td-hand");
      hand.setAttribute("role", "group");
      hand.setAttribute("aria-label", "Your tiles");
      s.hands[0].forEach((t, h) => {
        const b = el("button", "td-tile" + (h === selected ? " on" : ""));
        b.type = "button";
        b.append(tileSvg(t));
        b.setAttribute("aria-label", `Select ${tileName(t)} tile`);
        b.setAttribute("aria-pressed", String(h === selected));
        b.disabled = !live;
        b.addEventListener("click", () => {
          selected = h;
          draw();
        });
        hand.append(b);
      });
      side.append(
        el("strong", "", s.broken[0] ? "Your tool is broken: you can only discard." : "Your tiles: pick one, then a glowing cell"),
        hand,
      );
      const table = el("div", "td-worlds");
      table.append(el("strong", "", "Who could be the saboteur?"));
      for (const p of [1, 2, 3]) {
        const ok = W.includes(p);
        const tag = W.length === 1 && ok ? "known saboteur" : ok ? "possible" : "known honest";
        table.append(el("div", "td-world " + (ok ? "ok" : "no"), `${MINERS[p]}: ${tag}${s.broken[p] ? " · tool broken" : ""}`));
      }
      side.append(table);
      const log = el("ol", "td-log");
      log.setAttribute("aria-label", "Public move history");
      s.history.forEach((e) => log.append(el("li", "", describeEvent(e))));
      side.append(log);
      wrap.append(grid, side);
      view.board.append(wrap);

      if (ended !== null) {
        view.status(ended === s.sab ? "You win! Saboteur found" : "Wrong miner: you lose");
        view.describe(`${MINERS[s.sab]} was the saboteur. Worlds still consistent when you accused: ${W.map((p) => MINERS[p]).join(", ")}.`);
        return;
      }
      view.status(live ? "Your turn" : "Time to accuse");
      view.describe(`${W.length} of 3 worlds (who is the saboteur) remain consistent with the public history.`);
      if (live) {
        view.button(s.broken[0] ? "Discard a tile" : "Discard selected tile", () => act({ kind: "pass", hand: selected }));
        for (const q of [1, 2, 3])
          if (!s.broken[q] && guilty(s, q)) view.button(`Break ${MINERS[q]}’s tool`, () => act({ kind: "break", target: q }));
      }
      for (const q of [1, 2, 3])
        view.button(`Accuse ${MINERS[q]}`, () => {
          ended = q;
          draw();
        });
    }
    draw();
    return {
      hint() {
        const W = worlds();
        const lead =
          W.length === 1
            ? `Only one world survives: ${MINERS[W[0]]} is the saboteur in every consistent world, so you know it. Accuse.`
            : `${W.length} worlds survive (${W.map((p) => MINERS[p]).join(", ")}), so nobody is known yet.`;
        return `${lead} Knowledge means true in every world consistent with the history. Honest miners never lengthen the tunnel, so the saboteur is identified on the first play that does (or on breaking an innocent tool); until then he is indistinguishable. The saboteur bot is a heuristic that blocks on about a third of its turns.`;
      },
    };
  },
};

// ───────────────────────────── Vote deduction ─────────────────────────────
// Five players A–E, exactly two secretly bad. A world is a bad pair (bitmask); each fact
// of the public history is a constraint on the world.
export const NAMES = ["A", "B", "C", "D", "E"];
export const PAIRS = range(5).flatMap((i) => range(5).filter((j) => j > i).map((j) => (1 << i) | (1 << j)));
const pop = (x) => x.toString(2).split("1").length - 1;
const maskOf = (list) => list.reduce((m, i) => m | (1 << i), 0);
export function holds(f, bad) {
  if (f.kind === "mission") return pop(maskOf(f.team) & bad) >= f.fails;
  if (f.kind === "vote") return (maskOf(f.team) & bad) === 0 || (maskOf(f.rejecters) & bad) === 0;
  if (f.kind === "check") return ((bad >> f.by) & 1) === 1 || (((bad >> f.of) & 1) === 1) === (f.says === "bad");
  return true;
}
export const worldsOf = (facts) => PAIRS.filter((b) => facts.every((f) => holds(f, b)));
// A certificate (a set of facts) proves "x is bad" iff x is bad in every world satisfying it.
export const certifies = (facts, x) => worldsOf(facts).every((b) => (b >> x) & 1);
export function minimalCertificate(facts, x) {
  if (!certifies(facts, x)) return null;
  const subsets = range(1 << facts.length).sort((a, b) => pop(a) - pop(b));
  for (const s of subsets) {
    const chosen = range(facts.length).filter((i) => (s >> i) & 1);
    if (certifies(chosen.map((i) => facts[i]), x)) return chosen;
  }
  return null;
}
export function factText(f) {
  const team = f.team ? f.team.map((i) => NAMES[i]).join("·") : "";
  if (f.kind === "mission") return `Mission by team ${team}: ${f.fails} sabotage card${f.fails === 1 ? "" : "s"}.`;
  if (f.kind === "vote") return `Team ${team} proposed; ${f.rejecters.map((i) => NAMES[i]).join(" and ")} voted reject.`;
  return `${NAMES[f.by]} checked ${NAMES[f.of]} and announced “${f.says}”.`;
}
// A random history that is true of a random bad pair, proves somebody bad, and needs a
// certificate of at least two facts.
export function generateHistory(random) {
  for (;;) {
    const bad = pick(PAIRS, random),
      isBad = (i) => (bad >> i) & 1;
    const facts = [];
    for (let round = 0; round < 5; round++) {
      const team = shuffle(range(5), random).slice(0, round % 2 ? 3 : 2).sort();
      const teamBad = team.filter(isBad).length;
      const rejecters = range(5).filter((i) => !(isBad(i) && teamBad > 0) && random() < 0.4);
      if (rejecters.length) facts.push({ kind: "vote", team, rejecters });
      if (rejecters.length < 3) {
        const fails = teamBad === 0 ? 0 : random() < 0.5 ? teamBad : Math.floor(random() * (teamBad + 1));
        facts.push({ kind: "mission", team, fails });
      }
      if (round === 1 || round === 3) {
        const by = Math.floor(random() * 5),
          of = pick(range(5).filter((i) => i !== by), random);
        const truth = isBad(of) ? "bad" : "good";
        const says = !isBad(by) || random() < 0.3 ? truth : truth === "bad" ? "good" : "bad";
        facts.push({ kind: "check", by, of, says });
      }
    }
    if (facts.length > 11) continue;
    const proven = range(5).filter((x) => certifies(facts, x));
    if (!proven.length || proven.every((x) => minimalCertificate(facts, x).length < 2)) continue;
    return { bad, facts };
  }
}

export const voteDeduction = {
  id: "vote-deduction",
  name: "Vote deduction · prove who is on the bad team",
  source: "catalog/SecretHitler/DeductionCertificate.toml",
  solo: true,
  rules:
    "Five players A–E; two are secretly bad. Good players never sabotage a mission and report checks truthfully; bad players always approve a team that holds a bad player. Mark the facts that prove someone is bad, then accuse: the checker accepts only if your marked facts rule out every world where that player is good.",
  mount(view) {
    styles();
    const { bad, facts } = generateHistory(rng(view.setup?.seed));
    const marked = new Set();
    let verdict = null;
    function draw() {
      view.board.replaceChildren();
      view.clearActions();
      const W = worldsOf([...marked].map((i) => facts[i])),
        all = worldsOf(facts);
      const wrap = el("div", "vd-wrap");
      const list = el("ol", "vd-facts");
      list.setAttribute("aria-label", "Public history; press a fact to mark it");
      facts.forEach((f, i) => {
        const li = el("li");
        const b = el("button", "vd-fact" + (marked.has(i) ? " on" : ""), factText(f));
        b.type = "button";
        b.setAttribute("aria-pressed", String(marked.has(i)));
        b.disabled = verdict !== null;
        b.addEventListener("click", () => {
          marked.has(i) ? marked.delete(i) : marked.add(i);
          draw();
        });
        if (verdict?.min?.includes(i)) li.classList.add("cert");
        li.append(b);
        list.append(li);
      });
      const side = el("div", "vd-side");
      side.append(el("strong", "", `Bad pairs allowed by your ${marked.size} marked fact${marked.size === 1 ? "" : "s"}: ${W.length} of 10`));
      const pairs = el("div", "vd-pairs");
      for (const b of PAIRS) {
        const names = range(5).filter((i) => (b >> i) & 1).map((i) => NAMES[i]).join("+");
        const span = el("span", "vd-pair" + (W.includes(b) ? " ok" : "") + (verdict && b === bad ? " truth" : ""), names);
        span.setAttribute("aria-label", `${names}: ${W.includes(b) ? "possible" : "ruled out"}`);
        pairs.append(span);
      }
      side.append(pairs);
      const tally = el("div", "vd-tally");
      for (const x of range(5)) tally.append(el("span", "", `${NAMES[x]} bad in ${W.filter((b) => (b >> x) & 1).length}/${W.length}`));
      side.append(tally);
      wrap.append(list, side);
      view.board.append(wrap);
      if (verdict) {
        view.status(verdict.title);
        view.describe(verdict.text);
        return;
      }
      view.status("Mark facts, then accuse");
      view.describe(`The full history leaves ${all.length} possible bad pair${all.length === 1 ? "" : "s"}.`);
      for (const x of range(5)) view.button(`Accuse ${NAMES[x]}`, () => accuse(x));
      if (marked.size)
        view.button("Clear marks", () => {
          marked.clear();
          draw();
        });
    }
    function accuse(x) {
      const chosen = [...marked].sort((a, b) => a - b);
      const min = minimalCertificate(facts, x);
      const minText = min ? min.map((i) => "#" + (i + 1)).join(", ") : "";
      if (certifies(chosen.map((i) => facts[i]), x))
        verdict = {
          title: "You win! Proof accepted",
          min,
          text: `Your ${chosen.length} fact${chosen.length === 1 ? "" : "s"} prove ${NAMES[x]} is bad. A minimal certificate has ${min.length}: ${minText}.`,
        };
      else if (min)
        verdict = {
          title: "Right player, proof rejected",
          min,
          text: `${NAMES[x]} is bad in every consistent world, but your marked facts still allow a world where ${NAMES[x]} is good. A minimal certificate: ${minText}.`,
        };
      else {
        const w = worldsOf(facts).find((b) => !((b >> x) & 1));
        const pair = range(5).filter((i) => (w >> i) & 1).map((i) => NAMES[i]).join("+");
        verdict = { title: "Not proved: you lose", min: null, text: `${NAMES[x]} could be good: the bad pair ${pair} fits every fact.` };
      }
      draw();
    }
    draw();
    return {
      hint() {
        const proven = range(5).filter((x) => certifies(facts, x));
        const x = proven[0],
          min = minimalCertificate(facts, x);
        return `Each fact is a constraint on the hidden pair, and a player is provably bad when every pair satisfying the facts contains them. Here ${proven.map((i) => NAMES[i]).join(" and ")} ${proven.length === 1 ? "is" : "are"} bad in all consistent worlds; ${min.length} well-chosen facts suffice for ${NAMES[x]}. Sabotage cards force bad players onto a team; a reject vote matters only when the team holds a bad player, since then the rejecter must be good.`;
      },
    };
  },
};

// ───────────────────────────── Night swap ─────────────────────────────
// Positions 0–2 are players (0 = you), 3–5 the centre. The night is a fixed pipeline of
// permutations: the Peeker looks (another player's card or two centre cards), the Thief
// swaps cards with another player and looks, the Switcher swaps the other two players.
export const ROLES = ["shadow", "peeker", "thief", "switcher", "plain"];
export const LABEL = { shadow: "Shadow", peeker: "Peeker", thief: "Thief", switcher: "Switcher", plain: "Plain" };
export const DECK = ["shadow", "shadow", "peeker", "thief", "switcher", "plain"];
export const SEATS = ["You", "Player 2", "Player 3", "Centre 1", "Centre 2", "Centre 3"];
const CENTRE_PAIRS = [[3, 4], [3, 5], [4, 5]];
const others = (p) => [0, 1, 2].filter((q) => q !== p);
export function deals() {
  const out = new Set();
  const rec = (rest, acc) => {
    if (!rest.length) return out.add(acc.join());
    rest.forEach((r, i) => rec(rest.filter((_, j) => j !== i), [...acc, r]));
  };
  rec(DECK, []);
  return [...out].map((s) => s.split(","));
}
export function simulate({ deal, peek, steal }) {
  const cards = deal.slice(),
    acts = {};
  const peeker = deal.indexOf("peeker");
  if (peeker < 3) {
    const look = peek < 2 ? [others(peeker)[peek]] : CENTRE_PAIRS[peek - 2];
    acts[peeker] = { look, saw: look.map((i) => cards[i]) };
  }
  const thief = deal.indexOf("thief");
  if (thief < 3) {
    const t = others(thief)[steal];
    [cards[thief], cards[t]] = [cards[t], cards[thief]];
    acts[thief] = { target: t, got: cards[thief] };
  }
  const sw = deal.indexOf("switcher");
  if (sw < 3) {
    const [a, b] = others(sw);
    [cards[a], cards[b]] = [cards[b], cards[a]];
    acts[sw] = { pair: [a, b] };
  }
  // A truthful report: starting card plus what you did and saw.
  const reports = [0, 1, 2].map((p) => JSON.stringify({ role: deal[p], act: acts[p] || null }));
  return { final: cards, reports };
}
export function allWorlds() {
  const out = [];
  for (const deal of deals()) {
    const peeks = deal.indexOf("peeker") < 3 ? range(5) : [0];
    const steals = deal.indexOf("thief") < 3 ? [0, 1] : [0];
    for (const peek of peeks) for (const steal of steals) out.push({ deal, peek, steal, ...simulate({ deal, peek, steal }) });
  }
  return out;
}
// Worlds matching the reports (yours is always true). With liar = true, one of the other
// two players may have lied, but only a player who started as a Shadow lies.
export function consistentNights(worlds, reports, liar) {
  return worlds.filter((w) => {
    if (w.reports[0] !== reports[0]) return false;
    const off = [1, 2].filter((p) => w.reports[p] !== reports[p]);
    return !off.length || (liar && off.length === 1 && w.deal[off[0]] === "shadow");
  });
}
export const determined = (worlds) =>
  range(6).map((i) => (worlds.every((w) => w.final[i] === worlds[0].final[i]) ? worlds[0].final[i] : null));
export function nightPuzzle(worlds, random, liar) {
  for (;;) {
    const w = pick(worlds, random);
    const reports = w.reports.slice();
    let liarSeat = null;
    if (liar) {
      const shadows = [1, 2].filter((p) => w.deal[p] === "shadow");
      if (!shadows.length) continue;
      liarSeat = pick(shadows, random);
      // The liar copies a report that some non-Shadow could have made in that seat.
      const fakes = worlds.filter((v) => v.deal[liarSeat] !== "shadow" && v.deal[liarSeat] !== w.deal[0]);
      reports[liarSeat] = pick(fakes, random).reports[liarSeat];
    }
    return { world: w, reports, liarSeat };
  }
}
export function reportText(p, key) {
  const { role, act } = JSON.parse(key);
  const head = `${SEATS[p]}: “I started as ${LABEL[role]}.`;
  if (!act) return head + " I did nothing at night.”";
  if (act.look) return `${head} I looked at ${act.look.map((i) => SEATS[i]).join(" and ")} and saw ${act.saw.map((r) => LABEL[r]).join(" and ")}.”`;
  if (act.target !== undefined) return `${head} I swapped my card with ${SEATS[act.target]} and got ${LABEL[act.got]}.”`;
  return `${head} I swapped the cards of ${act.pair.map((i) => SEATS[i]).join(" and ")}.”`;
}

export const nightSwap = {
  id: "night-swap",
  name: "Night swap · who holds which role at dawn?",
  source: "catalog/Werewolf/RoleIdentifiability.toml",
  solo: true,
  rules:
    "Six cards (2 Shadow, Peeker, Thief, Switcher, Plain): one to each of three players, three face down in the centre. At night the Peeker looks, then the Thief swaps with another player and looks, then the Switcher swaps the other two players' cards. Read the reports and name each player's card at dawn, or say it can't be determined.",
  mount(view) {
    styles();
    const random = rng(view.setup?.seed),
      worlds = allWorlds();
    let liar = false,
      puzzle,
      answers,
      checked;
    const fresh = () => {
      puzzle = nightPuzzle(worlds, random, liar);
      answers = ["", "", ""];
      checked = false;
    };
    fresh();
    const consistent = () => consistentNights(worlds, puzzle.reports, liar);
    function draw() {
      view.board.replaceChildren();
      view.clearActions();
      const W = consistent(),
        known = determined(W);
      const wrap = el("div", "ns-wrap");
      const mode = el("button", "ns-mode", liar ? "Mode: one Shadow may lie · switch to all truthful" : "Mode: everyone truthful · switch to one possible liar");
      mode.type = "button";
      mode.setAttribute("aria-pressed", String(liar));
      mode.addEventListener("click", () => {
        liar = !liar;
        fresh();
        view.say(liar ? "New night: one Shadow may be lying." : "New night: everyone tells the truth.");
        draw();
      });
      wrap.append(mode);
      const reps = el("ul", "ns-reports");
      puzzle.reports.forEach((r, p) => reps.append(el("li", "", reportText(p, r))));
      wrap.append(reps);
      const form = el("div", "ns-answers");
      [0, 1, 2].forEach((p) => {
        const label = el("label", "ns-answer");
        label.append(el("span", "", `${SEATS[p]} at dawn`));
        const sel = el("select");
        sel.disabled = checked;
        for (const [v, t] of [["", "choose…"], ...ROLES.map((r) => [r, LABEL[r]]), ["?", "Can't be determined"]]) {
          const o = el("option", "", t);
          o.value = v;
          o.selected = answers[p] === v;
          sel.append(o);
        }
        sel.addEventListener("change", () => {
          answers[p] = sel.value;
          draw();
          view.board.querySelectorAll("select")[p]?.focus();
        });
        label.append(sel);
        if (checked) {
          const truth = known[p] ?? "?";
          const ok = answers[p] === truth;
          label.append(el("span", ok ? "ns-ok" : "ns-bad", ok ? "✓ right" : `✗ ${truth === "?" ? "can't be determined" : LABEL[truth]}`));
        }
        form.append(label);
      });
      wrap.append(form);
      if (checked) {
        const table = el("div", "ns-dawn");
        range(6).forEach((i) =>
          table.append(el("span", known[i] ? "fixed" : "", `${SEATS[i]}: ${known[i] ? LABEL[known[i]] : "?"} (actually ${LABEL[puzzle.world.final[i]]})`)),
        );
        wrap.append(table);
      }
      view.board.append(wrap);
      if (checked) {
        const right = [0, 1, 2].every((p) => answers[p] === (known[p] ?? "?"));
        view.status(right ? "You win! Every player read correctly" : "Not quite: see the corrections");
        view.describe(
          `${W.length} night${W.length === 1 ? " fits" : "s fit"} the reports.` +
            (puzzle.liarSeat !== null ? ` ${SEATS[puzzle.liarSeat]} was lying.` : liar ? " Nobody lied this time." : ""),
        );
        return;
      }
      view.status("Deduce the dawn cards");
      view.describe("Pick a card or “Can't be determined” for each player, then check.");
      const go = view.button("Check my answers", () => {
        checked = true;
        draw();
      });
      go.disabled = answers.some((a) => !a);
    }
    draw();
    return {
      hint() {
        const W = consistent(),
          known = determined(W);
        const fixed = range(6).filter((i) => known[i]).map((i) => SEATS[i]).join(", ");
        const base = liar
          ? "With a possible liar, list every night that fits the honest reports (the liar must have started as a Shadow); a card is known only if it is the same in all of them."
          : "Everyone told the truth, so the three starting cards and every swap are known: replay look → steal → switch in order. Checked by enumeration: every player's dawn card is then determined; only centre cards nobody saw stay uncertain.";
        return `${base} Right now ${W.length} night${W.length === 1 ? " fits" : "s fit"}, and these positions are determined: ${fixed || "none"}.`;
      },
    };
  },
};

export const games = [tunnelDeduction, voteDeduction, nightSwap];
