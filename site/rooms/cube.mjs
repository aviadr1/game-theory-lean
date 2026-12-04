// Cube puzzles: the 3×3×3 and 2×2×2 cube, played on an unfolded net.
// The rules and solvers are pure functions in cube-core.mjs; this file only draws.
import { el, useStyles } from "./kit.mjs";
import * as C from "./cube-core.mjs";

const COLOURS = ["yellow", "orange", "green", "white", "red", "blue"]; // U R F D L B
const FACE_NAME = { U: "Up", R: "Right", F: "Front", D: "Down", L: "Left", B: "Back" };
const say = (moves) => moves.map(C.pretty).join(" ");

// One live keyboard handler for whichever cube is on the board (replaced on every mount).
let keyHandler = null;

// ---- Drawing ----
function drawNet(stickers, n, marked) {
  // Net cells: U above F; L F R B in the middle band; D below F.
  const place = { U: [0, 1], L: [1, 0], F: [1, 1], R: [1, 2], B: [1, 3], D: [2, 1] };
  const net = el("div", "cube-net");
  net.style.setProperty("--n", n);
  const cells = n === 3 ? [0, 1, 2, 3, 4, 5, 6, 7, 8] : [0, 2, 6, 8];
  for (const [face, [row, col]] of Object.entries(place)) {
    const k = C.FACES.indexOf(face);
    const box = el("div", "cube-face");
    box.style.gridRow = `${row * n + 1} / span ${n}`;
    box.style.gridColumn = `${col * n + 1} / span ${n}`;
    const names = cells.map((c) => COLOURS[stickers[k * 9 + c]]);
    box.setAttribute("role", "img");
    box.setAttribute("aria-label", `${FACE_NAME[face]} face, row by row: ${names.join(", ")}`);
    for (const c of cells) {
      const s = el("span", "cube-sticker c-" + COLOURS[stickers[k * 9 + c]]);
      if (marked.has(k * 9 + c)) s.classList.add("cube-marked");
      box.append(s);
    }
    if (n === 3) box.append(el("b", "cube-face-label", face));
    net.append(box);
  }
  return net;
}

function drawIso(stickers, n, marked) {
  const NS = "http://www.w3.org/2000/svg";
  const a = Math.sqrt(3) / 2;
  const svg = document.createElementNS(NS, "svg");
  svg.setAttribute("viewBox", `-0.1 -0.1 ${2 * a * n + 0.2} ${2 * n + 0.2}`);
  svg.setAttribute("class", "cube-iso");
  svg.setAttribute("aria-hidden", "true");
  const pt = (x, y, z) => [a * x + a * z, 0.5 * n + 0.5 * x - 0.5 * z + y];
  const cells = n === 3 ? [0, 1, 2] : [0, 2];
  const quad = (corners, sticker) => {
    const p = document.createElementNS(NS, "polygon");
    p.setAttribute("points", corners.map((c) => pt(...c).map((v) => v.toFixed(3)).join(",")).join(" "));
    p.setAttribute("class", "c-" + COLOURS[stickers[sticker]] + (marked.has(sticker) ? " cube-marked" : ""));
    svg.append(p);
  };
  cells.forEach((rr, r) =>
    cells.forEach((cc, c) => {
      const idx = rr * 3 + cc;
      // Front face (z = 0), right face (x = n), up face (y = 0).
      quad([[c, r, 0], [c + 1, r, 0], [c + 1, r + 1, 0], [c, r + 1, 0]], 18 + idx);
      quad([[n, r, c], [n, r, c + 1], [n, r + 1, c + 1], [n, r + 1, c]], 9 + idx);
      quad([[c, 0, n - r], [c + 1, 0, n - r], [c + 1, 0, n - r - 1], [c, 0, n - r - 1]], idx);
    }),
  );
  return svg;
}

// ---- A generic cube puzzle ----
// spec: { id, name, source, rules, size, faces, start(), goal(state), info(game), hint(game),
//         cheat?: { label, act(state) }, after?(game, before) }
function cubePuzzle(spec) {
  return {
    id: spec.id,
    name: spec.name,
    source: spec.source,
    rules: spec.rules,
    solo: true,
    mount(view) {
      useStyles(import.meta.url, "cube.css");
      const n = spec.size || 3,
        faces = spec.faces || C.FACES;
      const solvedCheck = n === 2 ? C.cornersSolved : C.isSolved;
      let game;
      function fresh() {
        const scramble = view.setup?.scramble;
        const st = scramble ? { state: C.applyAll(C.solved(), scramble), scramble } : spec.start();
        game = { state: st.state, start: st.state, scramble: st.scramble || [], history: [], states: [], cheats: 0, violations: 0, done: false };
      }
      fresh();
      const won = () => solvedCheck(game.state);

      function turn(m) {
        if (game.done) return;
        const before = game.state;
        game.states.push({ state: before, violations: game.violations });
        game.history.push(m);
        game.state = C.apply(before, m);
        spec.after?.(game, before);
        let msg = `Turned ${C.pretty(m)}.`;
        if (won()) {
          game.done = true;
          msg = `Solved in ${game.history.length} turn${game.history.length === 1 ? "" : "s"}.`;
        }
        view.say(msg);
        draw();
      }
      function undo() {
        if (!game.history.length || game.done) return;
        const m = game.history.pop();
        ({ state: game.state, violations: game.violations } = game.states.pop());
        view.say(`Undid ${C.pretty(m)}.`);
        draw();
      }

      function draw() {
        const stickers = C.facelets(game.state);
        const marked = new Set(spec.marked ? spec.marked(game.state) : []);
        view.board.replaceChildren();
        const wrap = el("div", "cube-wrap");
        wrap.append(drawNet(stickers, n, marked), drawIso(stickers, n, marked));
        const info = el("div", "cube-info");
        info.append(el("p", "cube-count", `Turns: ${game.history.length}`));
        for (const line of spec.info ? spec.info(game) : []) info.append(el("p", "", line));
        const pad = el("div", "cube-pad");
        pad.style.setProperty("--faces", faces.length);
        pad.setAttribute("role", "group");
        pad.setAttribute("aria-label", "Face turns");
        for (const s of ["", "'", "2"])
          for (const f of faces) {
            const m = f + s;
            const b = view.button(C.pretty(m), () => turn(m), pad);
            b.setAttribute("aria-label", `${FACE_NAME[f]} face ${s === "" ? "clockwise" : s === "2" ? "half turn" : "counterclockwise"}`);
            b.disabled = game.done;
          }
        view.board.append(wrap, info, pad);
        view.clearActions();
        const u = view.button("Undo (Z)", undo);
        u.disabled = !game.history.length || game.done;
        if (spec.cheat && !game.done && !C.legal(game.state))
          view.button(spec.cheat.label, () => {
            game.state = spec.cheat.act(game.state);
            game.cheats++;
            game.states = [];
            game.history = [];
            view.say("You peeled and re-stuck stickers. Every invariant is now 0, so the cube can be solved.");
            if (won()) game.done = true;
            draw();
          });
        if (spec.scrambleAgain && !view.setup?.scramble)
          view.button(game.done ? "Scramble again" : "Scramble", () => {
            fresh();
            view.say(`Scrambled: ${say(game.scramble)}`);
            draw();
          });
        view.status(game.done ? (spec.solvedText ? spec.solvedText(game) : "Solved!") : spec.goal);
        view.describe(
          `Keys: ${faces.map((f) => f.toLowerCase()).join(" ")} turn clockwise, with Shift counterclockwise, after 2 a half turn; Z undoes.` +
            (game.scramble.length ? `\nScramble: ${say(game.scramble)}` : ""),
        );
        const open = document.getElementById("strategy");
        const text = document.getElementById("hint-text");
        if (open?.open && text) text.textContent = spec.hint(game);
      }

      if (keyHandler) document.removeEventListener("keydown", keyHandler);
      const board = view.board;
      let half = false; // "2" then a face key gives a half turn
      keyHandler = (e) => {
        if (!board.isConnected || !board.classList.contains(spec.id)) return;
        if (e.ctrlKey || e.metaKey || e.altKey || /^(INPUT|SELECT|TEXTAREA)$/.test(e.target?.tagName)) return;
        const key = e.key.toUpperCase();
        if (key === "2") {
          half = true;
          e.preventDefault();
        } else if (key === "Z") {
          half = false;
          undo();
          e.preventDefault();
        } else if (faces.includes(key)) {
          turn(half ? key + "2" : e.shiftKey ? key + "'" : key);
          half = false;
          e.preventDefault();
        } else half = false;
      };
      document.addEventListener("keydown", keyHandler);
      if (game.scramble.length) view.say(`Scrambled: ${say(game.scramble)}`);
      draw();
      return { hint: () => spec.hint(game) };
    },
  };
}

// ---- The seven puzzles ----
const reverseHint = (game) => {
  const back = C.invert([...game.scramble, ...game.history]);
  if (!back.length) return "";
  return `Undoing the scramble and your turns solves it in ${back.length}: ${say(back)}.`;
};
const piecesHome = (s) =>
  s.cp.filter((v, i) => v === i && s.co[i] === 0).length + s.ep.filter((v, i) => v === i && s.eo[i] === 0).length;

export const cube = cubePuzzle({
  id: "cube",
  name: "3×3 cube · scramble and solve",
  source: "catalog/RubiksCube/GodsNumber.toml",
  rules: "Turn the six faces until every face shows one colour. Use the buttons or the keys U D L R F B (Shift turns backwards).",
  goal: "Solve the cube",
  scrambleAgain: true,
  start: () => {
    const scramble = C.scramble(25);
    return { state: C.applyAll(C.solved(), scramble), scramble };
  },
  info: (g) => [`Pieces home: ${piecesHome(g.state)} / 20`],
  hint: (g) =>
    `${reverseHint(g)} That is not optimal: God's number is 20, so every position can be solved in at most 20 face turns ` +
    "(Rokicki, Kociemba, Davidson and Dethridge 2010, by computer). This page has no optimal 3×3 solver; for a human method, " +
    "build the white cross on the bottom, then the corners and middle layer, then the top.",
  solvedText: (g) => `Solved! ${g.history.length} turns`,
});

export const pocketCube = cubePuzzle({
  id: "cube-2",
  name: "2×2×2 cube · scramble and solve",
  source: "catalog/RubiksCube/PocketGodsNumber.toml",
  rules: "Turn the up, right and front faces until every face shows one colour. The back-left-bottom piece never moves, so these three faces are enough.",
  size: 2,
  faces: ["U", "R", "F"],
  goal: "Solve the cube",
  scrambleAgain: true,
  start: () => {
    const scramble = C.scramble(15, Math.random, ["U", "R", "F"]);
    return { state: C.applyAll(C.solved(), scramble), scramble };
  },
  hint: (g) => {
    const { distance, move } = C.pocketAdvice(g.state);
    return (
      (distance
        ? `Optimal: ${distance} more turn${distance === 1 ? "" : "s"}; ${C.pretty(move)} is a best next turn. `
        : "Already solved. ") +
      "This is exact: the page searched all 3,674,160 positions breadth-first. That search also finds that no position needs more than 11 turns, God's number for this cube."
    );
  },
  solvedText: (g) => `Solved! ${g.history.length} turns`,
});

export const superflipCube = cubePuzzle({
  id: "cube-superflip",
  name: "3×3 cube · undo the superflip",
  source: "catalog/RubiksCube/SuperflipTwenty.toml",
  rules: "Every edge piece sits in its home flipped over, and everything else is solved. Turn the faces until every face shows one colour.",
  goal: "Unflip every edge",
  start: () => ({ state: C.superflip() }),
  info: (g) => [`Flipped edges: ${g.state.eo.filter(Boolean).length} of 12`],
  hint: (g) => {
    const path = C.SUPERFLIP_20,
      h = g.history;
    const onPath = h.length <= path.length && h.every((m, i) => m === path[i]);
    const lead =
      "The superflip needs 20 face turns (Reid 1995), and since God's number is 20, no position needs more. " +
      `A 20-turn solution: ${say(path)}. `;
    if (onPath && h.length === path.length) return lead + "You followed it all the way: solved in the minimum.";
    if (onPath) return lead + `You have done ${h.length}; next turn: ${C.pretty(path[h.length])}.`;
    return lead + `You have left that path: undo ${h.length} turn${h.length === 1 ? "" : "s"} (or press New match) and follow it from the start.`;
  },
  solvedText: (g) => `Solved in ${g.history.length}! (20 is optimal)`,
});

const peeled = {
  rules: "Someone peeled stickers off this cube and stuck them back wrongly. Try to solve it with ordinary face turns, and watch the number that never changes.",
  goal: "Try to solve it",
  solvedText: (g) => (g.cheats ? "Solved, after re-sticking" : "Solved!"),
};

export const edgeFlipCube = cubePuzzle({
  ...peeled,
  id: "cube-edge-flip",
  name: "3×3 cube · one flipped edge",
  source: "catalog/RubiksCube/SingleEdgeFlip.toml",
  start: () => ({ state: C.singleEdgeFlip() }),
  info: (g) => [`Edge flips added up, mod 2: ${C.edgeFlipSum(g.state)} (a solved cube has 0)`],
  cheat: { label: "Re-stick the up-front edge", act: C.restick.flipUF },
  hint: () =>
    "Impossible with face turns. Give each edge a flip of 0 or 1. U, D, L and R flip no edges; F and B flip exactly four. " +
    "So the total number of flips stays even after every turn. This cube starts with one flipped edge, an odd total, " +
    "and the solved cube has 0. That is the challenge's theorem: no sequence of turns reaches it.",
});

export const cornerTwistCube = cubePuzzle({
  ...peeled,
  id: "cube-corner-twist",
  name: "3×3 cube · one twisted corner",
  source: "catalog/RubiksCube/SingleCornerTwist.toml",
  start: () => ({ state: C.singleCornerTwist() }),
  info: (g) => [`Corner twists added up, mod 3: ${C.cornerTwistSum(g.state)} (a solved cube has 0)`],
  cheat: { label: "Re-stick the up-right-front corner", act: C.restick.untwistURF },
  hint: () =>
    "Impossible with face turns. Give each corner a twist of 0, 1 or 2. Every quarter turn twists the four corners it moves by 1, 2, 1, 2 " +
    "(or not at all for U and D), adding 6 ≡ 0 mod 3. So the total twist mod 3 never changes. Here it is 1, and the solved cube has 0.",
});

export const edgeSwapCube = cubePuzzle({
  ...peeled,
  id: "cube-edge-swap",
  name: "3×3 cube · two swapped edges",
  source: "catalog/RubiksCube/TwoEdgeSwap.toml",
  start: () => ({ state: C.twoEdgeSwap() }),
  info: (g) => {
    const e = C.parity(g.state.ep),
      c = C.parity(g.state.cp);
    const word = (p) => (p ? "odd" : "even");
    return [`Edge order: ${word(e)} · corner order: ${word(c)} · ${e === c ? "equal" : "different (a solved cube has them equal)"}`];
  },
  cheat: {
    label: "Swap back the up-front and up-right edges",
    act: C.restick.swapUFUR,
  },
  hint: () =>
    "Impossible with face turns. A quarter turn cycles four corners and four edges, an odd permutation of each. " +
    "So every turn changes both parities together, and they stay equal. Swapping only two edges makes the edges odd and the corners even.",
});

const DR = 4; // the down-right edge slot (Problems/RubiksCube/PreserveCrossEdge.lean)
const drHome = (s) => s.ep[DR] === DR && s.eo[DR] === 0;
export const crossEdgeCube = cubePuzzle({
  id: "cube-cross",
  name: "3×3 cube · keep the white cross edge",
  source: "catalog/RubiksCube/PreserveCrossEdge.toml",
  rules: "White is on the bottom and the outlined white-orange edge (down-right) is already in place. Solve the cube without ever moving that edge out of its slot.",
  goal: "Solve, keeping the edge home",
  scrambleAgain: true,
  start: () => {
    const scramble = C.scramble(25, Math.random, ["U", "F", "L", "B"]);
    return { state: C.applyAll(C.solved(), scramble), scramble };
  },
  marked: (s) => {
    const at = s.ep.indexOf(DR);
    return C.edgeFacelet[at];
  },
  after: (g, before) => {
    if (drHome(before) && !drHome(g.state)) g.violations++;
  },
  info: (g) => [
    drHome(g.state) ? "Outlined edge: home" : "Outlined edge: out of its slot!",
    `Times it left: ${g.violations}`,
  ],
  hint: (g) => {
    const lead =
      "Any turn of U, F, L or B leaves the down-right slot alone (the challenge states this for F2, the move that drops a front petal into the cross). " +
      "Any R or D turn moves it out (that counts). A commutator such as R U R′ U′ brings it back afterwards, since U never touches it while it waits at front-right, " +
      "but for a clean score use U, F, L and B only: the scramble used only those, so they are enough. ";
    const back = C.invert([...g.scramble, ...g.history]);
    const safe = back.every((m) => !"RD".includes(m[0]));
    return lead + (safe && back.length ? `Undo the scramble without touching R or D: ${say(back)}.` : reverseHint(g));
  },
  solvedText: (g) => (g.violations ? `Solved, but the edge left ${g.violations}×` : "Solved, edge never moved!"),
});

export const cubeGames = [cube, pocketCube, superflipCube, edgeFlipCube, cornerTwistCube, edgeSwapCube, crossEdgeCube];

// One-line learning objective shown under each puzzle's name in the room.
const purposes = {
  cube: "Scramble and solve. Every position is at most 20 face turns from solved.",
  "cube-2": "Solve the 2×2×2. The hint shows the exact turns left, and no position needs more than 11.",
  "cube-superflip": "Undo the superflip, the famous position that needs all 20 face turns.",
  "cube-edge-flip": "Try to fix one flipped edge, and watch the parity that makes it impossible.",
  "cube-corner-twist": "Try to untwist one corner, and watch the twist total stay at 1 modulo 3.",
  "cube-edge-swap": "Try to swap two edges back, and see why edge and corner parity must agree.",
  "cube-cross": "Solve the cube without ever moving the white cross edge out of its slot.",
};
for (const g of cubeGames) g.purpose = purposes[g.id];
