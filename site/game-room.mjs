import { loadFilmCatalog, renderScreenings } from "./films.mjs";
import { startGobblers } from "./gobblet-lab.mjs";
import {
  standardBoards,
  gridGames,
  coordinate,
  solver,
} from "./board-games.mjs";
import { pileGames } from "./pile-games.mjs";
import { classicBoards } from "./classic-boards.mjs";
import {
  cards,
  handGames,
  poker,
  pokerOptions,
  pokerPolicy,
  pokerResult,
  randomChoice,
  payoffAgainstMix,
} from "./hand-games.mjs";

import { purposes } from "./game-purpose.mjs";
import { roomGroups } from "./rooms/index.mjs";

const $ = (id) => document.getElementById(id);
const select = $("game-choice"),
  opponent = $("opponent"),
  boardView = $("board-cells"),
  actions = $("move-list"),
  details = $("strategy");
const games = new Map(
  [
    { id: "gobblers", name: "Gobblet Gobblers" },
    ...standardBoards,
    ...gridGames,
    ...pileGames,
    ...classicBoards,
    ...handGames,
    poker,
  ].map((g) => [g.id, g]),
);
// Plug-in games (site/rooms/) name their own group and learning objective.
for (const [group, list] of roomGroups)
  for (const game of list) {
    if (games.has(game.id)) throw new Error("Duplicate game id " + game.id);
    games.set(game.id, game);
    purposes[game.id] = [group, game.purpose || ""];
  }
for (const group of [
  "Full matches",
  "Winning strategies",
  "Mixed strategies",
  "Puzzles and principles",
  "Solved practice boards",
  ...roomGroups.map(([group]) => group),
]) {
  const options = document.createElement("optgroup");
  options.label = group;
  for (const game of games.values()) {
    if (purposes[game.id][0] === group)
      options.append(new Option(game.name, game.id));
  }
  select.append(options);
}
let worker, thinking, prediction, predictionDone, lastDisc, lastFlips;
let setup;
const roomIntro = $("room-intro");
const defaultIntro = roomIntro.textContent;
let rounds = 0,
  total = 0,
  record = [];
function recordRound(value, description) {
  rounds++;
  total += value;
  record.push(description);
  record = record.slice(-5);
  $("series").textContent =
    "After " +
    rounds +
    (rounds === 1 ? " round" : " rounds") +
    ", first seat has " +
    total +
    (game === poker ? " net chips" : " total points") +
    ". Recent rounds · " +
    record.join(" / ");
}
const human = () => Number($("human-seat").value);
function cancelSearch() {
  worker?.terminate();
  worker = null;
  thinking = false;
}
function requestAdvice(level, callback) {
  cancelSearch();
  if (!game.searchDepth) {
    callback(choose(board, turn));
    return;
  }
  // Pages versions the worker and its static imports alongside the calling page.
  const url = new URL("./board-worker.mjs", import.meta.url);
  url.search = new URL(import.meta.url).search;
  const current = new Worker(url, { type: "module" });
  worker = current;
  current.onmessage = ({ data }) => {
    if (worker !== current) return;
    cancelSearch();
    callback(data);
  };
  current.onerror = () => {
    if (worker !== current) return;
    cancelSearch();
    callback(game.advice(board, turn, level));
  };
  current.postMessage({ id: game.id, board, turn, level });
}
let game,
  board,
  turn,
  choose,
  over,
  lastAction,
  privateTurn,
  history,
  deal,
  firstChoice,
  computerChoice,
  sourceSquare,
  controller;
const friend = () => opponent.value === "friend";
const opponentMix = () => friend() ? null : setup?.mix?.[human() === 1 ? 1 : 0];
function seat(side) {
  if (game?.solo) return "You";
  return friend()
    ? "Player " + (side === 1 ? "1" : "2")
    : side === human()
      ? "You"
      : "Computer";
}
function action(text, click) {
  const b = document.createElement("button");
  b.type = "button";
  b.textContent = text;
  b.addEventListener("click", click);
  actions.append(b);
  return b;
}
function concealHint() {
  details.open = false;
  $("hint-text").textContent = "";
  boardView.querySelector(".marked")?.classList.remove("marked");
}
// Plug-in games draw themselves; see site/rooms/kit.mjs for the contract.
function mountPlugin() {
  concealHint();
  boardView.replaceChildren();
  actions.replaceChildren();
  boardView.className = "plugin " + game.id;
  boardView.style.removeProperty("--cols");
  for (const id of ["whose-turn", "last-action", "board-description"])
    $(id).textContent = "";
  const view = {
    board: boardView,
    actions,
    friend: friend(),
    setup,
    status: (text) => ($("whose-turn").textContent = text),
    say: (text) => ($("last-action").textContent = text),
    describe: (text) => ($("board-description").textContent = text),
    clearActions: () => actions.replaceChildren(),
    button: (label, onClick, parent = actions) => {
      const b = document.createElement("button");
      b.type = "button";
      b.textContent = label;
      b.addEventListener("click", onClick);
      parent.append(b);
      return b;
    },
  };
  controller = game.mount(view) || {};
  details.hidden = !controller.hint;
}
function reset(keepSeries = false) {
  if (keepSeries !== true) {
    rounds = 0;
    total = 0;
    record = [];
    $("series").textContent = "";
  }
  cancelSearch();
  game = games.get(select.value);
  controller = null;
  prediction = null;
  lastDisc = null;
  lastFlips = [];
  predictionDone = !["mini", "sprouts"].includes(game.id);
  const gobblers = game.id === "gobblers";
  $("gob-lesson").hidden = !gobblers;
  $("gob-seat").hidden = !gobblers;
  $("match-settings").hidden = gobblers;
  $("regular-table").hidden = gobblers;
  if (gobblers) {
    concealHint();
    startGobblers();
    return;
  }
  $("series").hidden = !game.options && game !== poker;
  $("restart-game").textContent =
    game.options || game === poker ? "Next round" : "New match";
  $("seat-setting").hidden = friend() || Boolean(game.solo);
  $("level-setting").hidden = friend() || !game.searchDepth;
  $("match-purpose").textContent = purposes[game.id].join(" · ");
  turn = 1;
  over = false;
  history = "";
  lastAction = "";
  sourceSquare = null;
  firstChoice = null;
  opponent.disabled = Boolean(game.solo);
  if (game.mount) {
    $("series").hidden = true;
    $("seat-setting").hidden = true;
    $("level-setting").hidden = true;
    $("restart-game").textContent = "New match";
    $("match-name").textContent = game.name;
    $("match-rules").textContent = game.rules;
    $("game-source").href =
      "https://github.com/aviadr1/game-theory-lean/blob/main/" + game.source;
    mountPlugin();
    return;
  }
  privateTurn = friend() && game === poker;
  if (game === poker) {
    const first = (rounds === 0 ? setup?.privateRank : undefined) ?? Math.floor(Math.random() * 3);
    const other = [0, 1, 2].filter((c) => c !== first);
    deal = [first, other[Math.floor(Math.random() * 2)]];
  } else if (game.options) {
    computerChoice = randomChoice(game, -human(), opponentMix());
  } else {
    board = setup?.heaps ? [...setup.heaps] : game.start();
    choose = game.advice ? game.advice.bind(game) : solver(game);
  }
  $("match-name").textContent = game.name;
  $("match-rules").textContent = game.rules;
  $("game-source").href =
    "https://github.com/aviadr1/game-theory-lean/blob/main/" + game.source;
  if (game === poker && !friend() && human() === -1) {
    pokerMove(Math.random() < pokerPolicy(history, deal[0]) ? 1 : 0);
  } else if (game.options && !friend()) {
    turn = human();
    render();
  } else if (!game.options && game !== poker && predictionDone) {
    advanceBoard();
  } else render();
}
function advanceBoard() {
  if (game.solo || friend() || turn === human() || over) {
    render();
    return;
  }
  thinking = true;
  render();
  requestAdvice($("level").value, (answer) => boardMove(answer.move, true));
  thinking = Boolean(worker);
}
function boardMove(move, computer = false) {
  if (!computer) {
    cancelSearch();
    lastAction = "";
  }
  const flipped = game.flipped?.(board, move, turn) || [];
  lastDisc = move;
  lastFlips = flipped;
  const flips = flipped.length
    ? " Flipped " + flipped.map((i) => game.label(i)).join(", ") + "."
    : "";
  lastAction +=
    (lastAction ? " " : "") +
    seat(turn) +
    " played " +
    game.label(move) +
    "." +
    flips;
  ({ board, turn } = game.play(board, move, turn));
  const result = game.result(board, turn);

  over = result !== null;
  if (over && game.solo)
    $("whose-turn").textContent =
      result === 1
        ? "Four points without a line!"
        : "Line through " + game.line(board).map(game.label).join(" · ");
  else if (over)
    $("whose-turn").textContent =
      result === 0
        ? "Draw"
        : seat(result) + (seat(result) === "You" ? " win!" : " wins!");
  if (over && prediction !== null) {
    lastAction +=
      (prediction === result
        ? " Your prediction held. "
        : " Check your prediction. ") + game.reason;
  }
  sourceSquare = null;
  advanceBoard();
}
function matrixMove(choice) {
  if (friend() && turn === 1) {
    firstChoice = choice;
    turn = -1;
    privateTurn = true;
    render();
    return;
  }
  const a = friend() ? firstChoice : human() === 1 ? choice : computerChoice,
    b = friend() || human() === -1 ? choice : computerChoice,
    payoff = game.payoff(a, b);
  const result =
    game.id === "kicks"
      ? payoff
        ? `Goal · ${payoff} ${payoff === 1 ? "point" : "points"}`
        : "Saved"
      : payoff === 0
        ? "Draw"
        : seat(Math.sign(payoff)) +
          (seat(Math.sign(payoff)) === "You" ? " win!" : " wins!");
  recordRound(payoff, game.options[a] + "–" + game.options[b]);
  $("whose-turn").textContent = result;
  lastAction = `${seat(1)} chose ${game.options[a]}. ${seat(-1)} chose ${game.options[b]}.`;
  if (opponentMix()) lastAction += ` Expected net payoff for your choice: ${payoffAgainstMix(game, human(), opponentMix(), choice)} per round.`;
  over = true;
  render();
}
function pokerMove(option) {
  function perform(index) {
    const action = pokerOptions(history)[index];
    lastAction = seat(turn) + " chose " + action.toLowerCase() + ".";
    history += { Fold: "f", Call: "c", Check: "x", Bet: "b" }[action];
    turn = -turn;
  }
  perform(option);
  if (!friend() && pokerResult(history, deal) === null && turn !== human())
    perform(
      Math.random() < pokerPolicy(history, deal[turn === 1 ? 0 : 1]) ? 1 : 0,
    );
  const result = pokerResult(history, deal);
  if (result !== null) {
    over = true;
    recordRound(
      result,
      [...history]
        .map((a) => ({ x: "check", b: "bet", f: "fold", c: "call" })[a])
        .join("–") +
        " (" +
        (result > 0 ? "+" : "") +
        result +
        ")",
    );
    const who = seat(Math.sign(result)),
      chips = Math.abs(result);
    $("whose-turn").textContent =
      who +
      (who === "You" ? " win " : " wins ") +
      chips +
      (chips === 1 ? " chip" : " chips");
    if (!history.endsWith("f"))
      lastAction += ` Showdown: ${cards[deal[0]]} against ${cards[deal[1]]}.`;
  } else if (friend()) privateTurn = true;
  render();
}
function renderBoard() {
  const moves =
    over || thinking || !predictionDone ? [] : game.moves(board, turn);
  $("board-description").textContent = game.describe
    ? game.describe(board)
    : game.solo
      ? "Select four points."
      : game.id === "chomp"
        ? "Poison at A1 · upper left"
        : game.id === "hex"
          ? "X ↕ top to bottom     O ↔ left to right"
          : game.id === "reversi" || game.id === "go"
            ? "X plays black · O plays white"
            : game.id === "checkers"
              ? "Filled pieces move first · crowns are kings"
              : "X goes first · O goes second";
  if (game.width) {
    const width = game.width,
      size = game.id === "go" ? 25 : game.id === "checkers" ? 64 : board.length;
    boardView.style.setProperty("--cols", width);
    boardView.className = game.id;
    const routes = game.id === "checkers";
    for (let i = 0; i < size; i++) {
      const b = document.createElement("button");
      b.type = "button";
      b.dataset.cell = i;
      b.dataset.owner = board[i];
      if (game.discs && i === lastDisc) b.classList.add("last-disc");
      if (game.discs && lastFlips.includes(i)) b.classList.add("flipped-disc");
      b.style.setProperty("--row", Math.floor(i / width));
      b.textContent = game.tile
        ? game.tile(board, i)
        : board[i] === 1
          ? "X"
          : board[i] === -1
            ? "O"
            : "";
      const coord = coordinate(i, width);
      b.dataset.coordinate = coord;
      b.setAttribute(
        "aria-label",
        coord +
          ", " +
          (game.id === "chomp"
            ? i === 0
              ? "poison"
              : board[i]
                ? "chocolate"
                : "eaten"
            : b.textContent || "empty"),
      );
      if (routes) {
        const destinations = moves.filter(
          (path) => path[0] === sourceSquare && path.at(-1) === i,
        );
        b.disabled = !destinations.length && !moves.some((p) => p[0] === i);
        if (i === sourceSquare) b.setAttribute("aria-pressed", "true");
        b.onclick = () => {
          if (destinations.length === 1) boardMove(destinations[0]);
          else {
            sourceSquare = destinations.length ? sourceSquare : i;
            render();
          }
        };
      } else {
        const move = game.gravity
          ? moves.find((m) => m % width === i % width)
          : i;
        b.disabled = !moves.includes(move);
        b.onclick = () => boardMove(move);
      }
      boardView.append(b);
    }
    if (routes) {
      const paths =
        sourceSquare === null
          ? moves
          : moves.filter((p) => p[0] === sourceSquare);
      for (const path of paths) action(game.label(path), () => boardMove(path));
    } else
      for (const move of moves.filter((m) => m < 0 || m >= size))
        action(game.label(move), () => boardMove(move));
  } else
    for (const move of moves) action(game.label(move), () => boardMove(move));
}
function showTokens(labels, onChoice) {
  boardView.className = "display-tokens";
  for (const [i, label] of labels.entries()) {
    const token = document.createElement(onChoice ? "button" : "span");
    if (onChoice) {
      token.type = "button";
      token.addEventListener("click", () => onChoice(i));
    }
    token.textContent = label;
    boardView.append(token);
  }
}
function render() {
  const hadFocus =
    boardView.contains(document.activeElement) ||
    actions.contains(document.activeElement);
  const oldCell = document.activeElement?.dataset.cell;
  concealHint();
  $("restart-game").disabled = Boolean(
    (game.options || game === poker) && !over,
  );
  boardView.replaceChildren();
  actions.replaceChildren();
  $("board-description").textContent = "";
  details.hidden = over || privateTurn || thinking || !predictionDone;
  if (!over)
    $("whose-turn").textContent =
      seat(turn) === "You" ? "Your turn" : seat(turn) + "’s turn";
  $("last-action").textContent = lastAction;
  if (!predictionDone) {
    renderBoard();
    $("whose-turn").textContent = "Who can force a win?";
    for (const [label, guess] of [
      ["First player", 1],
      ["Second player", -1],
    ]) {
      action(label, () => {
        prediction = guess;
        predictionDone = true;
        advanceBoard();
      });
    }
  } else if (privateTurn) {
    $("board-description").textContent =
      "Pass the device to " + seat(turn) + ".";
    action("Show my turn", () => {
      privateTurn = false;
      render();
    });
  } else if (game === poker) {
    if (!over) {
      $("board-description").textContent =
        "Your private card · " + cards[deal[turn === 1 ? 0 : 1]];
      pokerOptions(history).forEach((label, i) =>
        action(label, () => pokerMove(i)),
      );
    }
  } else if (game.options) {
    $("board-description").textContent = over
      ? lastAction
      : "Choose in secret. Both choices are revealed at the end of the round.";
    if (!over) showTokens(game.options, matrixMove);
    if (!over && opponentMix()) {
      const weights = opponentMix();
      const total = weights.reduce((sum, w) => sum + w, 0);
      $("board-description").textContent = "Computer’s mix: " + game.options.map((name, i) => `${name} ${weights[i]}/${total}`).join(", ");
    }
  } else renderBoard();
  if (game === poker && !over && !privateTurn)
    showTokens([cards[deal[turn === 1 ? 0 : 1]]]);
  if (game.groupPiles) showTokens(board.map((n, i) => `Pile ${i + 1} · ${n}`));
  if (hadFocus) {
    const next =
      boardView.querySelector(`[data-cell="${oldCell}"]:enabled`) ||
      boardView.querySelector("button:enabled") ||
      actions.querySelector("button") ||
      $("restart-game");
    next.focus({ preventScroll: true });
  }
}
function showHint() {
  details.querySelector("summary").textContent = details.open
    ? "Hide strategy hint"
    : "Reveal strategy hint";
  if (!details.open || (!controller && (over || privateTurn))) {
    boardView.querySelector(".marked")?.classList.remove("marked");
    return;
  }
  if (controller) {
    $("hint-text").textContent = controller.hint?.() || "";
    return;
  }
  let hint;
  if (game === poker) {
    const rate = pokerPolicy(history, deal[turn === 1 ? 0 : 1]),
      labels = pokerOptions(history);
    hint =
      rate === 0 || rate === 1
        ? "Choose " + labels[rate] + "."
        : `Mix ${labels[1].toLowerCase()} ${(rate * 3).toFixed(0)} ${rate === 1 / 3 ? "time" : "times"} in three and ${labels[0].toLowerCase()} otherwise.`;
    hint +=
      " This equilibrium uses only your card and the public bets. It protects your average return across deals.";
  } else if (game.options) {
    hint = opponentMix() ? "Expected net payoff per round: " + game.options
      .map((name, i) => `${name} ${payoffAgainstMix(game, human(), opponentMix(), i)}`).join(", ") + "." : game.hint;
  }
  else {
    $("hint-text").textContent = "Checking replies…";
    requestAdvice("strong", (recommendation) => {
      if (!details.open || over || privateTurn) return;
      const outcome = recommendation.score;
      const verdict = game.solo
        ? "This keeps a four-point solution available. "
        : outcome === 1
          ? "This move can force a win. "
          : outcome === 0
            ? "Best play from here draws. "
            : outcome === -1
              ? "Perfect opposition wins from here. "
              : "";
      hint = `${game.label(recommendation.move)}. ${verdict}${recommendation.reason || game.explain?.(board, turn, recommendation.move) || game.reason || ""}`;
      const target = Array.isArray(recommendation.move)
        ? recommendation.move[0]
        : recommendation.move;
      boardView
        .querySelector(`[data-cell="${target}"]`)
        ?.classList.add("marked");
      $("hint-text").textContent = hint;
    });
    return;
  }
  $("hint-text").textContent = hint;
}
details.addEventListener("toggle", showHint);
let filmedProblems = [];
function updateFilms() {
  const panel = $("room-films");
  const active = new URL(location.href).searchParams.get("challenge");
  const matches = filmedProblems.filter(p => new URL(p.play, location.href).searchParams.get("game") === select.value);
  const exact = matches.filter(p => p.id === active);
  panel.open = false;
  panel.hidden = !matches.length;
  const hint = select.value === "gobblers" ? $("gob-lesson").querySelector(".gob-controls") : details;
  hint.after(panel);
  renderScreenings($("room-film-list"), exact.length ? exact : matches, true);
}

select.addEventListener("change", () => {
  const url = new URL(location.href);
  if (setup?.opener) document.querySelector('input[name="gob-opener"][value="computer"]').checked = true;
  setup = undefined;
  roomIntro.textContent = defaultIntro;
  url.searchParams.delete("challenge");
  url.searchParams.set("game", select.value);
  if (location.protocol !== "file:") window.history.replaceState(null, "", url);
  reset();
  updateFilms();
});
for (const control of [opponent, $("human-seat"), $("level")])
  control.addEventListener("change", reset);
$("restart-game").addEventListener("click", () => reset(over));
const params = new URL(location.href).searchParams;
const requested = params.get("game");
if (params.has("challenge")) {
  // Only restore positions registered for this game. Ordinary matches use their own opening.
  select.disabled = true;
  const asset = new URL("./challenge-setups.json", import.meta.url);
  asset.search = new URL(import.meta.url).search;
  try {
    const response = await fetch(asset);
    if (!response.ok) throw new Error("Missing challenge setups");
    const presets = await response.json();
    const preset = presets[params.get("challenge")];
    if (!games.has(requested) || preset?.game !== requested) throw new Error("Unknown position");
    setup = preset;
    roomIntro.textContent = setup.prompt + " ";
    const about = document.createElement("a");
    about.className = "textlink";
    about.href = `c/${params.get("challenge")}/index.html`;
    about.textContent = "About this challenge →";
    roomIntro.append(about);
    if (setup.opener) document.querySelector(`input[name="gob-opener"][value="${setup.opener}"]`).checked = true;
  } catch {
    roomIntro.textContent = "This challenge position is unavailable. Choose a game below to play a standard match.";
  }
  select.disabled = false;
}
select.value = games.has(requested) ? requested : "gobblers";
reset();
// Film discovery is optional so a slow catalog never holds up a move.
loadFilmCatalog().then(({ problems }) => {
  filmedProblems = problems.filter(p => p.play && p.videos.length);
  updateFilms();
}).catch(() => { $("room-films").hidden = true; });
