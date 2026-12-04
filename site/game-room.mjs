import { gridGames, coordinate, solver } from "./board-games.mjs";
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
} from "./hand-games.mjs";

const $ = (id) => document.getElementById(id);
const select = $("game-choice"),
  opponent = $("opponent"),
  boardView = $("board-cells"),
  actions = $("move-list"),
  details = $("strategy");
const games = new Map();
for (const [group, list] of [
  ["Boards", gridGames],
  ["Piles, seeds and paths", pileGames],
  ["Secret choices", [...handGames, poker]],
  ["Larger boards · tactical hints", classicBoards],
]) {
  const options = document.createElement("optgroup");
  options.label = group;
  for (const game of list) {
    games.set(game.id, game);
    options.append(new Option(game.name, game.id));
  }
  select.append(options);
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
  sourceSquare;
const friend = () => opponent.value === "friend";
function seat(side) {
  if (game?.solo) return "You";
  return friend()
    ? "Player " + (side === 1 ? "1" : "2")
    : side === 1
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
function reset() {
  game = games.get(select.value);
  turn = 1;
  over = false;
  history = "";
  lastAction = "";
  sourceSquare = null;
  firstChoice = null;
  opponent.disabled = Boolean(game.solo);
  privateTurn = friend() && game === poker;
  if (game === poker) {
    const first = Math.floor(Math.random() * 3);
    const other = [0, 1, 2].filter((c) => c !== first);
    deal = [first, other[Math.floor(Math.random() * 2)]];
  } else if (game.options) {
    computerChoice = randomChoice(game, -1);
  } else {
    board = game.start();
    choose = game.advice ? game.advice.bind(game) : solver(game);
  }
  $("match-name").textContent = game.name;
  $("match-rules").textContent = game.rules;
  $("game-source").href =
    "https://github.com/aviadr1/game-theory-lean/blob/main/" + game.source;
  render();
}
function boardMove(move) {
  const messages = [];
  function perform(m) {
    messages.push(seat(turn) + " played " + game.label(m) + ".");
    ({ board, turn } = game.play(board, m, turn));
  }
  perform(move);
  while (!friend() && turn === -1 && game.result(board, turn) === null)
    perform(choose(board, turn).move);
  const result = game.result(board, turn);
  lastAction = messages.join(" ");
  over = result !== null;
  if (over && game.solo)
    $("whose-turn").textContent =
      result === 1 ? "Four points!" : "No legal points remain";
  else if (over)
    $("whose-turn").textContent =
      result === 0
        ? "Draw"
        : seat(result) + (seat(result) === "You" ? " win!" : " wins!");
  sourceSquare = null;
  render();
}
function matrixMove(choice) {
  if (friend() && turn === 1) {
    firstChoice = choice;
    turn = -1;
    privateTurn = true;
    render();
    return;
  }
  const a = friend() ? firstChoice : choice,
    b = friend() ? choice : computerChoice,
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
  $("whose-turn").textContent = result;
  lastAction = `${seat(1)} chose ${game.options[a]}. ${seat(-1)} chose ${game.options[b]}.`;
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
  if (!friend() && pokerResult(history, deal) === null && turn === -1)
    perform(Math.random() < pokerPolicy(history, deal[1]) ? 1 : 0);
  const result = pokerResult(history, deal);
  if (result !== null) {
    over = true;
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
  const moves = over ? [] : game.moves(board, turn);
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
        b.disabled = !moves.includes(i);
        b.onclick = () => boardMove(i);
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
  boardView.replaceChildren();
  actions.replaceChildren();
  $("board-description").textContent = "";
  details.hidden = over || privateTurn;
  if (!over)
    $("whose-turn").textContent =
      seat(turn) === "You" ? "Your turn" : seat(turn) + "’s turn";
  $("last-action").textContent = lastAction;
  if (privateTurn) {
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
  if (!details.open || over || privateTurn) {
    boardView.querySelector(".marked")?.classList.remove("marked");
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
  } else if (game.options) hint = game.hint;
  else {
    const recommendation = choose(board, turn),
      outcome = recommendation.score;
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
    boardView.querySelector(`[data-cell="${target}"]`)?.classList.add("marked");
  }
  $("hint-text").textContent = hint;
}
details.addEventListener("toggle", showHint);
select.addEventListener("change", () => {
  const url = new URL(location.href);
  url.searchParams.set("game", select.value);
  if (location.protocol !== "file:") window.history.replaceState(null, "", url);
  reset();
});
opponent.addEventListener("change", reset);
$("restart-game").addEventListener("click", reset);
const requested = new URL(location.href).searchParams.get("game");
select.value = games.has(requested) ? requested : "tic-tac-toe";
reset();
