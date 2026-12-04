import { coordinates, sizes, names, emptyBoard, top, sizeOf, pieceFor, legalMoves, play,
  winningLine, outcome, recommend, describe, reason } from "./gobblet-game.mjs";

const el = (id) => document.getElementById(id);
const opener = el("gob-opener");
const sourceBox = el("gob-source");
const status = el("gob-position");
const hint = el("gob-hint-text");
const history = [];
let board, humanFirst, winner, suggested;

const cells = coordinates.map((name, to) => {
  const button = document.createElement("button");
  button.type = "button";
  button.className = "gob-cell";
  button.addEventListener("click", () => {
    const move = legalMoves(board, humanFirst).find((m) => String(m.source) === sourceBox.value && m.to === to);
    if (!move || winner !== null) return;
    advance(humanFirst, move);
    if (winner === null) advance(!humanFirst, recommend(board, !humanFirst));
    render();
    (winner === null ? sourceBox : el("gob-back")).focus({ preventScroll: true });
  });
  el("gob-grid").append(button);
  return button;
});

function advance(first, move) {
  const who = first === humanFirst ? "You" : "Computer";
  const caption = who + " · " + describe(board, move) + ".";
  history.push({ board, first, caption, why: reason(board, first, move) });
  board = play(board, first, move);
  winner = outcome(board, first);
}

function drawBoard() {
  const destinations = new Set(legalMoves(board, humanFirst)
    .filter((m) => String(m.source) === sourceBox.value).map((m) => m.to));
  const line = winner === null ? [] : winningLine(board, winner);
  cells.forEach((cell, i) => {
    const coord = document.createElement("small");
    coord.textContent = coordinates[i];
    cell.replaceChildren(coord);
    const stack = board[i];
    const label = (piece) => (piece === pieceFor(piece, humanFirst) ? "You" : "CPU") + " " + names[piece.toLowerCase()];
    const piece = top(stack);
    if (piece) {
      const disc = document.createElement("span");
      disc.className = "gob-piece " + names[piece.toLowerCase()];
      disc.classList.toggle("yours", piece === pieceFor(piece, humanFirst));
      disc.textContent = piece === pieceFor(piece, humanFirst) ? "You" : "CPU";
      cell.append(disc);
    }
    const contents = [...stack].reverse().map(label).join(" over ") || "empty";
    cell.setAttribute("aria-label", coordinates[i] + ", " + contents);
    cell.title = coordinates[i] + " · " + contents;
    cell.disabled = winner !== null || !destinations.has(i);
    cell.classList.toggle("gob-win", line.includes(i));
    cell.classList.toggle("gob-hint", suggested?.to === i);
  });
}

function render() {
  suggested = null;
  hint.textContent = "";
  const last = history.at(-1);
  if (winner !== null) {
    status.textContent = (winner === humanFirst ? "You win! " : "Computer wins. ") +
      winningLine(board, winner).map((i) => coordinates[i]).join("–") + " makes three in a row. " + last.caption;
  } else {
    status.textContent = (last ? last.caption + " " : "The board is empty. ") +
      "Your turn. Pick a piece and choose an outlined square.";
  }
  sourceBox.replaceChildren();
  const sources = new Set(legalMoves(board, humanFirst).map((m) => m.source));
  for (const source of [...sizes].reverse().concat(coordinates.map((_, i) => i))) {
    if (!sources.has(source)) continue;
    const rank = names[sizeOf(board, source)];
    const remaining = typeof source === "string" ? 2 - board.filter((pile) => pile.includes(pieceFor(source, humanFirst))).length : 0;
    const label = typeof source === "number" ? "Move " + rank + " from " + coordinates[source]
      : "Place " + rank + " · " + remaining + " in reserve";
    sourceBox.add(new Option(label, source));
  }
  sourceBox.disabled = el("gob-hint").disabled = winner !== null;
  el("gob-back").disabled = !history.some((step) => step.first === humanFirst);
  el("gob-history").replaceChildren(...history.map((step) => {
    const li = document.createElement("li");
    li.textContent = step.caption + " " + step.why;
    return li;
  }));
  drawBoard();
}

function start() {
  humanFirst = opener.value === "human";
  board = emptyBoard();
  winner = null;
  history.length = 0;
  if (!humanFirst) advance(true, recommend(board, true));
  render();
}

el("gob-hint").addEventListener("click", () => {
  suggested = recommend(board, humanFirst);
  sourceBox.value = String(suggested.source);
  const kind = suggested.bound ? "Proved move" : humanFirst ? "Tactical hint" : "Defensive hint";
  hint.textContent = kind + " · " + describe(board, suggested) + ". " + reason(board, humanFirst, suggested);
  drawBoard();
});
sourceBox.addEventListener("change", () => {
  suggested = null;
  hint.textContent = "";
  drawBoard();
});
el("gob-back").addEventListener("click", () => {
  const index = history.findLastIndex((step) => step.first === humanFirst);
  if (index < 0) return;
  board = history[index].board;
  history.length = index;
  winner = null;
  render();
});
el("gob-reset").addEventListener("click", start);
opener.addEventListener("change", start);
start();
