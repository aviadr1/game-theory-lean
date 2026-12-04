import { coordinates, sizes, names, emptyBoard, top, sizeOf, pieceFor, legalMoves, play,
  winningLine, outcome, recommend, describe, reason } from "./gobblet-game.mjs";

const el = (id) => document.getElementById(id);
const hint = el("gob-hint-text");
const history = [];
let board, humanFirst, winner, moves, sources;
let selected = null, suggested = null, dragging = false;

function token(size, yours) {
  const piece = document.createElement("span");
  piece.className = "gob-piece " + names[size] + (yours ? " yours" : "");
  piece.setAttribute("aria-hidden", "true");
  return piece;
}

function sourceControl(button, source) {
  button.addEventListener("dragstart", (event) => {
    if (!sources.has(source) || winner !== null) {
      event.preventDefault();
      return;
    }
    event.dataTransfer.effectAllowed = "move";
    event.dataTransfer.setData("text/plain", String(source));
    const piece = button.querySelector(".gob-piece");
    if (piece) event.dataTransfer.setDragImage(piece, piece.offsetWidth / 2, piece.offsetHeight / 2);
    dragging = true;
    pickUp(source);
  });
  button.addEventListener("dragend", () => {
    if (!dragging) return;
    dragging = false;
    pickUp(null);
  });
}

const reserve = sizes.map((size) => {
  const button = document.createElement("button");
  button.type = "button";
  button.className = "gob-slot";
  const pair = document.createElement("span");
  pair.className = "gob-pair";
  pair.append(token(size, true), token(size, true));
  const label = document.createElement("span");
  label.className = "gob-size-label";
  label.textContent = names[size];
  const count = document.createElement("span");
  count.className = "gob-count";
  button.append(pair, label, count);
  button.addEventListener("click", () => pickUp(selected === size ? null : size));
  sourceControl(button, size);
  el("gob-tray").append(button);
  return button;
});

const cells = coordinates.map((name, to) => {
  const button = document.createElement("button");
  button.type = "button";
  button.className = "gob-cell";
  const coord = document.createElement("small");
  coord.textContent = name;
  const owner = document.createElement("span");
  owner.className = "gob-owner";
  button.append(coord, owner);
  button.addEventListener("click", () => {
    const move = destination(to);
    if (move) place(move);
    else if (sources.has(to)) pickUp(selected === to ? null : to);
  });
  sourceControl(button, to);
  button.addEventListener("dragover", (event) => {
    if (dragging && destination(to)) {
      event.preventDefault();
      event.dataTransfer.dropEffect = "move";
    }
  });
  button.addEventListener("drop", (event) => {
    if (!dragging) return;
    event.preventDefault();
    dragging = false;
    const move = destination(to);
    if (move) place(move);
    else pickUp(null);
  });
  el("gob-grid").append(button);
  return button;
});

function destination(to) {
  return moves.find((move) => move.source === selected && move.to === to);
}

function pickUp(source) {
  selected = source;
  suggested = null;
  hint.textContent = "";
  drawSelection();
}

function drawSelection() {
  reserve.forEach((button, i) => button.setAttribute("aria-pressed", selected === sizes[i]));
  cells.forEach((cell, i) => {
    const target = Boolean(destination(i));
    const movable = sources.has(i);
    cell.disabled = !target && !movable;
    cell.classList.toggle("gob-target", target);
    cell.classList.toggle("gob-picked", selected === i);
    cell.classList.toggle("gob-hint", suggested?.to === i);
    const action = target ? "Place here" : selected === i ? "Put back" : movable ? "Pick up" : "";
    cell.setAttribute("aria-label", [cell.title, action].filter(Boolean).join(". "));
    if (movable && !target) cell.setAttribute("aria-pressed", selected === i);
    else cell.removeAttribute("aria-pressed");
  });
  const held = selected !== null;
  el("gob-cancel").hidden = !held;
  const hand = el("gob-hand");
  if (winner !== null) hand.textContent = "";
  else if (!held) hand.textContent = "Pick a piece from your reserve or the board.";
  else {
    const origin = typeof selected === "number" ? " from " + coordinates[selected] : "";
    hand.textContent = names[sizeOf(board, selected)] + " piece" + origin + " selected. Tap a marked square.";
  }
}

function advance(first, move) {
  const who = first === humanFirst ? "You" : "The computer";
  const caption = who + " " + describe(board, move, { past: true }) + ".";
  history.push({ board, first, caption, why: reason(board, first, move) });
  board = play(board, first, move);
  winner = outcome(board, first);
}

function place(move) {
  advance(humanFirst, move);
  if (winner === null) advance(!humanFirst, recommend(board, !humanFirst));
  render();
  const next = [...reserve, ...cells].find((b) => !b.disabled) || el("gob-back");
  next.focus({ preventScroll: true });
}

function render() {
  moves = winner === null ? legalMoves(board, humanFirst) : [];
  sources = new Set(moves.map((move) => move.source));
  const last = history.at(-1);
  const line = winner === null ? [] : winningLine(board, winner);
  el("gob-position").textContent = winner === null
    ? "Your turn. " + (last?.caption ?? "You open on an empty board.")
    : (winner === humanFirst ? "You win! " : "Computer wins. ") + line.map((i) => coordinates[i]).join("–") + " makes three in a row. " + last.caption;
  reserve.forEach((button, i) => {
    const size = sizes[i];
    const remaining = 2 - board.filter((pile) => pile.includes(pieceFor(size, humanFirst))).length;
    button.dataset.remaining = remaining;
    button.querySelector(".gob-count").textContent = "×" + remaining;
    button.setAttribute("aria-label", names[size] + ", " + remaining + " in reserve");
    button.disabled = !sources.has(size);
    button.draggable = !button.disabled;
  });
  cells.forEach((cell, i) => {
    const stack = board[i];
    const piece = top(stack);
    cell.querySelector(".gob-piece")?.remove();
    const yours = piece && piece === pieceFor(piece, humanFirst);
    cell.querySelector(".gob-owner").textContent = piece ? (yours ? "You" : "CPU") : "";
    if (piece) cell.append(token(piece.toLowerCase(), yours));
    const label = (p) => (p === pieceFor(p, humanFirst) ? "Your " : "Computer’s ") + names[p.toLowerCase()];
    cell.title = coordinates[i] + " · " + ([...stack].reverse().map(label).join(" over ") || "empty");
    cell.draggable = sources.has(i);
    cell.classList.toggle("gob-win", line.includes(i));
  });
  el("gob-hint").disabled = winner !== null;
  el("gob-back").disabled = !history.some((step) => step.first === humanFirst);
  el("gob-history").replaceChildren(...history.map((step) => {
    const li = document.createElement("li");
    li.textContent = step.caption + " " + step.why;
    return li;
  }));
  dragging = false;
  pickUp(null);
}

export function startGobblers() {
  humanFirst = document.querySelector('input[name="gob-opener"]:checked').value === "human";
  board = emptyBoard();
  winner = null;
  history.length = 0;
  if (!humanFirst) advance(true, recommend(board, true));
  render();
}

el("gob-hint").addEventListener("click", () => {
  suggested = recommend(board, humanFirst);
  selected = suggested.source;
  const kind = suggested.bound ? "Proved move" : humanFirst ? "Tactical hint" : "Defensive hint";
  hint.textContent = kind + " · " + describe(board, suggested) + ". " + reason(board, humanFirst, suggested);
  drawSelection();
  cells[suggested.to].focus({ preventScroll: true });
});
function cancelPickup() {
  const previous = typeof selected === "number" ? cells[selected] : reserve[sizes.indexOf(selected)];
  pickUp(null);
  previous?.focus({ preventScroll: true });
}
el("gob-cancel").addEventListener("click", cancelPickup);
el("gob-lesson").addEventListener("keydown", (event) => {
  if (event.key === "Escape" && selected !== null) cancelPickup();
});
el("gob-back").addEventListener("click", () => {
  const index = history.findLastIndex((step) => step.first === humanFirst);
  if (index < 0) return;
  board = history[index].board;
  history.length = index;
  winner = null;
  render();
});
el("gob-reset").addEventListener("click", startGobblers);
document.querySelector(".gob-opener").addEventListener("change", startGobblers);
