// Shared UI pieces for the "Boards and puzzles · bigger" plug-ins (site/rooms/boards-*.mjs).
// Rules and bots live in plain functions in each module; this file only wires them to the page.
import { el, range } from "./kit.mjs";

export { el, range };

export const letters = (i) => (i < 26 ? String.fromCharCode(65 + i) : "A" + String.fromCharCode(39 + i));
// Board coordinate like the rest of the room: column letter, then row number from the top.
export const coord = (i, cols) => letters(i % cols) + (1 + Math.floor(i / cols));

let mounts = 0;
// True while this mount is still the one on screen (the room re-mounts on "New match").
export function liveness(view, id) {
  const token = String(++mounts);
  view.board.dataset.bdMount = token;
  return () =>
    view.board.dataset.bdMount === token &&
    view.board.classList.contains("plugin") &&
    view.board.classList.contains(id);
}

// Redraw the board and actions, keeping keyboard focus on the same cell or action.
export function redraw(view, draw) {
  const active = document.activeElement;
  const cell = view.board.contains(active) ? active.dataset.cell : undefined;
  const action = view.actions?.contains(active) ? active.textContent : undefined;
  view.board.replaceChildren();
  view.clearActions();
  draw();
  let target = null;
  if (cell !== undefined) target = view.board.querySelector(`[data-cell="${cell}"]`);
  else if (action !== undefined)
    target =
      [...view.actions.querySelectorAll("button")].find((b) => b.textContent === action) ||
      view.board.querySelector('.bd-cell[tabindex="0"]') ||
      view.actions.querySelector("button");
  if (target) {
    const roving = target.closest(".bd-grid");
    if (roving) {
      for (const b of roving.querySelectorAll(".bd-cell")) b.tabIndex = -1;
      target.tabIndex = 0;
    }
    target.focus({ preventScroll: true });
  }
}

// A grid of cell buttons with one tab stop and arrow-key movement (roving tabindex).
// cell(i) → { label, enabled, cls?, text?, node? }; onPick(i) runs for enabled cells.
export function grid(parent, { cols, count, className = "", cell, onPick, rowClass }) {
  const box = el("div", "bd-grid " + className);
  box.style.setProperty("--cols", cols);
  let first = -1;
  const buttons = range(count).map((i) => {
    const c = cell(i);
    const b = el("button", "bd-cell" + (c.cls ? " " + c.cls : ""));
    b.type = "button";
    b.dataset.cell = i;
    b.tabIndex = -1;
    b.setAttribute("aria-label", c.label);
    if (c.text !== undefined) b.textContent = c.text;
    if (c.node) b.append(c.node);
    if (c.enabled) {
      if (first < 0) first = i;
      b.addEventListener("click", () => onPick(i));
    } else b.setAttribute("aria-disabled", "true");
    return b;
  });
  (buttons[first] || buttons[0]).tabIndex = 0;
  box.addEventListener("keydown", (e) => {
    const i = Number(e.target.dataset?.cell);
    if (Number.isNaN(i)) return;
    const step = { ArrowRight: 1, ArrowLeft: -1, ArrowDown: cols, ArrowUp: -cols }[e.key];
    let j = step === undefined ? (e.key === "Home" ? 0 : e.key === "End" ? count - 1 : -1) : i + step;
    if (step === 1 && i % cols === cols - 1) j = -1;
    if (step === -1 && i % cols === 0) j = -1;
    if (j < 0 || j >= count) return;
    e.preventDefault();
    buttons[i].tabIndex = -1;
    buttons[j].tabIndex = 0;
    buttons[j].focus();
  });
  if (rowClass)
    for (const r of range(Math.ceil(count / cols))) {
      const row = el("div", rowClass);
      row.style.setProperty("--r", r);
      row.append(...buttons.slice(r * cols, r * cols + cols));
      box.append(row);
    }
  else box.append(...buttons);
  parent.append(box);
  return box;
}

// Two-seat match controller. spec: {
//   id, sides: {1: name, -1: name}, start(), turn(s), moves(s), play(s, m), result(s) → null | {winner, text?},
//   bot(s), label(m, s), draw(view, s, ctx), actionMoves?(s, legal) → [[label, move]], swap?, hint(s, info),
//   opening?(s) → [[label, newState]] buttons offered before the first move }
export function duel(view, spec) {
  const alive = liveness(view, spec.id);
  let s = spec.start(),
    human = spec.turn(s),
    moved = 0,
    timer = null,
    recent = [];
  const who = (side) => (view.friend ? spec.sides[side] : side === human ? "You" : "Computer");
  function apply(m, side) {
    const text = `${who(side)} played ${spec.label(m, s)}.`;
    s = spec.play(s, m);
    moved++;
    recent = side === human || view.friend ? [text] : [...recent, text].slice(-3);
    view.say(recent.join(" "));
    render();
  }
  function render() {
    const r = spec.result(s);
    const t = spec.turn(s);
    const botTurn = !r && !view.friend && t !== human;
    redraw(view, () => {
      const legal = r || botTurn ? [] : spec.moves(s);
      spec.draw(view, s, { legal, act: (m) => apply(m, t), result: r, human, friend: view.friend });
      for (const [label, m] of spec.actionMoves?.(s, legal) ?? []) view.button(label, () => apply(m, t));
      if (!moved && !r) {
        for (const [label, next] of spec.opening?.(s) ?? [])
          view.button(label, () => {
            s = next;
            view.say("");
            render();
          });
        if (!view.friend && spec.swap && human === 1)
          view.button(spec.swap, () => {
            human = -1;
            render();
          });
      }
    });
    if (r) {
      const w = r.winner === 0 ? null : who(r.winner);
      view.status(w === null ? "Draw" : w === "You" ? "You win!" : `${w} wins!`);
    } else if (botTurn) view.status("Computer is thinking…");
    else view.status(view.friend ? `${spec.sides[t]} to move` : `Your turn · ${spec.sides[t]}`);
    view.describe((r?.text ? r.text + "\n" : "") + (spec.describe?.(s) ?? ""));
    if (botTurn && !timer)
      timer = setTimeout(() => {
        timer = null;
        if (!alive()) return;
        apply(spec.bot(s), t);
      }, 60);
  }
  render();
  return {
    hint() {
      return spec.hint(s, { human, friend: view.friend, over: Boolean(spec.result(s)) });
    },
  };
}
