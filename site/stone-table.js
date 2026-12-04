"use strict";

function initStoneTable() {
  const match = document.getElementById("stone-match");
  const game = document.getElementById("stone-game");
  const opponent = document.getElementById("stone-opponent");
  const board = document.getElementById("stone-heaps");
  const moves = document.getElementById("stone-moves");
  const restart = document.getElementById("stone-restart");
  const games = {
    takeaway: {
      name: "Take-away", start: [13], limit: 3, module: "SubtractionGame",
      rules: "Take 1, 2, or 3 stones from the pile on each turn.",
    },
    nim: {
      name: "Nim", start: [3, 4, 5], module: "Nim",
      rules: "Choose one pile, then take any number of stones from it.",
    },
  };
  let heaps, selected, player;

  function seat(turn) {
    if (opponent.value === "friend") return "Player " + (turn + 1);
    return turn === 0 ? "You" : "Computer";
  }

  function take(heap, count) {
    heaps[heap] -= count;
    const source = heaps.length > 1 ? " from pile " + (heap + 1) : "";
    const message = seat(player) + " took " + count + (count === 1 ? " stone" : " stones") + source + ".";
    player = 1 - player;
    return message;
  }

  function computerMove() {
    if (game.value === "takeaway") return take(0, heaps[0] % 4 || 1);
    const xor = heaps.reduce((sum, size) => sum ^ size, 0);
    const heap = heaps.findIndex(size => (size ^ xor) < size);
    if (heap >= 0) return take(heap, heaps[heap] - (heaps[heap] ^ xor));
    return take(heaps.findIndex(size => size > 0), 1);
  }

  function render() {
    const total = heaps.reduce((sum, size) => sum + size, 0);
    if (!heaps[selected] && total) selected = heaps.findIndex(size => size > 0);
    document.getElementById("stone-total").textContent = total + (total === 1 ? " stone left" : " stones left");
    const winner = seat(1 - player);
    document.getElementById("stone-turn").textContent = total
      ? (seat(player) === "You" ? "Your turn" : seat(player) + "’s turn")
      : (winner === "You" ? "You win!" : winner + " wins!");
    document.getElementById("stone-take-label").textContent = heaps.length === 1
      ? "Stones to take" : "Stones to take from pile " + (selected + 1);
    Array.from(board.children).forEach((row, i) => {
      row.querySelector(".heap-count").textContent = heaps[i];
      Array.from(row.querySelector(".pebbles").children).forEach((stone, j) => {
        stone.classList.toggle("taken", j >= heaps[i]);
      });
      if (heaps.length > 1) {
        row.disabled = heaps[i] === 0;
        row.setAttribute("aria-pressed", String(total > 0 && selected === i));
        row.setAttribute("aria-label", "Pile " + (i + 1) + ", " + heaps[i] + (heaps[i] === 1 ? " stone" : " stones"));
      }
    });
    for (const button of moves.querySelectorAll("button")) {
      button.disabled = Number(button.value) > heaps[selected];
    }
  }

  function start() {
    const rules = games[game.value];
    heaps = [...rules.start];
    selected = 0;
    player = 0;
    document.getElementById("stone-game-name").textContent = rules.name;
    document.getElementById("stone-rules").textContent = rules.rules;
    document.getElementById("stone-source").href =
      "https://github.com/aviadr1/game-theory-lean/blob/main/Games/" + rules.module + "/Rules.lean";
    document.getElementById("stone-history").textContent = "";
    board.replaceChildren();
    heaps.forEach((size, i) => {
      const row = document.createElement(heaps.length === 1 ? "div" : "button");
      row.className = "stone-heap";
      if (heaps.length > 1) {
        row.type = "button";
        row.addEventListener("click", () => { selected = i; render(); });
      }
      const label = document.createElement("span");
      label.textContent = heaps.length === 1 ? "Pile" : "Pile " + (i + 1);
      const pebbles = document.createElement("span");
      pebbles.className = "pebbles";
      pebbles.setAttribute("aria-hidden", "true");
      for (let j = 0; j < size; j++) pebbles.append(document.createElement("i"));
      const count = document.createElement("span");
      count.className = "heap-count";
      row.append(label, pebbles, count);
      board.append(row);
    });
    moves.querySelectorAll("button").forEach(button => button.remove());
    const largestMove = rules.limit ?? Math.max(...heaps);
    for (let count = 1; count <= largestMove; count++) {
      const button = document.createElement("button");
      button.type = "button";
      button.textContent = String(count);
      button.value = String(count);
      button.setAttribute("aria-label", "Take " + count + (count === 1 ? " stone" : " stones"));
      button.addEventListener("click", () => {
        const messages = [take(selected, count)];
        if (opponent.value === "computer" && heaps.some(size => size > 0)) messages.push(computerMove());
        document.getElementById("stone-history").textContent = messages.join(" ");
        render();
        if (button.disabled) (moves.querySelector("button:enabled") || restart).focus();
      });
      moves.append(button);
    }
    render();
  }

  game.addEventListener("change", start);
  opponent.addEventListener("change", start);
  restart.addEventListener("click", start);
  start();
  match.hidden = false;
}

initStoneTable();
