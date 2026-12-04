"use strict";

const byId = (id) => document.getElementById(id);
const repository = "https://github.com/aviadr1/game-theory-lean/blob/main/";
const statuses = {
  proposed: "Proposed",
  formalized: "Open",
  solved: "Solved",
  disproved: "Disproved",
};
const withoutEmoji = (text) => text.replace(/^\S+\s/, "");

function element(tag, text, className) {
  const node = document.createElement(tag);
  if (text !== undefined) node.textContent = text;
  if (className) node.className = className;
  return node;
}

function link(text, href) {
  const node = element("a", text);
  node.href = href;
  return node;
}

// Position after s0, s1, s4, s8 in Problems/MNK/CornerFork.lean.
const forkPosition = ["X", "O", "", "", "X", "", "", "", "O"];

function initPuzzle() {
  const lines = [
    [0, 1, 2],
    [3, 4, 5],
    [6, 7, 8],
    [0, 3, 6],
    [1, 4, 7],
    [2, 5, 8],
    [0, 4, 8],
    [2, 4, 6],
  ];
  const coordinate = (i) => "ABC"[i % 3] + (Math.floor(i / 3) + 1);
  const grid = byId("puzzle-grid");
  const reset = byId("reset");
  const feedback = byId("move-feedback");

  function draw(move = -1) {
    const board = forkPosition.slice();
    if (move >= 0) board[move] = "X";
    const threats = board.map(
      (mark, i) =>
        !mark &&
        lines.some((line) => line.includes(i) && line.every((n) => n === i || board[n] === "X")),
    );
    const wins = threats.flatMap((threat, i) => (threat ? [coordinate(i)] : []));
    grid.replaceChildren(
      ...board.map((mark, i) => {
        const square = element("button");
        square.type = "button";
        square.className = "square";
        square.disabled = Boolean(mark) || move >= 0;
        const isThreat = move >= 0 && threats[i];
        square.setAttribute(
          "aria-label",
          coordinate(i) + ", " + (mark || (isThreat ? "winning square for X" : "empty")),
        );
        square.classList.toggle("threat", isThreat);
        square.classList.toggle("played", move === i);
        if (mark) square.append(element("span", "", "stone " + mark.toLowerCase()));
        square.addEventListener("click", () => {
          draw(i);
          reset.focus({ preventScroll: true });
        });
        return square;
      }),
    );
    if (move < 0) feedback.textContent = "Play X in an empty square to make two threats.";
    else if (wins.length > 1)
      feedback.textContent = "Fork! X threatens " + wins.join(" and ") + ". O can block only one.";
    else
      feedback.textContent = wins.length
        ? "One threat at " + wins[0] + ". O can block it. Try another move."
        : "O can defend here. Reset and try another square.";
  }
  reset.addEventListener("click", () => {
    draw();
    grid.querySelector("button:enabled").focus({ preventScroll: true });
  });
  draw();
}

function gameName(id) {
  const names = {
    MNK: "Grid games (tic-tac-toe and gomoku)",
    Othello: "Othello / Reversi",
    RubiksCube: "Rubik’s Cube",
    Kalah: "Kalah (mancala)",
    KuhnPoker3: "Three-player Kuhn poker",
    KInARow: "K-in-a-row",
    Uno: "UNO",
  };
  return names[id] || id.replace(/([a-z])([A-Z])/g, "$1 $2");
}

function problemRow(p, catalog) {
  const row = element("details", undefined, "question");
  const summary = element("summary");
  const line = element("div", undefined, "question-line");
  const title = element("div");
  const game = gameName(p.game);
  title.append(element("span", game, "game-name"), element("span", p.title, "question-title"));
  const end = element("div", undefined, "row-end");
  const plus = element("span", "+", "plus");
  plus.setAttribute("aria-hidden", "true");
  end.append(element("span", statuses[p.status], "status " + p.status), plus);
  line.append(title, end);
  summary.append(line);

  const body = element("div", undefined, "question-body");
  body.append(
    element("p", p.description),
    element(
      "p",
      [
        catalog.categories[p.category],
        p.points + " points",
        p.literature === "known" ? "Known in the literature" : "Open in the literature",
      ].join(" · "),
    ),
  );
  if (p.solved_by.length)
    body.append(
      element(
        "p",
        "Credited to " +
          p.solved_by.map((h) => "@" + h).join(", ") +
          (p.ai_assisted ? " with " + p.ai_assisted : "") +
          ".",
      ),
    );
  if (p.needs.length) body.append(element("p", "Needed: " + p.needs.join(", ")));
  const links = element("div", undefined, "links");
  links.append(link("Catalog entry ↗", repository + "catalog/" + p.id + ".toml"));
  if (p.status !== "proposed")
    links.append(link("Lean statement ↗", repository + "Problems/" + p.id + ".lean"));
  if (["solved", "disproved"].includes(p.status))
    links.append(link("Read the proof ↗", repository + "Solutions/" + p.id + ".lean"));
  p.videos.forEach((v) => links.append(link(v.title, v.url)));
  const verb =
    p.status === "proposed"
      ? "formalize"
      : p.status === "formalized"
        ? "prove"
        : "simplify or film";
  const agentBtn = element("button", "Copy agent prompt", "pill-btn agent-btn");
  agentBtn.type = "button";
  agentBtn.dataset.copyText =
    "Read https://raw.githubusercontent.com/aviadr1/game-theory-lean/main/JOIN.md and AGENTS.md, then help me " +
    verb +
    " " +
    p.id +
    " (" +
    p.title +
    ").";
  body.append(links, agentBtn);
  row.dataset.id = p.id;
  row.append(summary, body);
  return row;
}

function initCatalog(catalog) {
  const problems = catalog.problems;
  const game = byId("game");
  const games = [...new Set(problems.map((p) => p.game))];
  games.sort((a, b) => gameName(a).localeCompare(gameName(b)));
  games.forEach((id) => game.add(new Option(gameName(id), id)));
  const featuredGame = new URLSearchParams(location.search).get("game");
  if (games.includes(featuredGame)) game.value = featuredGame;
  let tier = game.value === "all" ? "0" : "all";
  const tierNames = { all: "All difficulties" };
  for (const [value, name] of Object.entries(catalog.tiers))
    tierNames[value] = withoutEmoji(name);
  const topic = byId("topic");
  const totals = (key) => problems.filter((p) => p.status === key).length;
  byId("t-games").textContent = games.length;
  byId("t-open").textContent = totals("formalized");
  byId("t-prop").textContent = totals("proposed");
  byId("t-solved").textContent = totals("solved") + totals("disproved");
  Object.entries(catalog.categories).forEach(([id, name]) => topic.add(new Option(name, id)));
  function filter() {
    const items = problems.filter(
      (p) =>
        (game.value === "all" || p.game === game.value) &&
        (tier === "all" || String(p.tier) === tier) &&
        (topic.value === "all" || p.category === topic.value),
    );
    const name =
      game.value === "all" ? tierNames[tier] : gameName(game.value) + " · " + tierNames[tier];
    byId("result-count").textContent =
      name + " · " + items.length + (items.length === 1 ? " challenge" : " challenges");
    byId("questions").replaceChildren(...items.map((p) => problemRow(p, catalog)));
    if (!items.length) byId("questions").append(element("p", "Try another topic or difficulty."));
    for (const button of byId("tiers").children)
      button.setAttribute("aria-pressed", button.value === tier);
  }
  for (const [value, name] of Object.entries(tierNames)) {
    const button = element("button", name, "tier");
    button.type = "button";
    button.value = value;
    button.addEventListener("click", () => {
      tier = value;
      filter();
    });
    byId("tiers").append(button);
  }
  game.addEventListener("change", () => {
    tier = "all";
    filter();
  });
  // Following the current page’s featured link only scrolls to the ladder.
  // Restore that game even if the visitor has since changed the filters.
  for (const card of document.querySelectorAll(".game-card")) {
    if (new URL(card.href).search !== location.search) continue;
    card.addEventListener("click", () => {
      game.value = featuredGame;
      topic.value = "all";
      tier = "all";
      filter();
    });
  }
  topic.addEventListener("change", filter);
  const dealBtn = byId("deal-btn");
  if (dealBtn) {
    let lastDealt = "";
    dealBtn.addEventListener("click", () => {
      const open = problems.filter(
        (p) =>
          p.status === "formalized" &&
          (game.value === "all" || p.game === game.value) &&
          (topic.value === "all" || p.category === topic.value),
      );
      const pool = open.length ? open : problems.filter((p) => p.status === "formalized");
      if (!pool.length) return;
      const choices = pool.filter((p) => p.id !== lastDealt);
      const pick = (choices.length ? choices : pool)[
        Math.floor(Math.random() * (choices.length ? choices.length : pool.length))
      ];
      lastDealt = pick.id;
      tier = String(pick.tier);
      if (game.value !== "all" && pick.game !== game.value) game.value = "all";
      if (topic.value !== "all" && pick.category !== topic.value) topic.value = "all";
      filter();
      const target = byId("questions").querySelector(`[data-id="${CSS.escape(pick.id)}"]`);
      if (target) {
        target.open = true;
        target.scrollIntoView({ block: "nearest", behavior: "smooth" });
      }
    });
  }
  filter();

  const achievements = catalog.rules.achievements;
  for (const [i, player] of catalog.leaderboard.entries()) {
    const row = element("tr");
    const handle = element("td");
    handle.append(
      link("@" + player.handle, "https://github.com/" + encodeURIComponent(player.handle)),
    );
    row.append(
      element("td", i + 1),
      handle,
      element("td", player.points),
      element("td", player.solved),
      element("td", player.videos),
      element(
        "td",
        player.achievements.map((id) => withoutEmoji(achievements[id].name)).join(", "),
      ),
    );
    const headers = byId("lb").closest("table").tHead.rows[0].cells;
    Array.from(row.cells).forEach((cell, index) => {
      cell.dataset.label = headers[index].textContent;
    });
    byId("lb").append(row);
  }
  if (!catalog.leaderboard.length) {
    const row = element("tr"),
      cell = element("td", "The first contribution opens the leaderboard.");
    cell.colSpan = 6;
    row.append(cell);
    byId("lb").append(row);
  }
  Object.values(achievements).forEach((a) =>
    byId("ach").append(element("dt", withoutEmoji(a.name)), element("dd", a.how)),
  );
  const films = problems.flatMap((p) => p.videos.map((v) => ({ ...v, problem: p.title })));
  if (!films.length)
    byId("vids").append(element("p", "The first film is still open for a contributor."));
  films.forEach((v) => {
    const entry = element("p");
    entry.append(
      link(v.title, v.url),
      document.createTextNode(" · " + v.problem + " · " + v.by.map((h) => "@" + h).join(", ")),
    );
    byId("vids").append(entry);
  });
}

function initLessonPicker() {
  const buttons = document.querySelectorAll(".lesson-picker button");
  for (const choice of buttons) {
    choice.addEventListener("click", () => {
      for (const button of buttons) {
        const active = button === choice;
        button.setAttribute("aria-pressed", String(active));
        byId(button.getAttribute("aria-controls")).hidden = !active;
      }
    });
  }
}

function initGobblet() {
  const squares = ["A1", "B1", "C1", "A2", "B2", "C2", "A3", "B3", "C3"];
  const corners = ["A1", "C1", "A3", "C3"];
  const size = byId("gob-size");
  const opponent = byId("gob-square");
  const feedback = byId("gob-out");
  const reveal = byId("gob-reply");
  let reply = "";
  for (const square of squares.filter((sq) => sq !== "B2"))
    opponent.add(new Option(square, square));

  function winningReplies() {
    const sq = opponent.value;
    if (size.value !== "Large") return [sq];
    // Both reflected versions of the certified corner reply are valid.
    return corners.filter((c) => c !== sq && (c[0] === sq[0] || c[1] === sq[1]));
  }

  const cells = squares.map((sq) => {
    const cell = element("button");
    cell.type = "button";
    cell.className = "gob-cell";
    cell.addEventListener("click", () => play(sq));
    byId("gob-grid").append(cell);
    return cell;
  });

  function draw() {
    byId("gob-position").textContent =
      "Your large piece is on B2. Their " + size.value.toLowerCase() + " piece is on " + opponent.value + ".";
    cells.forEach((cell, i) => {
      const sq = squares[i];
      const yours = sq === "B2" || sq === reply;
      const theirs = sq === opponent.value;
      const label = yours ? "You" : "Them";
      const rank = yours ? "Large" : size.value;
      cell.replaceChildren(element("small", sq));
      if (yours || theirs) {
        const piece = element("span", label, "gob-piece " + rank.toLowerCase());
        piece.classList.toggle("yours", yours);
        cell.append(piece);
      }
      const top = yours || theirs ? label + ", " + rank : "empty";
      cell.setAttribute("aria-label", sq + ", " + top + (theirs && yours ? ", covering their piece" : ""));
      cell.disabled = Boolean(reply) || sq === "B2";
    });
    reveal.textContent = reply ? "Try this position again" : "Show my move";
  }

  function play(sq) {
    if (!winningReplies().includes(sq)) {
      if (size.value !== "Large")
        feedback.textContent = "That leaves their piece visible. Where could your large piece cover it?";
      else if (sq === opponent.value)
        feedback.textContent = "Those pieces are the same size, so yours cannot cover theirs. Try a corner.";
      else
        feedback.textContent = "Try an empty corner in the same row or column as their large piece.";
      return;
    }
    reply = sq;
    draw();
    const reason = size.value === "Large"
      ? "Their large piece cannot be covered. Your corner and center now threaten a diagonal."
      : "You cover their " + size.value.toLowerCase() + " piece. They lose a visible square and you have two in line.";
    feedback.textContent = "Play large on " + sq + ". " + reason + " This is the opening of the proved winning strategy.";
    reveal.focus({ preventScroll: true });
  }

  function reset() {
    reply = "";
    draw();
    feedback.textContent = "Choose a square for your large piece.";
  }
  size.addEventListener("change", reset);
  opponent.addEventListener("change", reset);
  reveal.addEventListener("click", () => {
    if (reply) {
      reset();
      cells[0].focus({ preventScroll: true });
    } else play(winningReplies()[0]);
  });
  reset();
}

function initBluffLesson() {
  const chance = byId("coup-p");
  const continuation = byId("coup-c");
  const result = byId("coup-ev");
  function reset() {
    byId("coup-pv").textContent = chance.value + "%";
    byId("coup-cv").textContent = (Number(continuation.value) / 100).toFixed(2);
    chance.setAttribute("aria-valuetext", chance.value + " percent");
    continuation.setAttribute("aria-valuetext", byId("coup-cv").textContent);
    result.textContent = "";
  }
  for (const button of document.querySelectorAll("[data-call]")) {
    button.addEventListener("click", () => {
      const probability = Number(chance.value);
      const challenge = 100 - 2 * probability;
      const accept = Number(continuation.value);
      const picked = button.dataset.call === "challenge" ? "challenge" : "accept the block";
      const best = challenge > accept ? "Challenge" : "Accept the block";
      const verdict = challenge === accept ? "Both choices are equally good." : best + " for the better average score.";
      result.textContent = "You chose to " + picked + ". " + verdict + " A challenge wins " +
        (100 - probability) + "% of the time and loses " + probability +
        "%, averaging " + (challenge / 100).toFixed(2) + ". Accepting is worth " + (accept / 100).toFixed(2) + ".";
    });
  }
  chance.addEventListener("input", reset);
  continuation.addEventListener("input", reset);
  reset();
}

function initCoinRace() {
  const income = byId("race-income");
  const mine = byId("rc1");
  const theirs = byId("rc2");
  function draw() {
    const result = byId("race-out");
    if ([mine, theirs].some((field) => field.value === "" || !field.validity.valid)) {
      result.textContent = "Enter a whole number from 0 to 12 for each player.";
      return;
    }
    const turns = (coins) => Math.ceil(Math.max(0, 7 - coins) / Number(income.value));
    const myTurns = turns(mine.valueAsNumber);
    const theirTurns = turns(theirs.valueAsNumber);
    const winner = myTurns <= theirTurns ? "You win." : "They win.";
    const count = (n) => n + (n === 1 ? " collecting turn" : " collecting turns");
    const timing = myTurns === 0 ? "You can pay for a coup right now."
      : myTurns === theirTurns ? "You go first, so you get to spend the seven coins first."
      : "The player who finishes collecting sooner gets the first chance to spend seven.";
    result.textContent = winner + " You need " + count(myTurns) + ". They need " + count(theirTurns) + ". " + timing;
  }
  income.addEventListener("change", draw);
  mine.addEventListener("input", draw);
  theirs.addEventListener("input", draw);
  draw();
}

async function copyText(button, text, sourceEl) {
  const original = button.textContent;
  try {
    await navigator.clipboard.writeText(text);
    button.textContent = "Copied";
  } catch {
    if (sourceEl) {
      const range = document.createRange();
      range.selectNodeContents(sourceEl);
      const selection = window.getSelection();
      selection.removeAllRanges();
      selection.addRange(range);
      button.textContent = "Selected";
    } else {
      button.textContent = "Copy failed";
    }
  }
  setTimeout(() => {
    button.textContent = original;
  }, 1800);
}

initPuzzle();
initLessonPicker();
initGobblet();
initBluffLesson();
initCoinRace();
document.addEventListener("click", (event) => {
  const copyBtn = event.target.closest(".copy-btn");
  if (copyBtn) {
    const target = byId(copyBtn.dataset.copyId);
    if (target) copyText(copyBtn, target.textContent, target);
    return;
  }
  const textBtn = event.target.closest("[data-copy-text]");
  if (textBtn) copyText(textBtn, textBtn.dataset.copyText);
});
fetch("catalog.json")
  .then((response) => {
    if (!response.ok) throw new Error("Catalog unavailable");
    return response.json();
  })
  .then(initCatalog)
  .catch(() => {
    byId("questions").replaceChildren(
      link("Browse the challenge catalog on GitHub ↗", repository + "PROBLEMS.md"),
    );
  });
