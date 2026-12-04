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

function initGobblet() {
  const grid = byId("gob-grid");
  const out = byId("gob-out");
  const sizeGroup = byId("gob-size");
  if (!grid || !out || !sizeGroup) return;
  const squares = ["A1", "B1", "C1", "A2", "B2", "C2", "A3", "B3", "C3"];
  const adjCorner = {
    A1: "C1",
    C1: "A1",
    A3: "C3",
    C3: "A3",
    B1: "A1",
    A2: "A1",
    C2: "C1",
    B3: "A3",
  };
  const corners = new Set(["A1", "C1", "A3", "C3"]);
  let size = "L";
  let p2Sq = "A1";

  function draw() {
    const gobble = size !== "L";
    const p3Sq = gobble ? p2Sq : adjCorner[p2Sq];
    const ply = size === "M" ? 9 : size === "S" ? 11 : 13;
    const orbit = corners.has(p2Sq) ? "corner orbit" : "edge orbit";
    grid.replaceChildren(
      ...squares.map((sq) => {
        const cell = element("button", undefined, "gob-cell");
        cell.type = "button";
        if (sq === "B2") {
          cell.classList.add("p1");
          cell.disabled = true;
          cell.append("P1 L", element("small", "B2"));
        } else if (sq === p2Sq && gobble) {
          cell.classList.add("gobble");
          cell.append("P1 L!", element("small", "on " + size));
        } else if (sq === p2Sq) {
          cell.classList.add("p2");
          cell.append("P2 " + size, element("small", sq));
        } else if (sq === p3Sq) {
          cell.classList.add("p3");
          cell.append("P1 L", element("small", "ply 3"));
        } else {
          cell.append(element("small", sq));
        }
        cell.setAttribute("aria-label", sq === "B2" ? "B2, Player 1 Large" : "Play Player 2 at " + sq);
        if (sq !== "B2") {
          cell.addEventListener("click", () => {
            p2Sq = sq;
            draw();
          });
        }
        return cell;
      }),
    );
    out.textContent = gobble
      ? "Ply 3: gobble " + p2Sq + " with your second Large — forced win in ≤ " + ply + " plies (" + orbit + ", 55-node DAG)."
      : "Ply 3: drop your second Large on adjacent corner " + p3Sq + " — forced win in ≤ 13 plies (" + orbit + ", sharp by no_win_in_11).";
  }

  sizeGroup.addEventListener("click", (event) => {
    const btn = event.target.closest("button[data-sz]");
    if (!btn) return;
    size = btn.dataset.sz;
    for (const b of sizeGroup.querySelectorAll("button"))
      b.setAttribute("aria-pressed", b === btn);
    draw();
  });
  draw();
}

function initCoup() {
  const pInput = byId("coup-p");
  const cInput = byId("coup-c");
  const evBox = byId("coup-ev");
  const rc1 = byId("rc1");
  const rc2 = byId("rc2");
  const raceModeGroup = byId("race-mode");
  if (!pInput || !cInput || !evBox || !rc1 || !rc2 || !raceModeGroup) return;
  let mode = "duke";

  function draw() {
    const p = Number(pInput.value) / 100;
    const c = Number(cInput.value) / 100;
    const thresh = (1 - c) / 2;
    const ev = 1 - 2 * p - c;
    byId("coup-pv").textContent = Math.round(p * 100) + "%";
    byId("coup-cv").textContent = c.toFixed(2);
    const challenge = p < thresh;
    evBox.className = "verdict " + (challenge ? "pos" : "neg");
    evBox.replaceChildren(
      element(
        "span",
        (challenge ? "Challenge Contessa" : "Do not challenge") +
          " (threshold p_C < " +
          (thresh * 100).toFixed(1) +
          "%)",
      ),
      element("span", "EV = " + (ev >= 0 ? "+" : "") + ev.toFixed(2)),
    );

    const c1 = Math.max(0, Math.min(12, Number(rc1.value) || 0));
    const c2 = Math.max(0, Math.min(12, Number(rc2.value) || 0));
    if (mode === "duke") {
      const p1Wins = c1 >= 7 || c1 >= c2;
      byId("race-out").textContent =
        (p1Wins ? "P1 forced win" : "P2 forced win") +
        " (Duke-blocked: P1 wins iff c1 ≥ 7 or c1 ≥ c2). Assassin Nash: bluff 1/4 (1:1 ratio), V* = −3/10.";
    } else {
      const t1 = Math.ceil(Math.max(0, 7 - c1) / 2);
      const t2 = Math.ceil(Math.max(0, 7 - c2) / 2);
      byId("race-out").textContent =
        (t1 <= t2 ? "P1 forced win" : "P2 forced win") +
        " (" + t1 + " vs " + t2 + " Foreign-Aid turns to reach 7 coins). Turn-1 Duke Nash: bluff 26/77.";
    }
  }

  [pInput, cInput, rc1, rc2].forEach((el) => el.addEventListener("input", draw));
  raceModeGroup.addEventListener("click", (event) => {
    const btn = event.target.closest("button[data-rm]");
    if (!btn) return;
    mode = btn.dataset.rm;
    for (const b of raceModeGroup.querySelectorAll("button"))
      b.setAttribute("aria-pressed", b === btn);
    draw();
  });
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
initGobblet();
initCoup();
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
