import { loadFilmCatalog, renderScreenings } from "./films.mjs";

const byId = (id) => document.getElementById(id);
const repository = "https://github.com/aviadr1/game-theory-lean/blob/main/";
const statuses = {
  proposed: "Proposed",
  formalized: "Open",
  solved: "Proved",
  disproved: "Disproved",
};
const withoutEmoji = (text) => text.replace(/^\S+\s/, "");

function element(tag, text, className) {
  const node = document.createElement(tag);
  if (text !== undefined) node.textContent = text;
  if (className) node.className = className;
  return node;
}

function link(text, href, className) {
  const node = element("a", text, className);
  node.href = href;
  return node;
}

// Keep published bookmarks pointing to the same activity after the room move.
const previousTables = {
  "#lab": "gobblers",
  "#gob-lesson": "gobblers",
  "#station-ttt": "corner-fork",
  "#station-stones": "takeaway",
};
if (previousTables[location.hash]) {
  location.replace("games.html?game=" + previousTables[location.hash]);
}

function gameName(id) {
  const names = {
    MNK: "Grid games (Tic-Tac-Toe & Gomoku)",
    Othello: "Othello / Reversi",
    RubiksCube: "Rubik’s Cube",
    Kalah: "Kalah (Mancala)",
    KuhnPoker3: "Three-player Kuhn Poker",
    KInARow: "K-in-a-Row",
    Uno: "UNO",
  };
  return names[id] || id.replace(/([a-z])([A-Z])/g, "$1 $2");
}

const gameTints = ["#ffe1cf", "#d9ecff", "#dff1e8", "#fff0c9", "#f1e3ff"];
function gameThumb(id) {
  let hash = 0;
  for (const ch of id) hash = (hash * 31 + ch.charCodeAt(0)) >>> 0;
  const thumb = element("span", undefined, "q-thumb");
  thumb.style.setProperty("--tint", gameTints[hash % gameTints.length]);
  const img = document.createElement("img");
  img.src = "icons/games/" + id + ".svg";
  img.alt = "";
  img.width = 28;
  img.height = 28;
  img.loading = "lazy";
  img.addEventListener("error", () => img.remove());
  thumb.append(img);
  return thumb;
}

function challengeThumb(p) {
  if (!p.art) return gameThumb(p.game);
  const thumb = element("span", undefined, "q-thumb q-art");
  const img = document.createElement("img");
  img.src = p.art;
  img.alt = "";
  img.width = 48;
  img.height = 48;
  img.loading = "lazy";
  img.addEventListener("error", () => thumb.replaceWith(gameThumb(p.game)));
  thumb.append(img);
  return thumb;
}

const isProved = (p) => p.status === "solved" || p.status === "disproved";

function setRowOpen(row, open) {
  row.classList.toggle("is-open", open);
  const trigger = row.querySelector(".question-trigger");
  const body = row.querySelector(".question-body");
  if (trigger) trigger.setAttribute("aria-expanded", String(open));
  if (body) body.hidden = !open;
}

function problemRow(p) {
  const row = element("article", undefined, "question");
  const trigger = element("button", undefined, "question-trigger");
  trigger.type = "button";
  trigger.setAttribute("aria-expanded", "false");

  const main = element("div", undefined, "q-main");
  const meta = element("div", undefined, "q-meta");
  meta.append(element("span", gameName(p.game), "game-name"));
  if (!isProved(p)) meta.append(element("span", "+" + p.points + " pts", "pts-chip"));
  main.append(meta, element("span", p.title, "question-title"));

  const end = element("div", undefined, "row-end");
  const plus = element("span", "+", "plus");
  plus.setAttribute("aria-hidden", "true");
  end.append(element("span", statuses[p.status] || p.status, "status " + p.status), plus);
  trigger.append(challengeThumb(p), main, end);

  const body = element("div", undefined, "question-body");
  body.hidden = true;

  if (p.plain) {
    body.append(element("p", p.plain, "challenge-plain"));
  } else if (p.description) {
    body.append(element("p", p.description, "challenge-plain"));
  }
  if (p.math) {
    const math = element("div", undefined, "challenge-math");
    math.append(element("strong", "The math"), element("p", p.math));
    body.append(math);
  }
  if (p.solved_by.length) {
    body.append(
      element(
        "p",
        "Proved by " +
          p.solved_by.map((h) => "@" + h).join(", ") +
          (p.ai_assisted ? " with " + p.ai_assisted : "") +
          ".",
        "challenge-notes",
      ),
    );
  }

  const actions = element("div", undefined, "q-actions");
  if (p.play) {
    const position = new URL(p.play, location.href).searchParams.has("challenge");
    actions.append(
      link(position ? "Play this position" : "Explore related game", p.play, "btn btn-sm btn-primary"),
    );
  } else {
    actions.append(link("Open challenge →", "c/" + p.id + "/index.html", "btn btn-sm btn-primary"));
  }

  const verb =
    p.status === "proposed"
      ? "formalize"
      : p.status === "formalized"
        ? "prove"
        : "golf or film";
  const agentBtn = element("button", "Copy AI prompt", "btn btn-sm");
  agentBtn.type = "button";
  agentBtn.dataset.copyText =
    "Read https://raw.githubusercontent.com/aviadr1/game-theory-lean/main/JOIN.md and AGENTS.md, then help me " +
    verb +
    " " +
    p.id +
    " (" +
    p.title +
    ").";
  actions.append(agentBtn);

  const links = element("span", undefined, "q-inline-links");
  if (p.play) {
    links.append(link("Full page →", "c/" + p.id + "/index.html", "textlink"));
  }
  if (p.status !== "proposed") {
    links.append(link("Lean statement", repository + "Problems/" + p.id + ".lean", "textlink"));
  }
  if (isProved(p)) {
    links.append(link("Read proof", repository + "Solutions/" + p.id + ".lean", "textlink"));
  }
  if (links.childElementCount) actions.append(links);

  body.append(actions);
  row.dataset.id = p.id;
  row.append(trigger, body);

  trigger.addEventListener("click", () => {
    setRowOpen(row, !row.classList.contains("is-open"));
  });

  return row;
}

function initCatalog(catalog) {
  const problems = catalog.problems;
  const games = [...new Set(problems.map((p) => p.game))];
  const provedCount = problems.filter(isProved).length;
  const openCount = problems.filter((p) => p.status === "formalized").length;

  const setTxt = (id, val) => {
    const el = byId(id);
    if (el) el.textContent = String(val);
  };
  setTxt("t-games", games.length);
  setTxt("t-open", openCount);
  setTxt("t-solved", provedCount);

  const allLink = byId("all-challenges-link");
  if (allLink) allLink.textContent = `All ${problems.length} challenges →`;

  const game = byId("game");
  const tiersEl = byId("tiers");
  const questionsEl = byId("questions");
  const openCheckbox = byId("open-only");
  if (!game || !tiersEl || !questionsEl) return;

  const guideNodes = Array.from(document.querySelectorAll("[data-guide-game]"));
  const guideGames = guideNodes.map((el) => el.dataset.guideGame).filter(Boolean);
  const filterGames = [...new Set([...games, ...guideGames])];
  filterGames.sort((a, b) => gameName(a).localeCompare(gameName(b)));
  filterGames.forEach((id) => game.add(new Option(gameName(id), id)));

  const featuredGame = new URLSearchParams(location.search).get("game");
  if (filterGames.includes(featuredGame)) game.value = featuredGame;

  let tier = game.value === "all" ? "0" : "all";
  let openOnly = false;

  const tierNames = { all: "All open", proved: "Proved" };
  for (const [value, name] of Object.entries(catalog.tiers)) {
    tierNames[value] = withoutEmoji(name);
  }

  tiersEl.replaceChildren();
  const makePill = (value, label, sub) => {
    const btn = element("button", undefined, "tier-pill");
    btn.type = "button";
    btn.value = value;
    btn.append(element("span", label, "tier-label"));
    if (sub) btn.append(element("span", sub, "tier-sub"));
    btn.addEventListener("click", () => {
      tier = value;
      filter();
    });
    return btn;
  };

  for (const [tierKey, label] of Object.entries(catalog.tiers)) {
    tiersEl.append(makePill(tierKey, withoutEmoji(label), catalog.rules.solve[tierKey] + " pts"));
  }
  tiersEl.append(makePill("all", "All open"));
  tiersEl.append(makePill("proved", "Proved", String(provedCount)));

  const statusOrder = { formalized: 0, proposed: 1, solved: 2, disproved: 2 };

  function filter() {
    const showingProved = tier === "proved";
    const items = problems
      .filter((p) => {
        if (game.value !== "all" && p.game !== game.value) return false;
        if (showingProved) return isProved(p);
        if (isProved(p)) return false;
        if (tier !== "all" && String(p.tier) !== tier) return false;
        if (openOnly && p.status !== "formalized") return false;
        return true;
      })
      .sort((a, b) =>
        showingProved
          ? b.tier - a.tier || a.title.localeCompare(b.title)
          : (statusOrder[a.status] ?? 9) - (statusOrder[b.status] ?? 9) || a.tier - b.tier,
      );

    const name =
      game.value === "all" ? tierNames[tier] : gameName(game.value) + " · " + tierNames[tier];
    byId("result-count").textContent =
      name +
      (!showingProved && openOnly ? " (ready to prove)" : "") +
      " · " +
      items.length +
      (items.length === 1 ? " challenge" : " challenges");

    if (openCheckbox) {
      openCheckbox.disabled = showingProved;
      openCheckbox.closest(".check-toggle").hidden = showingProved;
    }

    let visibleGuides = 0;
    for (const guide of guideNodes) {
      const hidden = game.value !== "all" && guide.dataset.guideGame !== game.value;
      guide.hidden = hidden;
      if (!hidden) visibleGuides += 1;
    }
    const drawer = byId("guide-drawer");
    if (drawer) drawer.hidden = guideNodes.length > 0 && visibleGuides === 0;

    questionsEl.replaceChildren(...items.map((p) => problemRow(p)));
    if (!items.length) {
      questionsEl.append(
        element(
          "p",
          "No challenges match this filter. Try All open or switch games.",
          "empty-note",
        ),
      );
    }
    for (const button of tiersEl.children) {
      button.setAttribute("aria-pressed", String(button.value === tier));
    }
  }

  game.addEventListener("change", () => {
    if (tier !== "proved") tier = "all";
    filter();
  });

  if (openCheckbox) {
    openCheckbox.addEventListener("change", () => {
      openOnly = openCheckbox.checked;
      filter();
    });
  }

  filter();

  // Leaderboard
  const lb = byId("lb");
  if (lb) {
    lb.replaceChildren();
    for (const [i, player] of catalog.leaderboard.entries()) {
      const row = element("tr");
      const handle = element("td");
      handle.append(
        link("@" + player.handle, "https://github.com/" + encodeURIComponent(player.handle)),
      );
      row.append(
        element("td", "#" + (i + 1)),
        handle,
        element("td", player.points + " pts"),
        element("td", String(player.solved)),
        element("td", String(player.videos)),
      );
      lb.append(row);
    }
    if (!catalog.leaderboard.length) {
      const row = element("tr");
      const cell = element("td", "The first contribution opens the leaderboard.");
      cell.colSpan = 5;
      row.append(cell);
      lb.append(row);
    }
  }

  // Recent activity (compact: newest 5)
  const activity = byId("activity");
  if (activity) {
    const verbs = { proposed: "Proposed", formalized: "Formalized", solved: "Proved" };
    const items = (catalog.activity || []).slice(0, 5).map((a) => {
      const item = element("li");
      item.append(element("span", verbs[a.stage] || a.stage, "activity-stage " + a.stage));
      item.append(link(a.title, "c/" + a.id + "/index.html", "activity-title"));
      const when = new Date(a.date + "T12:00:00Z").toLocaleDateString(undefined, {
        month: "short",
        day: "numeric",
      });
      const meta = element("span", when, "activity-meta");
      if (a.pr && catalog.repository) {
        meta.append(" · ");
        meta.append(link("#" + a.pr, catalog.repository + "/pull/" + a.pr));
      }
      item.append(meta);
      return item;
    });
    activity.replaceChildren(...items);
    activity.closest(".activity-panel").hidden = !items.length;
  }

  // Strategy films
  const vids = byId("vids");
  if (vids) {
    renderScreenings(vids, problems);
    if (!vids.childElementCount) {
      vids.append(element("p", "The first screening is open for submissions."));
    }
    if (location.hash.startsWith("#film/")) byId(location.hash.slice(1))?.scrollIntoView();
  }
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

document.addEventListener("click", (event) => {
  const copyBtn = event.target.closest(".copy-btn");
  if (copyBtn) {
    const target = byId(copyBtn.dataset.copyId);
    if (target) copyText(copyBtn, target.textContent.trim(), target);
    return;
  }
  const textBtn = event.target.closest("[data-copy-text]");
  if (textBtn) copyText(textBtn, textBtn.dataset.copyText);
});

loadFilmCatalog()
  .then(initCatalog)
  .catch(() => {
    const vids = byId("vids");
    if (vids) vids.replaceChildren(link("Browse films on GitHub", repository + "PROBLEMS.md"));
    const q = byId("questions");
    if (q) {
      q.replaceChildren(
        link("Browse the challenge catalog on GitHub", repository + "PROBLEMS.md", "textlink"),
      );
    }
  });
