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

// Keep published bookmarks pointing to the same destination after page splits.
const legacyRedirects = {
  "#lab": "games.html?game=gobblers",
  "#gob-lesson": "games.html?game=gobblers",
  "#station-ttt": "games.html?game=corner-fork",
  "#station-stones": "games.html?game=takeaway",
  "#golf-films": "golf.html",
  "#how": "contribute.html#how",
  "#play": "contribute.html#ways",
  "#tooling": "contribute.html#tooling",
  "#board": "contribute.html#board",
  "#stamps": "contribute.html#stamps",
  "#films": "contribute.html#videos",
  "#videos": "contribute.html#videos",
  "#faq": "contribute.html#faq",
};
if (byId("ladder") && legacyRedirects[location.hash]) {
  location.replace(legacyRedirects[location.hash]);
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

function problemRow(p, { golf = false } = {}) {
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

  const videoPrompt = isProved(p)
    ? "Read https://raw.githubusercontent.com/aviadr1/game-theory-lean/main/VIDEOS.md, AGENTS.md, and https://aviadr1.github.io/game-theory-lean/c/" +
      p.id +
      "/agent.txt. Help me plan or create a video explaining the winning strategy or Lean proof of " +
      p.id +
      " (" +
      p.title +
      ") in my own style. Once I upload it to YouTube, add the YouTube link, title, and [[videos]] metadata to catalog/" +
      p.id +
      ".toml and prepare a [video] pull request with the link and description."
    : "Read https://raw.githubusercontent.com/aviadr1/game-theory-lean/main/VIDEOS.md, AGENTS.md, and https://aviadr1.github.io/game-theory-lean/c/" +
      p.id +
      "/agent.txt. Help me plan or create a video about " +
      p.id +
      " (" +
      p.title +
      ") in my own style. Once I upload it to YouTube, add the YouTube link, title, and [[videos]] metadata to catalog/" +
      p.id +
      ".toml and prepare a [video] pull request with the link and description.";

  const golfPrompt =
    "Read https://raw.githubusercontent.com/aviadr1/game-theory-lean/main/JOIN.md and AGENTS.md, then help me golf Solutions/" +
    p.id +
    ".lean (" +
    p.title +
    ") while keeping Problems/" +
    p.id +
    ".lean byte-identical.";

  const actions = element("div", undefined, "q-actions");
  if (golf) {
    const golfBtn = element("button", "Copy golf prompt", "btn btn-sm btn-primary");
    golfBtn.type = "button";
    golfBtn.dataset.copyText = golfPrompt;
    actions.append(golfBtn);

    const videoBtn = element("button", "Copy video prompt", "btn btn-sm");
    videoBtn.type = "button";
    videoBtn.dataset.copyText = videoPrompt;
    actions.append(videoBtn);

    actions.append(link("Read proof", repository + "Solutions/" + p.id + ".lean", "btn btn-sm"));
  } else {
    if (p.play) {
      const position = new URL(p.play, location.href).searchParams.has("challenge");
      actions.append(
        link(position ? "Play this position" : "Explore related game", p.play, "btn btn-sm btn-primary"),
      );
    } else {
      actions.append(link("Open challenge →", "c/" + p.id + "/index.html", "btn btn-sm btn-primary"));
    }

    const agentBtn = element(
      "button",
      isProved(p) ? "Copy golf prompt" : "Copy AI prompt",
      "btn btn-sm",
    );
    agentBtn.type = "button";
    agentBtn.dataset.copyText = isProved(p)
      ? golfPrompt
      : "Read https://raw.githubusercontent.com/aviadr1/game-theory-lean/main/JOIN.md and AGENTS.md, then help me " +
        (p.status === "proposed" ? "formalize" : "prove") +
        " " +
        p.id +
        " (" +
        p.title +
        ").";
    actions.append(agentBtn);

    const videoBtn = element("button", "Copy video prompt", "btn btn-sm");
    videoBtn.type = "button";
    videoBtn.dataset.copyText = videoPrompt;
    actions.append(videoBtn);
  }

  const links = element("span", undefined, "q-inline-links");
  if (golf || p.play) {
    links.append(link("Full page →", "c/" + p.id + "/index.html", "textlink"));
  }
  if (p.status !== "proposed") {
    links.append(link("Lean statement", repository + "Problems/" + p.id + ".lean", "textlink"));
  }
  if (!golf && isProved(p)) {
    links.append(link("Read proof", repository + "Solutions/" + p.id + ".lean", "textlink"));
  }
  if (golf && p.play) {
    links.append(link("Play position", p.play, "textlink"));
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

const badgeIcons = {
  first_blood: '<path d="M5 4v16M5 12h14"/><circle cx="17" cy="12" r="2.5" fill="currentColor"/>',
  ladder_climber: '<path d="M8 3v18M16 3v18M8 7h8M8 12h8M8 17h8"/>',
  myth_buster: '<circle cx="12" cy="12" r="8"/><path d="M9 9l6 6M15 9l-6 6"/>',
  frontier: '<polygon points="12 3 15 9 21 10 16.5 14.5 17.8 21 12 17.8 6.2 21 7.5 14.5 3 10 9 9 12 3"/>',
  moonshot: '<path d="M12 2c3.5 2 6 6 6 11l-3 3H9l-3-3c0-5 2.5-9 6-11z"/><path d="M9 16l-2 5 5-2 5 2-2-5"/>',
  rule_maker: '<rect x="4" y="3" width="16" height="18" rx="2"/><path d="M8 8h8M8 12h8M8 16h5"/>',
  director: '<rect x="3" y="7" width="18" height="13" rx="2"/><path d="M3 11h18M7 7l3-4M13 7l3-4"/>',
  full_stack: '<polygon points="12 3 21 8 12 13 3 8 12 3"/><path d="M3 13l9 5 9-5M3 17l9 5 9-5"/>',
  polymath: '<circle cx="12" cy="12" r="9"/><path d="M12 3v18M3 12h18"/>',
};

function badgeSvg(id) {
  const wrap = document.createElement("span");
  wrap.className = "stamp-icon";
  wrap.setAttribute("aria-hidden", "true");
  const paths = badgeIcons[id] || '<polyline points="20 6 9 17 4 12"/>';
  wrap.innerHTML = `<svg viewBox="0 0 24 24" width="20" height="20" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round">${paths}</svg>`;
  return wrap;
}

function initLadder(catalog) {
  const problems = catalog.problems;
  const games = [...new Set(problems.map((p) => p.game))];
  const provedCount = problems.filter(isProved).length;
  const openCount = problems.filter((p) => p.status === "formalized").length;

  const setTxt = (id, val) => {
    const el = byId(id);
    if (el) el.textContent = String(val);
  };
  setTxt("t-games", (catalog.games || games).length);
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
  const theoryIds = new Set((catalog.theories || []).map((item) => item.topic));
  const theoryOptions = document.createElement("optgroup");
  theoryOptions.label = "Theory topics";
  filterGames.forEach((id) => {
    const option = new Option(gameName(id), id);
    if (theoryIds.has(id)) theoryOptions.append(option);
    else game.add(option);
  });
  if (theoryOptions.childElementCount) game.append(theoryOptions);
  const featuredGame = new URLSearchParams(location.search).get("game");
  if (filterGames.includes(featuredGame)) game.value = featuredGame;

  let tier = game.value === "all" ? "0" : "all";
  let openOnly = false;

  const tierNames = { all: "All challenges", proved: "Proved (golf & video)" };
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
  tiersEl.append(makePill("all", "All", String(problems.length)));
  tiersEl.append(makePill("proved", "Proved", String(provedCount)));

  const statusOrder = { formalized: 0, solved: 1, disproved: 1, proposed: 2 };

  function filter() {
    const showingProved = tier === "proved";
    const items = problems
      .filter((p) => {
        if (game.value !== "all" && p.game !== game.value) return false;
        if (showingProved) return isProved(p);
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
        element("p", "No challenges match this filter. Try All or switch games.", "empty-note"),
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
}

function initCatalog(catalog) {
  const problems = catalog.problems;

  if (byId("ladder")) initLadder(catalog);

  const golfList = byId("golf-list");
  if (golfList) {
    const proved = problems.filter(isProved).sort((a, b) => b.tier - a.tier || a.title.localeCompare(b.title));
    golfList.replaceChildren(...proved.map((p) => problemRow(p, { golf: true })));
    if (!proved.length) golfList.append(element("p", "The first proof opens the course.", "empty-note"));
  }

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

  const ach = byId("ach");
  if (ach) {
    const earnedIds = new Set(catalog.leaderboard.flatMap((p) => p.achievements || []));
    const entries = Object.entries(catalog.rules.achievements || {});
    let earnedCount = 0;
    ach.replaceChildren();
    for (const [id, a] of entries) {
      const earned = earnedIds.has(id);
      if (earned) earnedCount += 1;
      const card = element("div", undefined, "ach-sticker" + (earned ? " is-earned" : ""));
      const top = element("div", undefined, "ach-top");
      top.append(badgeSvg(id), element("span", earned ? "Earned" : "Open", "ach-pill"));
      card.append(top, element("strong", withoutEmoji(a.name)), element("span", a.how));
      ach.append(card);
    }
    const achSummary = byId("ach-summary");
    if (achSummary) achSummary.textContent = `${earnedCount} of ${entries.length} unlocked`;
  }

  const vids = byId("vids");
  if (vids) {
    const withVideos = problems.filter((p) => p.videos.length);
    const searchInput = byId("video-search");
    const gameSelect = byId("video-game");
    const countEl = byId("video-count");

    if (gameSelect) {
      const videoGames = [...new Set(withVideos.map((p) => p.game))].sort((a, b) =>
        gameName(a).localeCompare(gameName(b)),
      );
      videoGames.forEach((id) => gameSelect.add(new Option(gameName(id), id)));
    }

    const renderFilteredVideos = () => {
      const q = (searchInput?.value || "").trim().toLowerCase();
      const selectedGame = gameSelect?.value || "all";
      const filtered = [];
      for (const p of withVideos) {
        if (selectedGame !== "all" && p.game !== selectedGame) continue;
        if (!q) {
          filtered.push(p);
          continue;
        }
        const challengeHay = `${p.id} ${p.title} ${gameName(p.game)}`.toLowerCase();
        if (challengeHay.includes(q)) {
          filtered.push(p);
          continue;
        }
        const matchingVideos = p.videos.filter((v) => {
          const videoHay = `${v.title} ${(v.by || []).join(" ")}`.toLowerCase();
          return videoHay.includes(q);
        });
        if (matchingVideos.length) {
          filtered.push({ ...p, videos: matchingVideos });
        }
      }

      const totalCount = filtered.reduce((n, p) => n + p.videos.length, 0);
      if (countEl) {
        countEl.textContent = totalCount === 1 ? "1 video" : `${totalCount} videos`;
      }

      renderScreenings(vids, filtered);
      if (!vids.childElementCount) {
        const empty = element("p", undefined, "empty-note");
        if (q || selectedGame !== "all") {
          empty.append("No videos match that search. ");
          empty.append(link("Contribute a video for this topic →", "contribute.html#contribute-video", "textlink"));
        } else {
          empty.append("The first video is open for submissions. ");
          empty.append(link("How to contribute a video →", "contribute.html#contribute-video", "textlink"));
        }
        vids.append(empty);
      }
    };

    searchInput?.addEventListener("input", renderFilteredVideos);
    gameSelect?.addEventListener("change", renderFilteredVideos);
    renderFilteredVideos();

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

if (byId("ladder") || byId("golf-list") || byId("ach") || byId("vids") || byId("lb")) {
  loadFilmCatalog()
    .then(initCatalog)
    .catch(() => {
      const vids = byId("vids");
      if (vids) vids.replaceChildren(link("Browse videos on GitHub", repository + "PROBLEMS.md"));
      for (const id of ["questions", "golf-list"]) {
        const el = byId(id);
        if (el) {
          el.replaceChildren(
            link("Browse the challenge catalog on GitHub", repository + "PROBLEMS.md", "textlink"),
          );
        }
      }
    });
}
