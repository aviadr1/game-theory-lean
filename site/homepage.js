"use strict";

const byId = (id) => document.getElementById(id);
const repository = "https://github.com/aviadr1/game-theory-lean/blob/main/";
const statuses = {
  proposed: "Proposed",
  formalized: "Open",
  solved: "Q.E.D.",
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

/* ================= TACTILE ARCADE WEB AUDIO ENGINE ================= */
const sfx = (() => {
  let enabled = true;
  let ctx = null;
  const reduced = () => window.matchMedia("(prefers-reduced-motion: reduce)").matches;

  function ensure() {
    if (!enabled || reduced()) return null;
    if (!ctx) {
      const AC = window.AudioContext || window.webkitAudioContext;
      if (AC) ctx = new AC();
    }
    if (ctx && ctx.state === "suspended") ctx.resume().catch(() => {});
    return ctx;
  }

  function tone(freq, dur = 0.07, type = "triangle", gainVal = 0.08, delay = 0) {
    const ac = ensure();
    if (!ac) return;
    const now = ac.currentTime + delay;
    const osc = ac.createOscillator();
    const g = ac.createGain();
    osc.type = type;
    osc.frequency.setValueAtTime(freq, now);
    g.gain.setValueAtTime(0.0001, now);
    g.gain.exponentialRampToValueAtTime(gainVal, now + 0.01);
    g.gain.exponentialRampToValueAtTime(0.0001, now + dur);
    osc.connect(g);
    g.connect(ac.destination);
    osc.start(now);
    osc.stop(now + dur + 0.02);
  }

  return {
    get enabled() {
      return enabled;
    },
    setEnabled(val) {
      enabled = Boolean(val);
    },
    click() {
      tone(520, 0.045, "triangle", 0.06);
    },
    tick() {
      tone(660, 0.03, "square", 0.025);
    },
    nope() {
      tone(210, 0.1, "sawtooth", 0.04);
      tone(170, 0.12, "sawtooth", 0.04, 0.07);
    },
    win() {
      tone(523.25, 0.09, "triangle", 0.08, 0);
      tone(659.25, 0.09, "triangle", 0.08, 0.07);
      tone(783.99, 0.14, "triangle", 0.09, 0.14);
      tone(1046.5, 0.22, "triangle", 0.09, 0.22);
    },
    stamp() {
      tone(140, 0.09, "square", 0.07, 0);
      tone(880, 0.16, "triangle", 0.08, 0.05);
      tone(1174.66, 0.25, "triangle", 0.09, 0.12);
    },
  };
})();

/* ================= MATH-CONFETTI CANVAS ENGINE (hidden when idle!) ================= */
const fx = (() => {
  const canvas = byId("fx-canvas");
  if (!canvas) return { burst() {} };
  const ctx = canvas.getContext("2d");
  const symbols = ["⊢", "∀", "∃", "✓", "★", "⊕"];
  const colors = ["#e8542a", "#2a8fd6", "#ffc83d", "#2eb872", "#1f5b4a"];
  let particles = [];
  let raf = 0;

  function resize() {
    const dpr = Math.min(window.devicePixelRatio || 1, 2);
    canvas.width = Math.floor(window.innerWidth * dpr);
    canvas.height = Math.floor(window.innerHeight * dpr);
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  }
  resize();
  window.addEventListener("resize", resize);

  function frame() {
    ctx.clearRect(0, 0, window.innerWidth, window.innerHeight);
    particles = particles.filter((p) => p.life > 0);
    for (const p of particles) {
      p.x += p.vx;
      p.y += p.vy;
      p.vy += 0.32;
      p.rot += p.vrot;
      p.life -= 1;
      ctx.save();
      ctx.globalAlpha = Math.max(0, Math.min(1, p.life / 24));
      ctx.translate(p.x, p.y);
      ctx.rotate(p.rot);
      ctx.fillStyle = p.color;
      if (p.sym) {
        ctx.font = `700 ${p.size}px "DM Sans", sans-serif`;
        ctx.textAlign = "center";
        ctx.textBaseline = "middle";
        ctx.fillText(p.sym, 0, 0);
      } else {
        ctx.fillRect(-p.size / 2, -p.size / 2, p.size, p.size * 0.65);
      }
      ctx.restore();
    }
    if (particles.length) {
      raf = requestAnimationFrame(frame);
    } else {
      raf = 0;
      canvas.classList.remove("active");
    }
  }

  function burst(originEl, count = 26) {
    if (window.matchMedia("(prefers-reduced-motion: reduce)").matches) return;
    canvas.classList.add("active");
    let cx = window.innerWidth / 2;
    let cy = window.innerHeight * 0.35;
    if (originEl && originEl.getBoundingClientRect) {
      const r = originEl.getBoundingClientRect();
      cx = r.left + r.width / 2;
      cy = r.top + r.height / 2;
    }
    for (let i = 0; i < count; i++) {
      const angle = (Math.PI * 2 * i) / count + (Math.random() - 0.5) * 0.4;
      const speed = 4 + Math.random() * 7.5;
      particles.push({
        x: cx,
        y: cy,
        vx: Math.cos(angle) * speed,
        vy: Math.sin(angle) * speed - 4.5,
        rot: Math.random() * Math.PI,
        vrot: (Math.random() - 0.5) * 0.22,
        size: i % 3 === 0 ? 18 : 10,
        sym: i % 3 === 0 ? symbols[i % symbols.length] : null,
        color: colors[i % colors.length],
        life: 44 + Math.floor(Math.random() * 24),
      });
    }
    if (!raf) raf = requestAnimationFrame(frame);
  }

  return { burst };
})();

/* ================= PLAYABLE PROOF STREAK TRACKER ================= */
const streak = (() => {
  const cracked = new Set();

  function render(justCompletedAll = false) {
    const countEl = byId("streak-count");
    const segs = document.querySelectorAll(".streak-seg");
    const statusBox = byId("streak-status");
    if (!countEl || !segs.length || !statusBox) return;

    const n = cracked.size;
    countEl.textContent = `${n} / 3`;
    segs.forEach((seg, idx) => {
      seg.classList.toggle("lit", idx < n);
      seg.classList.toggle("all-done", n === 3);
    });
    if (n === 3) {
      statusBox.replaceChildren(
        element("span", "Q.E.D.! 3/3 CRACKED", "qed-stamp slam"),
        link("Deal an open proof", "#ladder", "btn btn-sm btn-primary"),
      );
      if (justCompletedAll) {
        sfx.stamp();
        fx.burst(statusBox, 44);
      }
    }
  }

  function mark(id, anchorEl) {
    if (cracked.has(id)) return;
    cracked.add(id);
    const card = byId(`station-${id}`);
    if (card) {
      card.classList.add("cracked");
      const badge = card.querySelector(".station-badge");
      if (badge) badge.textContent = "Q.E.D.";
    }
    sfx.win();
    fx.burst(anchorEl || card, 24);
    render(cracked.size === 3);
  }

  return { mark };
})();

/* ================= STATION 1: TIC-TAC-TOE CORNER FORK ================= */
const forkPosition = ["X", "O", "", "", "X", "", "", "", "O"];

function initPuzzle() {
  const grid = byId("puzzle-grid");
  const reset = byId("reset");
  const feedback = byId("move-feedback");
  const foot = byId("ttt-foot");
  if (!grid || !reset || !feedback) return;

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
        const square = element("button", undefined, "square");
        square.type = "button";
        square.disabled = Boolean(mark) || move >= 0;
        const isThreat = move >= 0 && threats[i];
        square.setAttribute(
          "aria-label",
          coordinate(i) + ", " + (mark || (isThreat ? "winning square for X" : "empty")),
        );
        square.classList.toggle("threat", isThreat);
        square.classList.toggle("played", move === i);
        if (mark) square.append(element("span", mark, "stone " + mark.toLowerCase()));
        square.addEventListener("click", () => {
          draw(i);
          reset.focus({ preventScroll: true });
        });
        return square;
      }),
    );

    if (foot) foot.classList.toggle("win-state", wins.length > 1);

    if (move < 0) {
      feedback.textContent = "Play X in an empty square to create two simultaneous threats.";
    } else if (wins.length > 1) {
      feedback.textContent =
        "FORK! X threatens " + wins.join(" and ") + ". O can block only one — Q.E.D.!";
      streak.mark("ttt", grid);
    } else {
      sfx.nope();
      feedback.textContent = wins.length
        ? "Only one threat at " + wins[0] + " — O blocks it. Reset and try a corner!"
        : "O defends easily here. Hit reset and look for a double threat.";
    }
  }

  reset.addEventListener("click", () => {
    sfx.click();
    draw();
    const first = grid.querySelector("button:enabled");
    if (first) first.focus({ preventScroll: true });
  });
  draw();
}

/* ================= STATION 2: GOBBLET GOBBLERS 13-PLY ================= */
function initGobblet() {
  const grid = byId("gob-grid");
  const out = byId("gob-out");
  const sizeGroup = byId("gob-size");
  const foot = byId("gob-foot");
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
  let explored = 0;

  function draw(userTriggered = false) {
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
          cell.append("GOBBLE!", element("small", "on " + size));
        } else if (sq === p2Sq) {
          cell.classList.add("p2");
          cell.append("P2 " + size, element("small", sq));
        } else if (sq === p3Sq) {
          cell.classList.add("p3");
          cell.append("P1 L", element("small", "ply 3"));
        } else {
          cell.append(element("small", sq));
        }
        cell.setAttribute(
          "aria-label",
          sq === "B2" ? "B2, Player 1 Large" : "Play Player 2 at " + sq,
        );
        if (sq !== "B2") {
          cell.addEventListener("click", () => {
            p2Sq = sq;
            sfx.click();
            draw(true);
          });
        }
        return cell;
      }),
    );

    out.textContent = gobble
      ? "Ply 3: gobble " +
        p2Sq +
        " with your 2nd Large — forced win in ≤ " +
        ply +
        " plies (" +
        orbit +
        ", 55-node DAG)."
      : "Ply 3: drop your 2nd Large on " +
        p3Sq +
        " — forced win in ≤ 13 plies (" +
        orbit +
        ", sharp by no_win_in_11).";

    if (userTriggered) {
      explored += 1;
      if (explored >= 2) {
        if (foot) foot.classList.add("win-state");
        streak.mark("gobblet", grid);
      }
    }
  }

  sizeGroup.addEventListener("click", (event) => {
    const btn = event.target.closest("button[data-sz]");
    if (!btn) return;
    size = btn.dataset.sz;
    sfx.click();
    for (const b of sizeGroup.querySelectorAll("button"))
      b.setAttribute("aria-pressed", String(b === btn));
    draw(true);
  });
  draw(false);
}

/* ================= STATION 3: COUP BAYES & COIN RACE ================= */
function initCoup() {
  const pInput = byId("coup-p");
  const cInput = byId("coup-c");
  const evBox = byId("coup-ev");
  const rc1 = byId("rc1");
  const rc2 = byId("rc2");
  const raceModeGroup = byId("race-mode");
  if (!pInput || !cInput || !evBox || !rc1 || !rc2 || !raceModeGroup) return;

  let mode = "duke";
  let lastChallenge = null;

  function draw(userTriggered = false) {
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
        (challenge ? "CHALLENGE Contessa!" : "PASS — do not challenge") +
          " (threshold p_C < " +
          (thresh * 100).toFixed(1) +
          "%)",
      ),
      element("span", "EV = " + (ev >= 0 ? "+" : "") + ev.toFixed(2)),
    );

    if (userTriggered && lastChallenge !== null && lastChallenge !== challenge) {
      streak.mark("coup", evBox);
    }
    lastChallenge = challenge;

    const c1 = Math.max(0, Math.min(12, Number(rc1.value) || 0));
    const c2 = Math.max(0, Math.min(12, Number(rc2.value) || 0));
    if (mode === "duke") {
      const p1Wins = c1 >= 7 || c1 >= c2;
      byId("race-out").textContent =
        (p1Wins ? "P1 forced win" : "P2 forced win") +
        " · Duke-blocked: P1 wins iff c₁ ≥ 7 or c₁ ≥ c₂. Assassin Nash: bluff 1/4, V* = −3/10.";
    } else {
      const t1 = Math.ceil(Math.max(0, 7 - c1) / 2);
      const t2 = Math.ceil(Math.max(0, 7 - c2) / 2);
      byId("race-out").textContent =
        (t1 <= t2 ? "P1 forced win" : "P2 forced win") +
        " · " +
        t1 +
        " vs " +
        t2 +
        " Foreign-Aid turns to reach 7 coins. Turn-1 Duke Nash: bluff 26/77.";
    }
  }

  [pInput, cInput, rc1, rc2].forEach((el) =>
    el.addEventListener("input", () => draw(true)),
  );
  raceModeGroup.addEventListener("click", (event) => {
    const btn = event.target.closest("button[data-rm]");
    if (!btn) return;
    mode = btn.dataset.rm;
    sfx.click();
    for (const b of raceModeGroup.querySelectorAll("button"))
      b.setAttribute("aria-pressed", String(b === btn));
    draw(true);
  });
  draw(false);
}

/* ================= CATALOG, LADDER & DEAL SLOT MACHINE ================= */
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

/* One icon per game (Tabler, MIT) on a soft tile tinted per game */
const gameTints = ["#ffe1cf", "#d9ecff", "#dff1e8", "#fff0c9", "#f1e3ff"];
function gameThumb(id) {
  let hash = 0;
  for (const ch of id) hash = (hash * 31 + ch.charCodeAt(0)) >>> 0;
  const thumb = element("span", undefined, "q-thumb");
  thumb.style.setProperty("--tint", gameTints[hash % gameTints.length]);
  const img = document.createElement("img");
  img.src = "icons/games/" + id + ".svg";
  img.alt = "";
  img.width = 30;
  img.height = 30;
  img.loading = "lazy";
  img.addEventListener("error", () => img.remove());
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

function problemRow(p, catalog) {
  const row = element("article", undefined, "question");
  const trigger = element("button", undefined, "question-trigger");
  trigger.type = "button";
  trigger.setAttribute("aria-expanded", "false");

  const main = element("div", undefined, "q-main");
  const meta = element("div", undefined, "q-meta");
  meta.append(
    element("span", gameName(p.game), "game-name"),
    element("span", "+" + p.points + " pts", "pts-chip"),
  );
  main.append(meta, element("span", p.title, "question-title"));

  const end = element("div", undefined, "row-end");
  const plus = element("span", "+", "plus");
  plus.setAttribute("aria-hidden", "true");
  end.append(element("span", statuses[p.status] || p.status, "status " + p.status), plus);
  trigger.append(gameThumb(p.game), main, end);

  const body = element("div", undefined, "question-body");
  body.hidden = true;
  body.append(
    element("p", p.description),
    element(
      "p",
      [
        catalog.categories[p.category],
        p.literature === "known" ? "Known in the literature" : "Open in the literature",
      ].join(" · "),
    ),
  );
  if (p.solved_by.length) {
    body.append(
      element(
        "p",
        "Credited to " +
          p.solved_by.map((h) => "@" + h).join(", ") +
          (p.ai_assisted ? " with " + p.ai_assisted : "") +
          ".",
      ),
    );
  }
  if (p.needs.length) body.append(element("p", "Needed: " + p.needs.join(", ")));

  const actions = element("div", undefined, "q-actions");
  actions.append(link("Catalog TOML", repository + "catalog/" + p.id + ".toml", "btn btn-sm"));
  if (p.status !== "proposed") {
    actions.append(
      link("Lean statement", repository + "Problems/" + p.id + ".lean", "btn btn-sm"),
    );
  }
  if (["solved", "disproved"].includes(p.status)) {
    actions.append(
      link("Read proof", repository + "Solutions/" + p.id + ".lean", "btn btn-sm"),
    );
  }
  p.videos.forEach((v) => actions.append(link(v.title, v.url, "btn btn-sm")));

  const verb =
    p.status === "proposed"
      ? "formalize"
      : p.status === "formalized"
        ? "prove"
        : "golf or film";
  const agentBtn = element("button", "Copy AI agent prompt", "btn btn-sm btn-primary");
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

  body.append(actions);
  row.dataset.id = p.id;
  row.append(trigger, body);

  trigger.addEventListener("click", () => {
    const next = !row.classList.contains("is-open");
    setRowOpen(row, next);
    sfx.click();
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
  wrap.innerHTML = `<svg viewBox="0 0 24 24" width="22" height="22" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round">${paths}</svg>`;
  return wrap;
}

function initCatalog(catalog) {
  const problems = catalog.problems;
  const games = [...new Set(problems.map((p) => p.game))];
  games.sort((a, b) => gameName(a).localeCompare(gameName(b)));

  const totals = (key) => problems.filter((p) => p.status === key).length;
  const setTxt = (id, val) => {
    const el = byId(id);
    if (el) el.textContent = String(val);
  };
  setTxt("t-games", games.length);
  setTxt("t-open", totals("formalized"));
  setTxt("t-prop", totals("proposed"));
  setTxt("t-solved", totals("solved") + totals("disproved"));

  const game = byId("game");
  const topic = byId("topic");
  const tiersEl = byId("tiers");
  const allTiersBtn = byId("all-tiers-btn");
  const questionsEl = byId("questions");
  if (!game || !topic || !tiersEl || !questionsEl) return;

  games.forEach((id) => game.add(new Option(gameName(id), id)));
  const featuredGame = new URLSearchParams(location.search).get("game");
  if (games.includes(featuredGame)) game.value = featuredGame;

  const defaultTier = "1"; // Classic
  let tier = game.value === "all" ? defaultTier : "all";
  let openOnly = false;

  const tierNames = { all: "All tiers" };
  for (const [value, name] of Object.entries(catalog.tiers)) {
    tierNames[value] = withoutEmoji(name);
  }

  Object.entries(catalog.categories).forEach(([id, name]) => topic.add(new Option(name, id)));

  // Build unified interactive Tier Boss Selector tiles (merges progress bars + filter buttons!)
  tiersEl.replaceChildren();
  for (const [tierKey, label] of Object.entries(catalog.tiers)) {
    const inTier = problems.filter((p) => String(p.tier) === tierKey);
    const solved = inTier.filter((p) => ["solved", "disproved"].includes(p.status)).length;
    const open = inTier.filter((p) => p.status === "formalized").length;
    const total = Math.max(1, inTier.length);

    const tile = element("button", undefined, "meter-tile");
    tile.type = "button";
    tile.value = tierKey;
    const head = element("span", undefined, "meter-head");
    const name = element("span", undefined, "meter-name");
    name.append(
      element("span", tierKey, "meter-disc" + (tierKey === "4" ? " is-boss" : "")),
      element("span", withoutEmoji(label)),
    );
    head.append(name, element("span", catalog.rules.solve[tierKey] + " pts", "meter-pts"));
    const track = element("span", undefined, "meter-track");
    const sBar = element("span", undefined, "meter-solved");
    sBar.style.width = `${Math.round((solved / total) * 100)}%`;
    const oBar = element("span", undefined, "meter-open");
    oBar.style.width = `${Math.round((open / total) * 100)}%`;
    track.append(sBar, oBar);
    tile.append(
      head,
      track,
      element("span", `${open} open · ${solved} proved`, "meter-foot"),
    );
    tile.addEventListener("click", () => {
      tier = tierKey;
      sfx.click();
      filter();
    });
    tiersEl.append(tile);
  }

  const statusOrder = { solved: 0, disproved: 0, formalized: 1, proposed: 2 };

  function filter() {
    const items = problems
      .filter(
        (p) =>
          !isProved(p) &&
          (game.value === "all" || p.game === game.value) &&
          (tier === "all" || String(p.tier) === tier) &&
          (topic.value === "all" || p.category === topic.value) &&
          (!openOnly || p.status === "formalized"),
      )
      .sort((a, b) => (statusOrder[a.status] ?? 9) - (statusOrder[b.status] ?? 9));

    const name =
      game.value === "all" ? tierNames[tier] : gameName(game.value) + " · " + tierNames[tier];
    byId("result-count").textContent =
      name +
      (openOnly ? " (Open only)" : "") +
      " · " +
      items.length +
      (items.length === 1 ? " challenge" : " challenges");

    questionsEl.replaceChildren(...items.map((p) => problemRow(p, catalog)));
    if (!items.length) {
      questionsEl.append(
        element(
          "p",
          "Nothing open matches this filter. Try All tiers, or golf a proved one in the record book below.",
        ),
      );
    }
    for (const button of tiersEl.children) {
      button.setAttribute("aria-pressed", String(button.value === tier));
    }
    if (allTiersBtn) {
      allTiersBtn.setAttribute("aria-pressed", String(tier === "all"));
    }
  }

  if (allTiersBtn) {
    allTiersBtn.addEventListener("click", () => {
      tier = tier === "all" ? defaultTier : "all";
      sfx.click();
      filter();
    });
  }

  game.addEventListener("change", () => {
    tier = "all";
    sfx.click();
    filter();
  });
  topic.addEventListener("change", () => {
    sfx.click();
    filter();
  });

  const openBtn = byId("open-only-btn");
  if (openBtn) {
    openBtn.addEventListener("click", () => {
      openOnly = !openOnly;
      openBtn.setAttribute("aria-pressed", String(openOnly));
      sfx.click();
      filter();
    });
  }

  for (const chip of document.querySelectorAll(".game-chip")) {
    chip.addEventListener("click", (e) => {
      const targetGame = new URL(chip.href).searchParams.get("game");
      if (targetGame && games.includes(targetGame)) {
        e.preventDefault();
        game.value = targetGame;
        topic.value = "all";
        tier = "all";
        openOnly = false;
        if (openBtn) openBtn.setAttribute("aria-pressed", "false");
        sfx.click();
        filter();
        byId("ladder").scrollIntoView({ behavior: "smooth" });
      }
    });
  }

  // Slot-machine Deal an Open Challenge button
  const dealBtn = byId("deal-btn");
  const dealBanner = byId("deal-banner");
  const dealReel = byId("deal-reel");
  if (dealBtn) {
    let lastDealt = "";
    let spinning = false;
    dealBtn.addEventListener("click", () => {
      if (spinning) return;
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

      spinning = true;
      if (dealBanner) dealBanner.classList.add("active");
      let ticks = 0;
      const maxTicks = 7;
      const timer = setInterval(() => {
        const rand = pool[Math.floor(Math.random() * pool.length)];
        if (dealReel) {
          dealReel.textContent = "Dealing… " + gameName(rand.game) + " (+" + rand.points + " pts)";
        }
        sfx.tick();
        ticks += 1;
        if (ticks >= maxTicks) {
          clearInterval(timer);
          spinning = false;
          tier = String(pick.tier);
          if (game.value !== "all" && pick.game !== game.value) game.value = "all";
          if (topic.value !== "all" && pick.category !== topic.value) topic.value = "all";
          filter();
          if (dealReel) {
            dealReel.textContent =
              "DEALT: " + gameName(pick.game) + " — " + pick.title + " (+" + pick.points + " pts)";
          }
          const target = questionsEl.querySelector(`[data-id="${CSS.escape(pick.id)}"]`);
          if (target) {
            setRowOpen(target, true);
            target.classList.add("dealt-flash");
            setTimeout(() => target.classList.remove("dealt-flash"), 1600);
            target.scrollIntoView({ block: "nearest", behavior: "smooth" });
            sfx.win();
            fx.burst(dealBtn, 22);
          }
        }
      }, 55);
    });
  }

  filter();

  // Proved problems leave the ladder and become golf targets
  const golfList = byId("golf-list");
  if (golfList) {
    const proved = problems.filter(isProved).sort((a, b) => b.tier - a.tier);
    golfList.replaceChildren(...proved.map((p) => problemRow(p, catalog)));
    if (!proved.length) golfList.append(element("p", "The first proof opens the course."));
  }

  // Leaderboard & Collectible Achievement Stamp Cabinet
  const lb = byId("lb");
  const ach = byId("ach");
  const achSummary = byId("ach-summary");
  const achievements = catalog.rules.achievements;
  const earnedIds = new Set(catalog.leaderboard.flatMap((p) => p.achievements || []));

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

  if (ach) {
    ach.replaceChildren();
    const entries = Object.entries(achievements);
    let earnedCount = 0;
    entries.forEach(([id, a]) => {
      const earned = earnedIds.has(id);
      if (earned) earnedCount += 1;
      const card = element("div", undefined, "ach-sticker" + (earned ? " is-earned" : ""));
      const top = element("div", undefined, "ach-top");
      top.append(badgeSvg(id), element("span", earned ? "EARNED" : "OPEN", "ach-pill"));
      card.append(top, element("strong", withoutEmoji(a.name)), element("span", a.how));
      ach.append(card);
    });
    if (achSummary) {
      achSummary.textContent = `${earnedCount} of ${entries.length} stamps unlocked`;
    }
  }

  // Videos
  const vids = byId("vids");
  if (vids) {
    vids.replaceChildren();
    const films = problems.flatMap((p) => p.videos.map((v) => ({ ...v, problem: p.title })));
    if (!films.length) {
      vids.append(
        element("p", "The screening room is wide open—claim the first Director badge (+5 pts)!"),
      );
    } else {
      films.forEach((v) => {
        const entry = element("p");
        entry.append(
          link(v.title, v.url),
          document.createTextNode(" · " + v.problem + " · " + v.by.map((h) => "@" + h).join(", ")),
        );
        vids.append(entry);
      });
    }
  }
}

/* ================= COPY & SFX CONTROLS ================= */
async function copyText(button, text, sourceEl) {
  const original = button.textContent;
  sfx.click();
  try {
    await navigator.clipboard.writeText(text);
    button.textContent = "Copied";
    fx.burst(button, 14);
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

const sfxToggle = byId("sfx-toggle");
if (sfxToggle) {
  sfxToggle.addEventListener("click", () => {
    const next = !sfx.enabled;
    sfx.setEnabled(next);
    sfxToggle.setAttribute("aria-pressed", String(next));
    const lbl = byId("sfx-label");
    if (lbl) lbl.textContent = next ? "SFX on" : "SFX off";
    if (next) sfx.click();
  });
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

initPuzzle();
initGobblet();
initCoup();

fetch("catalog.json")
  .then((response) => {
    if (!response.ok) throw new Error("Catalog unavailable");
    return response.json();
  })
  .then(initCatalog)
  .catch(() => {
    const q = byId("questions");
    if (q) {
      q.replaceChildren(
        link("Browse the challenge catalog on GitHub", repository + "PROBLEMS.md", "btn btn-sm"),
      );
    }
  });
