/* Interactive Proof Playground, Tier List, Quest Dealer & Filterable Board */
(function () {
  const DATA = window.GTL_DATA;
  const METRICS = window.GTL_METRICS || {
    leanVersion: 'v4.36.0',
    totals: { theorems: 135, gamesVerified: 2, sorries: 0, lines: 15367 },
    golfBaselines: {
      gobbletStrategyNodes: 55,
      gobbletStrategyLines: 1494,
      gobbletLowerBoundNodes: 1671,
      gobbletLowerBoundLines: 11012,
      gobbletLowerBoundFiles: 11,
      coupEndgameLines: 511,
      coupEndgameTheorems: 13,
    },
  };

  // --- Theme toggle ---
  const root = document.documentElement;
  const themeBtn = document.getElementById('theme-toggle');
  const savedTheme = localStorage.getItem('gtl-theme');
  const prefersDark = window.matchMedia && window.matchMedia('(prefers-color-scheme: dark)').matches;
  const initialTheme = savedTheme || (prefersDark ? 'dark' : 'light');

  function applyTheme(theme) {
    root.setAttribute('data-theme', theme);
    if (themeBtn) {
      themeBtn.textContent = theme === 'dark' ? 'Light mode' : 'Dark mode';
      themeBtn.setAttribute('aria-label', `Switch to ${theme === 'dark' ? 'light' : 'dark'} mode`);
    }
  }
  applyTheme(initialTheme);

  if (themeBtn) {
    themeBtn.addEventListener('click', () => {
      const next = root.getAttribute('data-theme') === 'dark' ? 'light' : 'dark';
      localStorage.setItem('gtl-theme', next);
      applyTheme(next);
    });
  }

  // --- Toast helper ---
  const toastEl = document.getElementById('toast');
  let toastTimer = null;
  function showToast(msg) {
    if (!toastEl) return;
    toastEl.textContent = msg;
    toastEl.classList.add('show');
    clearTimeout(toastTimer);
    toastTimer = setTimeout(() => toastEl.classList.remove('show'), 2200);
  }

  async function copyText(text, label) {
    try {
      await navigator.clipboard.writeText(text);
      showToast(label || 'Copied to clipboard!');
    } catch {
      const ta = document.createElement('textarea');
      ta.value = text;
      document.body.appendChild(ta);
      ta.select();
      document.execCommand('copy');
      ta.remove();
      showToast(label || 'Copied to clipboard!');
    }
  }

  // --- Populate live telemetry ---
  const setText = (id, val) => {
    const el = document.getElementById(id);
    if (el) el.textContent = String(val);
  };
  setText('stat-lean', METRICS.leanVersion);
  setText('stat-theorems', METRICS.totals.theorems);
  setText('stat-games', METRICS.totals.gamesVerified);
  setText('stat-golf', METRICS.golfBaselines.gobbletStrategyNodes);
  setText('stat-quests', DATA.quests.length);
  setText(
    'record-strategy',
    `${METRICS.golfBaselines.gobbletStrategyNodes} nodes · ${METRICS.golfBaselines.gobbletStrategyLines.toLocaleString()} LoC`
  );
  setText(
    'record-lowerbound',
    `${METRICS.golfBaselines.gobbletLowerBoundNodes.toLocaleString()} nodes · ${METRICS.golfBaselines.gobbletLowerBoundLines.toLocaleString()} LoC`
  );
  setText(
    'record-coup',
    `${METRICS.golfBaselines.coupEndgameLines} LoC · ${METRICS.golfBaselines.coupEndgameTheorems} theorems`
  );

  // --- Agent Quest Dealer ---
  let activeQuest = DATA.quests[0];

  function buildAgentPrompt(quest) {
    return `Read ${DATA.rawBase}/JOIN.md and AGENTS.md, then help me complete quest ${quest.id} ("${quest.title}").`;
  }

  function buildIssueUrl(quest) {
    const title = encodeURIComponent(`[${quest.id}] ${quest.title}`);
    return `${DATA.repoUrl}/issues/new?template=${quest.template}&title=${title}`;
  }

  function renderDealtQuest(quest) {
    activeQuest = quest;
    setText('dealt-id', quest.id);
    setText('dealt-xp', `+${quest.xp} XP`);
    setText('dealt-name', quest.title);
    setText('dealt-desc', quest.description);
    setText('agent-prompt-text', buildAgentPrompt(quest));
    const claimLink = document.getElementById('dealt-claim-link');
    if (claimLink) claimLink.href = buildIssueUrl(quest);
  }

  renderDealtQuest(DATA.quests[0]);

  document.getElementById('deal-quest-btn')?.addEventListener('click', () => {
    const candidates = DATA.quests.filter((q) => q.id !== activeQuest.id);
    const pick = candidates[Math.floor(Math.random() * candidates.length)];
    renderDealtQuest(pick);
    showToast(`Dealt quest ${pick.id}: ${pick.title}`);
  });

  document.getElementById('copy-prompt-btn')?.addEventListener('click', () => {
    copyText(buildAgentPrompt(activeQuest), `Copied prompt for ${activeQuest.id}!`);
  });

  // --- Playground Tabs ---
  const tabBtns = document.querySelectorAll('.tab-btn');
  const panels = document.querySelectorAll('.playground-panel');
  tabBtns.forEach((btn) => {
    btn.addEventListener('click', () => {
      const target = btn.dataset.tab;
      tabBtns.forEach((b) => b.setAttribute('aria-selected', String(b === btn)));
      panels.forEach((p) => {
        p.hidden = p.id !== `panel-${target}`;
      });
    });
  });

  // --- Playground Tab 1: Gobblet Gobblers 13-Ply Optimal Opening Explorer ---
  // Squares: 0=a1, 1=b1, 2=c1, 3=a2, 4=b2 (center), 5=c2, 6=a3, 7=b3, 8=c3
  const COORDS = ['a1', 'b1', 'c1', 'a2', 'b2', 'c2', 'a3', 'b3', 'c3'];
  const CORNERS = new Set([0, 2, 6, 8]);
  // For each non-center square, pick an adjacent corner (matching Strategy.lean rule)
  const ADJACENT_CORNER = {
    0: 2, // a1 -> c1
    1: 0, // b1 -> a1
    2: 0, // c1 -> a1
    3: 0, // a2 -> a1
    5: 2, // c2 -> c1
    6: 8, // a3 -> c3
    7: 6, // b3 -> a3
    8: 6, // c3 -> a3
  };

  let p2Size = 'large';
  let p2Square = 0; // default: Large at corner a1

  function renderGobblet() {
    const boardEl = document.getElementById('gobblet-board');
    if (!boardEl) return;

    const isCorner = CORNERS.has(p2Square);
    const orbitType = isCorner ? 'Corner' : 'Edge';
    let p1ReplySq;
    let p1ActionText;
    let plyBound;
    let gobbled = false;

    if (p2Size === 'small' || p2Size === 'medium') {
      p1ReplySq = p2Square;
      gobbled = true;
      p1ActionText = `Gobble Player 2’s ${p2Size.toUpperCase()} on ${COORDS[p2Square]} immediately with your second Large!`;
      plyBound = p2Size === 'medium' ? 'Forced win in ≤ 9 plies' : 'Forced win in ≤ 11 plies';
    } else {
      p1ReplySq = ADJACENT_CORNER[p2Square];
      p1ActionText = `Drop your second Large on adjacent corner ${COORDS[p1ReplySq]} (adjacent to ${COORDS[p2Square]}).`;
      plyBound = 'Forced win in ≤ 13 plies (exact optimum!)';
    }

    boardEl.innerHTML = '';
    for (let i = 0; i < 9; i++) {
      const cell = document.createElement('button');
      cell.type = 'button';
      cell.className = 'board-cell';
      cell.setAttribute('aria-label', `Square ${COORDS[i]}`);

      const coord = document.createElement('span');
      coord.className = 'cell-coord';
      coord.textContent = COORDS[i];
      cell.appendChild(coord);

      if (i === 4) {
        cell.disabled = true;
        const p = document.createElement('div');
        p.className = 'piece p1 large';
        p.textContent = 'L1';
        p.title = 'Ply 1: Player 1 opens Large → Center (b2)';
        cell.appendChild(p);
      } else {
        if (i === p1ReplySq && gobbled) {
          cell.classList.add('is-reply');
          const p = document.createElement('div');
          p.className = 'piece p1 large gobbled-ring';
          p.textContent = 'L1';
          p.title = `Ply 3: Player 1 gobbles Player 2’s ${p2Size} at ${COORDS[i]}`;
          cell.appendChild(p);
        } else if (i === p2Square) {
          const p = document.createElement('div');
          p.className = `piece p2 ${p2Size}`;
          p.textContent = p2Size[0].toUpperCase() + '2';
          p.title = `Ply 2: Player 2 plays ${p2Size} at ${COORDS[i]}`;
          cell.appendChild(p);
        } else if (i === p1ReplySq) {
          cell.classList.add('is-reply');
          const p = document.createElement('div');
          p.className = 'piece p1 large';
          p.textContent = 'L1';
          p.title = `Ply 3: Player 1 optimal reply Large → ${COORDS[i]}`;
          cell.appendChild(p);
        }
        cell.addEventListener('click', () => {
          p2Square = i;
          renderGobblet();
        });
      }
      boardEl.appendChild(cell);
    }

    setText('gobblet-ply-badge', plyBound);
    setText(
      'gobblet-orbit-text',
      `Ply 2: Player 2 plays ${p2Size.toUpperCase()} on ${orbitType} (${COORDS[p2Square]}) — 1 of 6 canonical D4 replies.`
    );
    setText('gobblet-reply-text', p1ActionText);
  }

  document.querySelectorAll('.size-btn').forEach((btn) => {
    btn.addEventListener('click', () => {
      p2Size = btn.dataset.size;
      document.querySelectorAll('.size-btn').forEach((b) => b.classList.toggle('active', b === btn));
      renderGobblet();
    });
  });

  document.querySelectorAll('.preset-btn').forEach((btn) => {
    btn.addEventListener('click', () => {
      p2Size = btn.dataset.size;
      p2Square = Number(btn.dataset.sq);
      document.querySelectorAll('.size-btn').forEach((b) => b.classList.toggle('active', b.dataset.size === p2Size));
      renderGobblet();
    });
  });

  renderGobblet();

  // --- Playground Tab 2: Coup! Bluffing & Coin-Race Lab ---
  const pcSlider = document.getElementById('coup-pc');
  const contSlider = document.getElementById('coup-c');

  function renderContessa() {
    if (!pcSlider || !contSlider) return;
    const pC = Number(pcSlider.value) / 100;
    const c = Number(contSlider.value) / 100;
    const threshold = (1 - c) / 2;
    const challengeEv = 1 - 2 * pC;
    const shouldChallenge = pC < threshold;

    setText('coup-pc-val', `${Math.round(pC * 100)}%`);
    setText('coup-c-val', c >= 0 ? `+${c.toFixed(2)}` : c.toFixed(2));
    setText('coup-threshold-val', `${(threshold * 100).toFixed(1)}%`);
    setText('coup-ev-val', challengeEv >= 0 ? `+${challengeEv.toFixed(2)}` : challengeEv.toFixed(2));

    const verdictEl = document.getElementById('coup-verdict');
    if (verdictEl) {
      verdictEl.className = `verdict-strong ${shouldChallenge ? 'verdict-challenge' : 'verdict-accept'}`;
      verdictEl.textContent = shouldChallenge
        ? `CHALLENGE! (p_C = ${(pC * 100).toFixed(1)}% < ${(threshold * 100).toFixed(1)}%)`
        : `ACCEPT BLOCK (p_C = ${(pC * 100).toFixed(1)}% ≥ ${(threshold * 100).toFixed(1)}%)`;
    }
  }

  pcSlider?.addEventListener('input', renderContessa);
  contSlider?.addEventListener('input', renderContessa);

  document.querySelectorAll('.coup-preset').forEach((btn) => {
    btn.addEventListener('click', () => {
      if (pcSlider) pcSlider.value = btn.dataset.pc;
      if (contSlider) contSlider.value = btn.dataset.c;
      renderContessa();
    });
  });
  renderContessa();

  // 1v1 Coin-Race Solver (exact Lean formulas from Games/Coup/Endgame.lean)
  const c1Input = document.getElementById('race-c1');
  const c2Input = document.getElementById('race-c2');

  function renderCoinRace() {
    if (!c1Input || !c2Input) return;
    const c1 = Math.max(0, Math.min(20, Number(c1Input.value) || 0));
    const c2 = Math.max(0, Math.min(20, Number(c2Input.value) || 0));
    const dukeP1Wins = c1 >= 7 || c1 >= c2;
    const steps1 = c1 >= 7 ? 0 : Math.ceil((7 - c1) / 2);
    const steps2 = c2 >= 7 ? 0 : Math.ceil((7 - c2) / 2);
    const openP1Wins = steps1 <= steps2;

    setText(
      'race-duke-result',
      dukeP1Wins
        ? `Player 1 wins (c1=${c1} ≥ ${c1 >= 7 ? '7 (immediate Coup!)' : `c2=${c2}`})`
        : `Player 2 wins (c1=${c1} < c2=${c2} and c1 < 7)`
    );
    setText(
      'race-open-result',
      openP1Wins
        ? `Player 1 wins (${steps1} Foreign Aid turn${steps1 === 1 ? '' : 's'} vs P2’s ${steps2})`
        : `Player 2 wins (P1 needs ${steps1} turns > P2’s ${steps2})`
    );
  }

  c1Input?.addEventListener('input', renderCoinRace);
  c2Input?.addEventListener('input', renderCoinRace);
  renderCoinRace();

  // --- Tier List ---
  const tierContainer = document.getElementById('tier-list-root');
  const tierDetailEl = document.getElementById('tier-detail');
  let selectedGame = DATA.tiers[0].games[0];

  function renderTierDetail(game) {
    selectedGame = game;
    if (!tierDetailEl) return;
    const matchingQuest = DATA.quests.find((q) => q.id === game.openQuest);
    const actionHref = matchingQuest ? buildIssueUrl(matchingQuest) : `${DATA.repoUrl}/blob/main/QUESTS.md`;
    const actionText = game.status === 'verified' ? `Golf ${game.openQuest} ↗` : `Claim ${game.openQuest} ↗`;

    tierDetailEl.innerHTML = `
      <div>
        <div style="display:flex;align-items:center;gap:10px;flex-wrap:wrap;">
          <strong style="font-size:17px;">${game.name}</strong>
          <span class="pill">${game.statusLabel}</span>
          <span class="mono" style="font-size:12px;color:var(--ink-soft);">${game.theorem}</span>
        </div>
        <p style="margin:6px 0 0;color:var(--ink-muted);max-width:68ch;">${game.summary}</p>
        <div class="tag-row">
          ${game.math.map((m) => `<span class="tag">${m}</span>`).join('')}
        </div>
      </div>
      <div style="display:flex;gap:8px;flex-wrap:wrap;">
        <a class="btn btn-sm" href="${game.docUrl}" target="_blank" rel="noopener">Read Docs</a>
        <a class="btn btn-primary btn-sm" href="${actionHref}" target="_blank" rel="noopener">${actionText}</a>
      </div>
    `;
  }

  function renderTierList() {
    if (!tierContainer) return;
    tierContainer.innerHTML = '';
    DATA.tiers.forEach((row) => {
      const rowEl = document.createElement('div');
      rowEl.className = 'tier-row';

      const badge = document.createElement('div');
      badge.className = `tier-badge ${row.accent}`;
      badge.innerHTML = `<span class="tier-letter">${row.tier}</span><span class="tier-sub">${row.subtitle}</span>`;
      rowEl.appendChild(badge);

      const cards = document.createElement('div');
      cards.className = 'tier-cards';
      row.games.forEach((game) => {
        const btn = document.createElement('button');
        btn.type = 'button';
        btn.className = `tier-game-btn status-${game.status}${selectedGame.id === game.id ? ' selected' : ''}`;
        btn.innerHTML = `<span class="tier-game-name">${game.name}</span><span class="tier-game-status">${game.statusLabel}</span>`;
        btn.addEventListener('click', () => {
          renderTierDetail(game);
          renderTierList();
        });
        cards.appendChild(btn);
      });

      rowEl.appendChild(cards);
      tierContainer.appendChild(rowEl);
    });
  }

  renderTierList();
  renderTierDetail(selectedGame);

  // --- Filterable Quest Board ---
  let activeTrack = 'all';
  let activeDiff = 'all';

  function renderQuests() {
    const grid = document.getElementById('quest-grid');
    if (!grid) return;
    const filtered = DATA.quests.filter((q) => {
      const okTrack = activeTrack === 'all' || q.track === activeTrack;
      const okDiff = activeDiff === 'all' || q.difficulty.toLowerCase() === activeDiff;
      return okTrack && okDiff;
    });

    setText('quest-count-label', `Showing ${filtered.length} of ${DATA.quests.length} quests`);

    grid.innerHTML = filtered
      .map(
        (q) => `
      <article class="quest-card">
        <div>
          <div class="quest-meta">
            <span class="track-chip track-${q.track}">${q.trackLabel}</span>
            <span class="xp-pill">+${q.xp} XP</span>
          </div>
          <h3><span class="mono" style="color:var(--ink-soft);margin-right:4px;">${q.id}</span> ${q.title}</h3>
          <p>${q.description}</p>
          <div class="tag-row">
            <span class="tag">${q.difficulty}</span>
            ${q.tags.map((t) => `<span class="tag">${t}</span>`).join('')}
          </div>
        </div>
        <div class="quest-footer">
          <button type="button" class="btn btn-sm copy-quest-btn" data-id="${q.id}">Copy Agent Prompt</button>
          <a class="btn btn-sm" href="${buildIssueUrl(q)}" target="_blank" rel="noopener">Claim ↗</a>
        </div>
      </article>
    `
      )
      .join('');

    grid.querySelectorAll('.copy-quest-btn').forEach((btn) => {
      btn.addEventListener('click', () => {
        const q = DATA.quests.find((item) => item.id === btn.dataset.id);
        if (q) {
          renderDealtQuest(q);
          copyText(buildAgentPrompt(q), `Copied prompt for ${q.id}!`);
        }
      });
    });
  }

  document.querySelectorAll('[data-track]').forEach((btn) => {
    btn.addEventListener('click', () => {
      activeTrack = btn.dataset.track;
      document.querySelectorAll('[data-track]').forEach((b) => b.classList.toggle('active', b === btn));
      renderQuests();
    });
  });

  document.querySelectorAll('[data-diff]').forEach((btn) => {
    btn.addEventListener('click', () => {
      activeDiff = btn.dataset.diff;
      document.querySelectorAll('[data-diff]').forEach((b) => b.classList.toggle('active', b === btn));
      renderQuests();
    });
  });

  renderQuests();

  // --- Ranks, Badges & Leaderboard ---
  const ranksRoot = document.getElementById('ranks-root');
  if (ranksRoot) {
    ranksRoot.innerHTML = DATA.ranks
      .map(
        (r) => `
      <div class="rank-card">
        <div class="rank-symbol" aria-hidden="true">${r.symbol}</div>
        <div class="rank-name">${r.name}</div>
        <div class="rank-xp">${r.xp}+ XP</div>
        <p class="badge-desc" style="margin-top:4px;">${r.desc}</p>
      </div>
    `
      )
      .join('');
  }

  const badgesRoot = document.getElementById('badges-root');
  if (badgesRoot) {
    badgesRoot.innerHTML = DATA.badges
      .map(
        (b) => `
      <div class="badge-card">
        <div class="badge-code">${b.code}</div>
        <div class="badge-title">${b.name}</div>
        <p class="badge-desc">${b.desc}</p>
      </div>
    `
      )
      .join('');
  }

  const lbBody = document.getElementById('leaderboard-body');
  if (lbBody) {
    lbBody.innerHTML =
      DATA.leaderboard
        .map(
          (row, idx) => `
      <tr>
        <td class="mono">${idx + 1}</td>
        <td><a href="https://github.com/${row.handle}" target="_blank" rel="noopener"><strong>@${row.handle}</strong></a></td>
        <td>${row.rank}</td>
        <td class="mono"><strong>${row.xp.toLocaleString()}</strong></td>
        <td>${row.badges.map((b) => `<span class="tag">${b}</span>`).join(' ')}</td>
      </tr>
    `
        )
        .join('') +
      `
      <tr>
        <td class="mono">2</td>
        <td colspan="4" style="color:var(--ink-muted);">Your GitHub handle goes here — <a href="#quests">claim an open quest</a> to join the Hall of Fame!</td>
      </tr>
    `;
  }

  // Copy Drip install command button
  document.getElementById('copy-drip-btn')?.addEventListener('click', () => {
    copyText('npx -y github:8bitgfx/drip install', 'Copied Drip install command!');
  });
})();
