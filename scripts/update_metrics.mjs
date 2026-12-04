#!/usr/bin/env node
/**
 * Scans GameTheory/ and Games/ to compute exact repository metrics,
 * verifies zero `sorry` / `native_decide` declarations, writes
 * `docs/data/metrics.json` & `docs/data/metrics.js`, and generates
 * theme-safe light/dark SVG visuals for README.md.
 *
 * Usage:
 *   node scripts/update_metrics.mjs          # regenerate metrics & SVGs
 *   node scripts/update_metrics.mjs --check  # verify files are up-to-date
 */

import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const ROOT = path.resolve(__dirname, '..');
const CHECK_MODE = process.argv.includes('--check');

function walkLean(dir) {
  const results = [];
  if (!fs.existsSync(dir)) return results;
  for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
    const full = path.join(dir, entry.name);
    if (entry.isDirectory()) {
      results.push(...walkLean(full));
    } else if (entry.isFile() && entry.name.endsWith('.lean')) {
      results.push(full);
    }
  }
  return results.sort();
}

function stripLeanComments(src) {
  // Remove block comments /- ... -/ (non-nested approximation sufficient for scanning) and -- line comments
  let out = src.replace(/\/-[\s\S]*?-\//g, '');
  out = out.replace(/--[^\n]*/g, '');
  return out;
}

function analyzeLeanFile(filePath) {
  const raw = fs.readFileSync(filePath, 'utf8');
  const lines = raw.split(/\r?\n/).length;
  const code = stripLeanComments(raw);
  const publicTheorems = (code.match(/^(?:protected\s+)?(?:theorem|lemma)\s+/gm) || []).length;
  const privateTheorems = (code.match(/^private\s+(?:theorem|lemma)\s+/gm) || []).length;
  const hasSorry = /\bsorry\b/.test(code);
  const hasNativeDecide = /\bnative_decide\b/.test(code);
  return {
    relPath: path.relative(ROOT, filePath).replace(/\\/g, '/'),
    lines,
    theorems: publicTheorems,
    privateTheorems,
    hasSorry,
    hasNativeDecide,
  };
}

function collectMetrics() {
  const toolchain = fs.readFileSync(path.join(ROOT, 'lean-toolchain'), 'utf8').trim();
  const leanVersion = toolchain.replace(/^leanprover\/lean4:/, '');

  const coreFiles = walkLean(path.join(ROOT, 'GameTheory')).map(analyzeLeanFile);
  const gamesDir = path.join(ROOT, 'Games');
  const gameDirs = fs
    .readdirSync(gamesDir, { withFileTypes: true })
    .filter((d) => d.isDirectory())
    .map((d) => d.name)
    .sort();

  const games = {};
  const allGameFiles = [];
  for (const g of gameDirs) {
    const files = walkLean(path.join(gamesDir, g)).map(analyzeLeanFile);
    allGameFiles.push(...files);
    games[g] = {
      files: files.length,
      lines: files.reduce((s, f) => s + f.lines, 0),
      theorems: files.reduce((s, f) => s + f.theorems, 0),
      privateTheorems: files.reduce((s, f) => s + f.privateTheorems, 0),
      sorries: files.filter((f) => f.hasSorry).length,
      nativeDecides: files.filter((f) => f.hasNativeDecide).length,
    };
  }

  // Also grab top-level root entry files
  const rootFiles = ['GameTheory.lean', 'Games.lean']
    .map((f) => path.join(ROOT, f))
    .filter((p) => fs.existsSync(p))
    .map(analyzeLeanFile);

  const allFiles = [...coreFiles, ...allGameFiles, ...rootFiles];

  // Specific golfing baselines
  const strategyFile = allGameFiles.find((f) => f.relPath === 'Games/GobbletGobblers/Strategy.lean');
  const lowerBoundFiles = allGameFiles.filter((f) => f.relPath.startsWith('Games/GobbletGobblers/LowerBound'));
  const coupEndgameFile = allGameFiles.find((f) => f.relPath === 'Games/Coup/Endgame.lean');

  return {
    leanVersion,
    totals: {
      files: allFiles.length,
      lines: allFiles.reduce((s, f) => s + f.lines, 0),
      theorems: allFiles.reduce((s, f) => s + f.theorems, 0),
      privateTheorems: allFiles.reduce((s, f) => s + f.privateTheorems, 0),
      gamesVerified: gameDirs.length,
      externalDeps: 0,
      sorries: allFiles.filter((f) => f.hasSorry).length,
      nativeDecides: allFiles.filter((f) => f.hasNativeDecide).length,
    },
    core: {
      files: coreFiles.length,
      lines: coreFiles.reduce((s, f) => s + f.lines, 0),
      theorems: coreFiles.reduce((s, f) => s + f.theorems, 0),
    },
    games,
    golfBaselines: {
      gobbletStrategyNodes: 55,
      gobbletStrategyLines: strategyFile ? strategyFile.lines : 0,
      gobbletLowerBoundNodes: 1671,
      gobbletLowerBoundLines: lowerBoundFiles.reduce((s, f) => s + f.lines, 0),
      gobbletLowerBoundFiles: lowerBoundFiles.length,
      coupEndgameLines: coupEndgameFile ? coupEndgameFile.lines : 0,
      coupEndgameTheorems: coupEndgameFile ? coupEndgameFile.theorems : 0,
    },
  };
}

function renderHeroSvg(metrics, theme) {
  const dark = theme === 'dark';
  const bg = dark ? '#111317' : '#FAF7F2';
  const card = dark ? '#191C22' : '#FFFFFF';
  const border = dark ? '#2A303B' : '#E5DEC9';
  const ink = dark ? '#F3F1EC' : '#171614';
  const muted = dark ? '#9AA3B2' : '#5E5950';
  const accent1 = dark ? '#E86A4D' : '#C84B31'; // Gobblet terracotta
  const accent2 = dark ? '#5BA0E0' : '#1D4E89'; // Coup cobalt
  const emerald = dark ? '#34B885' : '#1E7F5C'; // Kernel verified
  const gold = dark ? '#E0AA3E' : '#B87E1E';
  const gridLine = dark ? '#222731' : '#EDE6D6';
  const pillBg = dark ? '#222834' : '#F2ECE0';

  const SANS = "-apple-system, BlinkMacSystemFont, 'Segoe UI', Helvetica, Arial, sans-serif";
  const MONO = "'SFMono-Regular', Consolas, 'Liberation Mono', Menlo, monospace";

  return `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 920 330" width="920" height="330" role="img" aria-label="game-theory-lean: community arena for kernel-verified tabletop games in Lean 4">
  <defs>
    <pattern id="grid-${theme}" width="28" height="28" patternUnits="userSpaceOnUse">
      <path d="M 28 0 L 0 0 0 28" fill="none" stroke="${gridLine}" stroke-width="1"/>
    </pattern>
  </defs>

  <rect width="920" height="330" rx="18" fill="${bg}" stroke="${border}" stroke-width="1.5"/>
  <rect width="920" height="330" rx="18" fill="url(#grid-${theme})" opacity="0.65"/>

  <!-- Top accent bar -->
  <rect x="28" y="24" width="128" height="26" rx="13" fill="${pillBg}" stroke="${border}"/>
  <circle cx="44" cy="37" r="4.5" fill="${emerald}"/>
  <text x="56" y="41" font-family="${MONO}" font-size="11.5" font-weight="600" fill="${ink}">LEAN ${metrics.leanVersion}</text>

  <rect x="166" y="24" width="194" height="26" rx="13" fill="${pillBg}" stroke="${border}"/>
  <text x="180" y="41" font-family="${MONO}" font-size="11.5" font-weight="600" fill="${emerald}">0 sorry · 0 native_decide</text>

  <rect x="370" y="24" width="126" height="26" rx="13" fill="${pillBg}" stroke="${border}"/>
  <text x="384" y="41" font-family="${MONO}" font-size="11.5" font-weight="600" fill="${gold}">0 external deps</text>

  <!-- Main Title -->
  <text x="28" y="96" font-family="${SANS}" font-size="38" font-weight="800" letter-spacing="-0.8" fill="${ink}">game-theory-lean</text>
  <text x="28" y="126" font-family="${SANS}" font-size="15" fill="${muted}">Verified tabletop games, Lean 4 proof golf, math videos &amp; CI tooling.</text>

  <!-- Live telemetry strip -->
  <g transform="translate(28, 150)">
    <rect width="122" height="66" rx="12" fill="${card}" stroke="${border}"/>
    <text x="16" y="34" font-family="${MONO}" font-size="24" font-weight="700" fill="${ink}">${metrics.totals.theorems}</text>
    <text x="16" y="53" font-family="${SANS}" font-size="11.5" font-weight="600" fill="${muted}">Verified Theorems</text>

    <rect x="134" width="122" height="66" rx="12" fill="${card}" stroke="${border}"/>
    <text x="150" y="34" font-family="${MONO}" font-size="24" font-weight="700" fill="${accent1}">${metrics.totals.gamesVerified}</text>
    <text x="150" y="53" font-family="${SANS}" font-size="11.5" font-weight="600" fill="${muted}">Games in Arena</text>

    <rect x="268" width="122" height="66" rx="12" fill="${card}" stroke="${border}"/>
    <text x="284" y="34" font-family="${MONO}" font-size="24" font-weight="700" fill="${accent2}">55</text>
    <text x="284" y="53" font-family="${SANS}" font-size="11.5" font-weight="600" fill="${muted}">Gobblet DAG Golf</text>

    <rect x="402" width="122" height="66" rx="12" fill="${card}" stroke="${border}"/>
    <text x="418" y="34" font-family="${MONO}" font-size="24" font-weight="700" fill="${emerald}">5</text>
    <text x="418" y="53" font-family="${SANS}" font-size="11.5" font-weight="600" fill="${muted}">Quest Tracks</text>
  </g>

  <!-- Track pills -->
  <g transform="translate(28, 236)">
    <rect width="102" height="30" rx="8" fill="${accent1}" opacity="0.14" stroke="${accent1}" stroke-opacity="0.45"/>
    <text x="51" y="19.5" text-anchor="middle" font-family="${SANS}" font-size="12" font-weight="700" fill="${accent1}">Add a Game</text>

    <rect x="110" width="104" height="30" rx="8" fill="${accent2}" opacity="0.14" stroke="${accent2}" stroke-opacity="0.45"/>
    <text x="162" y="19.5" text-anchor="middle" font-family="${SANS}" font-size="12" font-weight="700" fill="${accent2}">Prove Results</text>

    <rect x="222" width="110" height="30" rx="8" fill="${emerald}" opacity="0.14" stroke="${emerald}" stroke-opacity="0.45"/>
    <text x="277" y="19.5" text-anchor="middle" font-family="${SANS}" font-size="12" font-weight="700" fill="${emerald}">Golf &amp; Simplify</text>

    <rect x="340" width="106" height="30" rx="8" fill="${gold}" opacity="0.14" stroke="${gold}" stroke-opacity="0.45"/>
    <text x="393" y="19.5" text-anchor="middle" font-family="${SANS}" font-size="12" font-weight="700" fill="${gold}">Math Videos</text>

    <rect x="454" width="70" height="30" rx="8" fill="${pillBg}" stroke="${border}"/>
    <text x="489" y="19.5" text-anchor="middle" font-family="${SANS}" font-size="12" font-weight="700" fill="${ink}">Tooling</text>
  </g>

  <!-- Footer callout -->
  <text x="28" y="302" font-family="${MONO}" font-size="12" fill="${muted}">$ lake build   ·   Humans &amp; AI agents welcome — Lean's kernel decides what counts.</text>

  <!-- Right-side geometric game illustration: Gobblet 3x3 board + Coup payoff card -->
  <g transform="translate(585, 34)">
    <!-- Gobblet Gobblers 3x3 board card -->
    <rect width="306" height="142" rx="14" fill="${card}" stroke="${border}" stroke-width="1.5"/>
    <text x="16" y="26" font-family="${SANS}" font-size="12.5" font-weight="700" fill="${ink}">Gobblet Gobblers</text>
    <text x="290" y="26" text-anchor="end" font-family="${MONO}" font-size="11" font-weight="700" fill="${emerald}">✓ 13-PLY EXACT</text>

    <!-- Mini 3x3 grid -->
    <g transform="translate(18, 40)">
      <rect width="84" height="84" rx="8" fill="${bg}" stroke="${border}"/>
      <line x1="28" y1="0" x2="28" y2="84" stroke="${border}" stroke-width="1"/>
      <line x1="56" y1="0" x2="56" y2="84" stroke="${border}" stroke-width="1"/>
      <line x1="0" y1="28" x2="84" y2="28" stroke="${border}" stroke-width="1"/>
      <line x1="0" y1="56" x2="84" y2="56" stroke="${border}" stroke-width="1"/>
      <!-- P1 Large Center (b2) -->
      <circle cx="42" cy="42" r="10.5" fill="${accent1}"/>
      <circle cx="42" cy="42" r="4.5" fill="${card}" opacity="0.35"/>
      <!-- P2 Large Corner (a1) -->
      <circle cx="14" cy="14" r="10" fill="${accent2}"/>
      <!-- P1 Large Adjacent Corner (c1) -->
      <circle cx="70" cy="14" r="10" fill="${accent1}"/>
      <!-- P1 Small nested/hint -->
      <circle cx="14" cy="70" r="5.5" fill="${accent1}" opacity="0.45"/>
    </g>

    <g transform="translate(118, 48)" font-family="${MONO}" font-size="11">
      <text y="12" fill="${muted}">Symmetry group</text>
      <text y="28" font-weight="700" fill="${ink}">D4 × Z2  (|G| = 16)</text>
      <text y="50" fill="${muted}">Optimal ply</text>
      <text y="66" font-weight="700" fill="${accent1}">WinsIn 13 ∧ ¬WinsIn 11</text>
    </g>

    <!-- Coup! Bluffing Card -->
    <g transform="translate(0, 156)">
      <rect width="306" height="106" rx="14" fill="${card}" stroke="${border}" stroke-width="1.5"/>
      <text x="16" y="26" font-family="${SANS}" font-size="12.5" font-weight="700" fill="${ink}">Coup! Mixed Nash</text>
      <text x="290" y="26" text-anchor="end" font-family="${MONO}" font-size="11" font-weight="700" fill="${gold}">◒ 4 SUBGAMES</text>

      <!-- Mini mixed strategy bar -->
      <text x="16" y="50" font-family="${MONO}" font-size="11" fill="${muted}">Assassin bluff = 1/4   ·   Challenge = 1/2</text>
      <rect x="16" y="60" width="274" height="12" rx="6" fill="${pillBg}"/>
      <rect x="16" y="60" width="68" height="12" rx="6" fill="${accent1}"/>
      <rect x="84" y="60" width="137" height="12" fill="${accent2}" opacity="0.8"/>
      <text x="16" y="90" font-family="${MONO}" font-size="11" font-weight="700" fill="${ink}">V* = -3/10  ·  Duke Turn-1: +286/245</text>
    </g>
  </g>
</svg>
`;
}

function renderTierBoardSvg(theme) {
  const dark = theme === 'dark';
  const bg = dark ? '#111317' : '#FAF7F2';
  const rowBg = dark ? '#191C22' : '#FFFFFF';
  const border = dark ? '#2A303B' : '#E5DEC9';
  const ink = dark ? '#F3F1EC' : '#171614';
  const muted = dark ? '#9AA3B2' : '#5E5950';
  const chipBg = dark ? '#222733' : '#F4EFE4';
  const emerald = dark ? '#34B885' : '#1E7F5C';
  const gold = dark ? '#E0AA3E' : '#B87E1E';
  const openStroke = dark ? '#3B4454' : '#D5CCB6';

  const SANS = "-apple-system, BlinkMacSystemFont, 'Segoe UI', Helvetica, Arial, sans-serif";
  const MONO = "'SFMono-Regular', Consolas, 'Liberation Mono', Menlo, monospace";

  const tiers = [
    {
      label: 'S',
      color: dark ? '#E86A4D' : '#C84B31',
      desc: 'Flagships',
      items: [
        { name: 'Gobblet Gobblers', status: 'verified', tag: '✓ 13-ply' },
        { name: 'Coup!', status: 'partial', tag: '◒ Nash + 1v1' },
        { name: 'Hex', status: 'open', tag: '○ Open' },
        { name: 'Connect Four', status: 'open', tag: '○ Open' },
      ],
    },
    {
      label: 'A',
      color: dark ? '#E0AA3E' : '#B87E1E',
      desc: 'Math Gems',
      items: [
        { name: 'Nim & Grundy', status: 'open', tag: '○ Starter' },
        { name: 'Kuhn Poker', status: 'open', tag: '○ -1/18' },
        { name: "Liar's Dice", status: 'open', tag: '○ Bayes' },
        { name: 'Santorini', status: 'open', tag: '○ D4+Gods' },
      ],
    },
    {
      label: 'B',
      color: dark ? '#5BA0E0' : '#1D4E89',
      desc: 'Fast Wins',
      items: [
        { name: 'Chomp', status: 'open', tag: '○ Steal' },
        { name: 'Dots & Boxes', status: 'open', tag: '○ Chains' },
        { name: 'Colonel Blotto', status: 'open', tag: '○ Simplex' },
        { name: 'Skull', status: 'open', tag: '○ Bluff' },
      ],
    },
  ];

  let rowsXml = '';
  tiers.forEach((tier, idx) => {
    const y = 52 + idx * 78;
    let chipsXml = '';
    tier.items.forEach((item, i) => {
      const x = 112 + i * 194;
      const isVerified = item.status === 'verified';
      const isPartial = item.status === 'partial';
      const stroke = isVerified ? emerald : isPartial ? gold : openStroke;
      const tagColor = isVerified ? emerald : isPartial ? gold : muted;
      const dash = item.status === 'open' ? ' stroke-dasharray="4 3"' : '';
      chipsXml += `
      <g transform="translate(${x}, ${y + 10})">
        <rect width="184" height="48" rx="10" fill="${chipBg}" stroke="${stroke}" stroke-width="1.3"${dash}/>
        <text x="12" y="21" font-family="${SANS}" font-size="12.5" font-weight="700" fill="${ink}">${item.name}</text>
        <text x="12" y="38" font-family="${MONO}" font-size="10.5" font-weight="600" fill="${tagColor}">${item.tag}</text>
      </g>`;
    });

    rowsXml += `
    <rect x="20" y="${y}" width="880" height="68" rx="12" fill="${rowBg}" stroke="${border}"/>
    <rect x="20" y="${y}" width="80" height="68" rx="12" fill="${tier.color}"/>
    <rect x="86" y="${y}" width="14" height="68" fill="${tier.color}"/>
    <text x="60" y="${y + 36}" text-anchor="middle" font-family="${SANS}" font-size="24" font-weight="800" fill="#FFFFFF">${tier.label}</text>
    <text x="60" y="${y + 54}" text-anchor="middle" font-family="${SANS}" font-size="10" font-weight="600" fill="#FFFFFF" opacity="0.9">${tier.desc}</text>
    ${chipsXml}`;
  });

  return `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 920 302" width="920" height="302" role="img" aria-label="Game Tier List: S, A, and B tiers showing verified, partial, and open Lean 4 quests">
  <rect width="920" height="302" rx="16" fill="${bg}" stroke="${border}" stroke-width="1.5"/>
  <text x="24" y="32" font-family="${SANS}" font-size="15" font-weight="800" fill="${ink}">Game Arena Tier List</text>
  <text x="896" y="32" text-anchor="end" font-family="${MONO}" font-size="11.5" fill="${muted}">✓ Kernel-Verified   ·   ◒ Partial (Quests Open)   ·   ○ Open Bounty</text>
  ${rowsXml}
</svg>
`;
}

function writeOrCheck(relPath, content) {
  const full = path.join(ROOT, relPath);
  if (CHECK_MODE) {
    if (!fs.existsSync(full) || fs.readFileSync(full, 'utf8') !== content) {
      console.error(`Out of date: ${relPath}. Run: node scripts/update_metrics.mjs`);
      process.exitCode = 1;
    }
    return;
  }
  fs.mkdirSync(path.dirname(full), { recursive: true });
  fs.writeFileSync(full, content, 'utf8');
  console.log(`Updated ${relPath}`);
}

const metrics = collectMetrics();

if (metrics.totals.sorries > 0 || metrics.totals.nativeDecides > 0) {
  console.error('Forbidden sorry or native_decide detected in Lean sources!', metrics.totals);
  process.exit(1);
}

const jsonOut = JSON.stringify(metrics, null, 2) + '\n';
const jsOut = `// Auto-generated by scripts/update_metrics.mjs — do not edit manually.\nwindow.GTL_METRICS = ${JSON.stringify(metrics, null, 2)};\n`;

writeOrCheck('docs/data/metrics.json', jsonOut);
writeOrCheck('docs/data/metrics.js', jsOut);
writeOrCheck('assets/hero-light.svg', renderHeroSvg(metrics, 'light'));
writeOrCheck('assets/hero-dark.svg', renderHeroSvg(metrics, 'dark'));
writeOrCheck('assets/tier-board-light.svg', renderTierBoardSvg('light'));
writeOrCheck('assets/tier-board-dark.svg', renderTierBoardSvg('dark'));

if (CHECK_MODE && !process.exitCode) {
  console.log('All metrics and SVG assets are up to date.');
}
