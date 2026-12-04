import assert from "node:assert/strict";
import { classicBoards } from "../site/classic-boards.mjs";
const range = (n) => Array.from({ length: n }, (_, i) => i);
let seed = 70271;
const random = () => {
  seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
  return seed / 2 ** 32;
};
const check = classicBoards.find((g) => g.id === "checkers");
function checkRef(b, t) {
  const captures = [],
    walk = [];
  // Enumerate candidate LANDINGS two diagonals away, checking the midpoint after each leg.
  function explore(c, from, path, piece) {
    const row = from >> 3,
      col = from % 8;
    let child = false;
    for (let dy = -2; dy <= 2; dy++)
      for (const dx of [-Math.abs(dy), Math.abs(dy)]) {
        if (!dy || (Math.abs(piece) === 1 && Math.sign(dy) !== t)) continue;
        const x = col + dx,
          y = row + dy,
          to = y * 8 + x;
        if (x < 0 || y < 0 || x >= 8 || y >= 8 || c[to] !== 0) continue;
        if (Math.abs(dy) === 1) {
          if (path.length === 1)
            walk.push({
              path: [from, to],
              b: c
                .with(from, 0)
                .with(to, y === (t === 1 ? 7 : 0) ? 2 * t : piece),
            });
          continue;
        }
        const mid = (from + to) / 2;
        if (c[mid] * t >= 0) continue;
        child = true;
        const promote = Math.abs(piece) === 1 && y === (t === 1 ? 7 : 0);
        const next = c
            .with(from, 0)
            .with(mid, 0)
            .with(to, promote ? 2 * t : piece),
          route = [...path, to];
        if (promote) captures.push({ path: route, b: next });
        else explore(next, to, route, piece);
      }
    if (!child && path.length > 1) captures.push({ path, b: c });
  }
  for (const i of range(64))
    if (b[i] * t > 0) explore(b.slice(0, 64), i, [i], b[i]);
  return captures.length ? captures : walk;
}
let checked = 0,
  proven = 0;
for (let run = 0; run < 30; run++) {
  let b = check.start(),
    t = 1,
    noProgress = 0,
    seen = new Map([[t + ":" + b.slice(0, 64).join(","), 1]]);
  for (let i = 0; i < 180; i++) {
    const ref = checkRef(b, t),
      key = t + ":" + b.slice(0, 64).join(",");
    const outcome = !ref.length
      ? -t
      : noProgress >= 80 || seen.get(key) >= 3
        ? 0
        : null;
    assert.equal(check.result(b, t), outcome);
    if (outcome !== null) break;
    const rm = new Map(ref.map((x) => [x.path.join(","), x.b]));
    const moves = check.moves(b, t);
    assert.equal(rm.size, moves.length);
    for (const path of moves)
      assert.deepEqual(
        check.play(b, path, t).board.slice(0, 64),
        rm.get(path.join(",")),
      );
    if (i % 5 === 0) {
      const rec = check.advice(b, t);
      assert.ok(rm.has(rec.move.join(",")));
      if (rec.score === 1) {
        const child = rm.get(rec.move.join(",")),
          opponent = checkRef(child, -t);
        assert.ok(
          opponent.every((x) =>
            checkRef(x.b, t).some((y) => checkRef(y.b, -t).length === 0),
          ),
        );
        proven++;
      }
    }
    checked++;
    const pick = ref[Math.floor(random() * ref.length)];
    if (
      Math.abs(b[pick.path[0]]) === 1 ||
      Math.abs((pick.path[0] % 8) - (pick.path[1] % 8)) === 2
    )
      noProgress = 0;
    else noProgress++;
    b = check.play(b, pick.path, t).board;
    t = -t;
    const next = t + ":" + pick.b.join(",");
    seen.set(next, (seen.get(next) || 0) + 1);
  }
}
console.log(
  "Checkers",
  checked,
  "sampled positions; exhaustive legal move/capture comparison at each; forced tactical recommendations confirmed:",
  proven,
);
const gomoku = classicBoards.find((g) => g.id === "gomoku"),
  lines = [];
for (let i = 0; i < 225; i++)
  for (const [dx, dy] of [
    [0, 1],
    [1, 0],
    [1, 1],
    [1, -1],
  ]) {
    let ex = (i % 15) + 4 * dx,
      ey = ((i / 15) | 0) + 4 * dy;
    if (ex < 0 || ey < 0 || ex >= 15 || ey >= 15) continue;
    lines.push(range(5).map((k) => i + k * (dx + 15 * dy)));
  }
function instant(b, t) {
  const moves = new Set();
  for (const line of lines) {
    const blank = line.filter((j) => !b[j]);
    if (blank.length === 1 && line.every((j) => !b[j] || b[j] === t))
      moves.add(blank[0]);
  }
  return moves;
}
let positions = 0,
  wins = 0,
  blocks = 0;
for (let run = 0; run < 30; run++) {
  let b = gomoku.start(),
    t = 1;
  for (let ply = 0; ply < 225; ply++) {
    const won = lines.some((l) => l.every((i) => b[i] === -t));
    assert.equal(gomoku.result(b, t), won ? -t : b.includes(0) ? null : 0);
    if (won || !b.includes(0)) break;
    const empty = range(225).filter((i) => !b[i]);
    assert.deepEqual(gomoku.moves(b, t), empty);
    if (ply % 3 === 0) {
      const best = gomoku.advice(b, t),
        own = instant(b, t),
        against = instant(b, -t);
      if (own.size) {
        assert.ok(own.has(best.move));
        wins++;
      } else if (against.size === 1) {
        assert.ok(against.has(best.move));
        blocks++;
      }
      assert.ok(best.score !== 1 || own.has(best.move));
      positions++;
    }
    const i = empty[Math.floor(random() * empty.length)];
    const next = gomoku.play(b, i, t);
    assert.deepEqual(next.board, b.with(i, t));
    b = next.board;
    t = next.turn;
  }
}
console.log(
  "Gomoku",
  positions,
  "sampled recommendations:",
  wins,
  "immediate wins and",
  blocks,
  "unique blocks",
);
