import { range } from "./board-games.mjs";

// Nim and take-away use the same recommendation on the homepage and in the game room.
export function stoneAdvice(kind, heaps, limit = 3) {
  if (kind !== "nim") {
    const remainder = heaps[0] % (limit + 1);
    return {
      pile: 0,
      count: remainder || 1,
      score: remainder ? 1 : -1,
      reason: remainder
        ? `Leave a multiple of ${limit + 1}. Then make each pair of turns remove ${limit + 1} stones.`
        : `The pile is already a multiple of ${limit + 1}. An opponent who complements each move can take the last stone.`,
    };
  }
  const xor = heaps.reduce((sum, size) => sum ^ size, 0);
  const pile = xor
    ? heaps.findIndex((size) => (size ^ xor) < size)
    : heaps.findIndex((size) => size > 0);
  return {
    pile,
    count: xor ? heaps[pile] - (heaps[pile] ^ xor) : 1,
    score: xor ? 1 : -1,
    reason: xor
      ? "This makes the bitwise XOR of the pile sizes zero. Restore zero after each reply."
      : "The pile sizes already XOR to zero. Every legal move gives a perfect opponent a winning reply.",
  };
}
function pileGame(id, name, start, limit) {
  const both = id === "wythoff";
  const moveLabel = ([heap, count]) =>
    `Take ${count} from ${heap === -1 ? "both piles" : "pile " + (heap + 1)}`;
  return {
    id,
    name,
    groupPiles: true,
    source: `Games/${both ? "Wythoff" : id === "nim" ? "Nim" : "SubtractionGame"}/Rules.lean`,
    rules:
      (both
        ? "Take any positive number from one pile, or equal numbers from both."
        : id === "nim"
          ? "Take any positive number from one pile."
          : `Take 1 to ${limit} stones each turn.`) +
      " Take the last stone to win.",
    start: () => [...start],
    describe: (b) => b.reduce((a, n) => a + n, 0) + " stones on the table",
    moves(board) {
      const moves = board.flatMap((n, i) =>
        range(Math.min(n, limit)).map((k) => [i, k + 1]),
      );
      if (both)
        moves.push(...range(Math.min(...board)).map((k) => [-1, k + 1]));
      return moves;
    },
    play: (b, [heap, n], t) => ({
      board: b.map((size, i) => (heap === -1 || i === heap ? size - n : size)),
      turn: -t,
    }),
    result: (b, t) => (b.some(Boolean) ? null : -t),
    label: moveLabel,
    reason:
      "Aim to leave one of the losing pairs, such as (1, 2), (3, 5), or (4, 7), in either order.",
    advice: both
      ? undefined
      : (b) => {
          const a = stoneAdvice(id, b, limit);
          return { ...a, move: [a.pile, a.count] };
        },
  };
}
// With 5 and 7 already named, every integer >= 24 is representable. Track exactly the remaining gaps.
function sylverPlay(board, number, turn) {
  const next = [...board];
  for (let i = number; i < next.length; i++) if (next[i - number]) next[i] = 1;
  return { board: next, turn: -turn };
}
const sylver = {
  id: "sylver",
  name: "Sylver coinage · 5 and 7 opening",
  source: "Games/SylverCoinage/Rules.lean",
  rules:
    "5 and 7 have already been named. Name a number of 2 or more that cannot be made by adding named numbers, with repeats allowed. The last legal move wins.",
  start() {
    const b = Array(24).fill(0);
    b[0] = 1;
    return sylverPlay(sylverPlay(b, 5, 1).board, 7, -1).board;
  },
  moves: (b) => range(24).filter((i) => i > 1 && !b[i]),
  play: sylverPlay,
  result: (b, t) => (b.includes(0, 2) ? null : -t),
  describe: (b) =>
    "Numbers still available · " +
    range(24)
      .filter((i) => i > 1 && !b[i])
      .join(", "),
  label: (m) => "Name " + m,
  reason:
    "Naming a gap also rules out its sums with every number already available to make change.",
};
const sprouts = {
  id: "sprouts",
  name: "Sprouts · one spot",
  source: "Games/Sprouts/Rules.lean",
  rules:
    "Join two spots (or a spot to itself) without crossing a line. Add a spot in the middle. At most three line ends may meet a spot. Last legal line wins.",
  start: () => [0],
  moves: ([stage]) => (stage === 0 ? [0] : stage === 1 ? [1, 2] : []),
  play: ([stage], move, t) => ({
    board: [stage === 0 ? 1 : move + 1],
    turn: -t,
  }),
  result: ([stage], t) => (stage >= 2 ? -t : null),
  describe: ([stage]) =>
    [
      "One spot, A, with three free line ends.",
      "A loop runs from A through new spot B and back to A. Both spots have one free end.",
      "A and B are joined inside the loop. Only the new midpoint has a free end.",
      "A and B are joined outside the loop. Only the new midpoint has a free end.",
    ][stage],
  label: (m) =>
    ["Draw a loop from A to A", "Join A to B inside", "Join A to B outside"][m],
  reason:
    "The opening loop leaves one free end at each of A and B. Joining them uses both ends.",
};
const sow = {
  id: "sowing",
  name: "Seed sowing · three pits a side",
  source: "catalog/Kalah/SmallBoards.toml",
  rules:
    "Sow all seeds from one of your pits counterclockwise, skipping the opposing store. Finish in your store for another turn. Finish in an empty pit on your side to capture the opposite seeds and your last seed. When either side is empty, sweep the remaining seeds into their owner’s store. Most seeds wins.",
  start: () => [2, 2, 2, 0, 2, 2, 2, 0],
  moves: (b, t) => (t === 1 ? [0, 1, 2] : [4, 5, 6]).filter((i) => b[i]),
  play(board, m, t) {
    const b = [...board],
      store = t === 1 ? 3 : 7;
    let left = b[m],
      i = m;
    b[m] = 0;
    while (left) {
      i = (i + 1) % 8;
      if (i !== (store + 4) % 8) {
        b[i]++;
        left--;
      }
    }
    if (i < store && i >= store - 3 && b[i] === 1 && b[6 - i] > 0) {
      b[store] += 1 + b[6 - i];
      b[i] = b[6 - i] = 0;
    }
    if (!b.slice(0, 3).some(Boolean) || !b.slice(4, 7).some(Boolean)) {
      for (const pit of [0, 1, 2, 4, 5, 6]) {
        b[pit < 3 ? 3 : 7] += b[pit];
        b[pit] = 0;
      }
    }
    return { board: b, turn: i === store ? t : -t };
  },
  result: (b) => (b[3] + b[7] === 12 ? Math.sign(b[3] - b[7]) : null),
  describe: (b) =>
    `Player 1 pits A–C: ${b.slice(0, 3).join(" · ")} (store ${b[3]}). Player 2 pits D–F: ${b.slice(4, 7).join(" · ")} (store ${b[7]}).`,
  label: (i) => "Sow pit " + "ABCDEF"[i < 3 ? i : i - 1],
  reason:
    "Count the last seed. An extra turn or a capture can change which store finishes ahead.",
};
export const pileGames = [
  pileGame("nim", "Nim", [3, 4, 5], Infinity),
  pileGame("takeaway", "Take-away", [13], 3),
  pileGame("bachet", "Bachet’s game · take 1–4", [17], 4),
  pileGame("wythoff", "Wythoff’s Nim", [6, 8], Infinity),
  sow,
  sylver,
  sprouts,
];
