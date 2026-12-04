// "Boards and puzzles · bigger": larger boards and puzzles for the catalog challenges.
import { capConstructions } from "./cap-constructions.mjs";
import { cap3, cap4 } from "./boards-cap.mjs";
import { hex5, hex7 } from "./boards-hex.mjs";
import { reversi6 } from "./boards-reversi.mjs";
import { connect64 } from "./boards-connect.mjs";
import { breakers } from "./boards-breaker.mjs";
import { kalah } from "./boards-kalah.mjs";
import { go9, go19 } from "./boards-go.mjs";
import { chomp46, sylverOpen, fork, nimPairs, wythoff12 } from "./boards-small.mjs";

export const boardsGames = [
  cap3,
  cap4,
  ...capConstructions,
  hex5,
  hex7,
  reversi6,
  connect64,
  ...breakers,
  kalah,
  go9,
  go19,
  chomp46,
  sylverOpen,
  fork,
  nimPairs,
  wythoff12,
];

// One-line learning objective shown under each game's name in the room.
const purposes = {
  "cap-3": "Collect 9 of the 27 cards with no three in a line. Ten is impossible.",
  "cap-4": "Collect 20 of the 81 cards with no three in a line, the most a full SET deck allows.",
  "hex-5": "Connect your two edges. A full Hex board always has exactly one winner.",
  "hex-7": "Connect your two edges. The first player can always win, but nobody knows how in general.",
  "reversi-6": "Play 6 × 6 Reversi, which is a forced win for White with perfect play.",
  "connect-6x4": "Drop discs on a 6 × 4 board, where the second player can force a win.",
  "breaker-6": "Block an endless grid from six in a row. Whether Breaker can always do this is open.",
  "breaker-7": "Block an endless grid from seven in a row. Whether Breaker can always do this is open.",
  "breaker-8": "Block eight in a row. Breaker can, but no simple pairing strategy does it.",
  "breaker-9": "Block nine in a row with a domino pairing that answers every Maker move.",
  "kalah-6x4": "Sow seeds on the full board, where the first player can force a win.",
  "go-9": "Practise Go on 9 × 9 with area scoring and komi.",
  "go-19": "Play full-size Go. Who wins with perfect play is unknown.",
  "chomp-4x6": "Strategy stealing says the first bite wins. Find which one.",
  "sylver-open": "Name numbers that can't be made from earlier ones. Primes from 5 up are winning openings.",
  fork: "Make two threats at once so a single reply cannot stop both.",
  "nim-pairs": "Mirror every move to win from two equal heaps.",
  "wythoff-12": "Learn the golden-ratio losing pairs, starting from (1, 2).",
};
for (const g of boardsGames) g.purpose ??= purposes[g.id];
