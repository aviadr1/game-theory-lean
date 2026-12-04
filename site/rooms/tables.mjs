// Group "Tables, roles and races": small original games built around the mechanics of
// commercial-game challenges (hidden hands, shedding, deduction, maps and races).
import { games as cards } from "./tables-cards.mjs";
import { games as shed } from "./tables-shed.mjs";
import { games as deduce } from "./tables-deduce.mjs";
import { games as maps } from "./tables-maps.mjs";

export const tables = [...cards, ...shed, ...deduce, ...maps];

// One-line learning objective shown under each game's name in the room.
const purposes = {
  "blind-stacks": "Cooperate without seeing your own cards: every clue spends information you must use well.",
  "word-race": "Count the turns each team still needs to see when the trailing team can catch up.",
  "gem-race": "Build an engine of discounts and race to 15 points in as few turns as you can.",
  "shed-solo": "Order an open hand so each card matches the last, a puzzle that is NP-complete in general.",
  "shed-two-colour": "Find the simple rule that decides when a one- or two-colour hand can be played out.",
  "shed-runs": "Solve a small open-hand shedding endgame where stops, +2s and runs change the tempo.",
  "tunnel-deduction": "Use only the public plays to narrow down who could be the saboteur.",
  "vote-deduction": "Find the smallest set of public facts that proves a player is on the bad team.",
  "night-swap": "Follow the swaps of the night to work out which roles are certain at dawn.",
  "tile-farms": "Watch features grow and merge, and why a rival's marker can only join you through a merge.",
  "route-cut": "Blocking a route is a minimum cut: count the trains it takes to disconnect a ticket.",
  "sprouts-draw": "Draw Sprouts by hand. Every game ends within 3n − 1 moves.",
};
for (const g of tables) g.purpose = purposes[g.id];
