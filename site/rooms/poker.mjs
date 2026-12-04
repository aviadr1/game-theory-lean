// "Bluffing and betting": poker variants and bluffing games (see poker-*.mjs).
export { kuhn3 } from "./poker-kuhn3.mjs";
export { leduc } from "./poker-leduc.mjs";
export { claimDuel, claimCards } from "./poker-claims.mjs";
export { standoff3 } from "./poker-standoff.mjs";
export { skullBid } from "./poker-discs.mjs";

import { kuhn3 } from "./poker-kuhn3.mjs";
import { leduc } from "./poker-leduc.mjs";
import { claimDuel, claimCards } from "./poker-claims.mjs";
import { standoff3 } from "./poker-standoff.mjs";
import { skullBid } from "./poker-discs.mjs";

export const pokerGames = [kuhn3, leduc, claimDuel, claimCards, standoff3, skullBid];
// One-line learning objective shown under each game's name in the room.
const purposes = {
  "kuhn-3": "Play against an exact three-player equilibrium, and see why three-player equilibria don't mix.",
  leduc: "Bet over two rounds with a shared card, the classic testbed for exact poker equilibria.",
  "claim-duel": "Bluff and challenge at the equilibrium rates, and watch your average approach the formula.",
  "claim-reduced": "Show that a player who never bluffs can be exploited.",
  "standoff-3": "Follow a mediator's private advice in a three-way standoff where a truce is unstable.",
  "skull-bid": "Bid on flowers you can reveal, flipping your own stack first.",
};
for (const g of pokerGames) g.purpose = purposes[g.id];
