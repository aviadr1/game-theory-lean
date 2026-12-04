// "Bluffs, counters and bombs": bluffing, counter-card stacks and a deck with one bomb.
import { useStyles } from "./kit.mjs";
import { bluffGames } from "./reactions-bluff.mjs";
import { counterGames } from "./reactions-counter.mjs";
import { bombGames } from "./reactions-bomb.mjs";

// Load the shared stylesheet the first time any of these games is mounted.
export const reactionGames = [...bluffGames, ...counterGames, ...bombGames].map((game) => ({
  ...game,
  mount(view) {
    useStyles(import.meta.url, "reactions.css");
    return game.mount(view);
  },
}));

// One-line learning objective shown under each game's name in the room.
const purposes = {
  "bluff-pass": "Lie exactly half the time: any other rate can be exploited.",
  "bluff-chain": "Peek and pass a claim along a chain, and see how information cascades.",
  "counter-war": "Count counters: the card resolves exactly when the defender has no more than the owner.",
  "counter-war-super": "Add uncounterable final counters and find the new winning condition.",
  "counter-stack": "Watch a stack of reactions and triggers resolve, and find the setup that loops.",
  "bomb-draw": "Compare the exact chance of drawing the bomb with what you see over many rounds.",
  "bomb-skip": "Decide when a skip is worth playing, using the computed optimal policy.",
};
for (const g of reactionGames) g.purpose = purposes[g.id];
