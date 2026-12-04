// Plug-in games for the game room, grouped as they appear in the game picker.
// Each module under site/rooms/ exports its games; see kit.mjs for the contract.
import { grundySum } from "./grundy.mjs";
import { chessGames } from "./chess.mjs";
import { cubeGames } from "./cube.mjs";
import { tables } from "./tables.mjs";
import { reactionGames } from "./reactions.mjs";
import { boardsGames } from "./boards.mjs";
import { pokerGames } from "./poker.mjs";

export const roomGroups = [
  ["Sums and theory", [grundySum]],
  ["Chess", chessGames],
  ["Cube puzzles", cubeGames],
  ["Tables, roles and races", tables],
  ["Bluffs, counters and bombs", reactionGames],
  ["Boards and puzzles · bigger", boardsGames],
  ["Bluffing and betting", pokerGames],
];
