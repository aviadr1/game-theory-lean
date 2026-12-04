// Plug-in games for the game room, grouped as they appear in the game picker.
// Each module under site/rooms/ exports its games; see kit.mjs for the contract.
import { grundySum } from "./grundy.mjs";
import { cubeGames } from "./cube.mjs";

export const roomGroups = [
  ["Sums and theory", [grundySum]],
  ["Cube puzzles", cubeGames],
];
