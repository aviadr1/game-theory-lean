import { standardBoards } from "./board-games.mjs";

self.onmessage = ({ data: { id, board, turn, level } }) => {
  const game = standardBoards.find((g) => g.id === id);
  self.postMessage(game.advice(board, turn, level));
};
