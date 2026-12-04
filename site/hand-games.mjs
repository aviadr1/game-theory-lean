// Payoffs are for seat one. Each round commits both choices before revealing either.
const cyclic = (n) => (a, b) =>
  a === b ? 0 : ((a - b + n) % n) % 2 === 1 ? 1 : -1;
export const handGames = [
  {
    id: "rps",
    name: "Rock–paper–scissors",
    source: "Games/RockPaperScissors/Rules.lean",
    options: ["Rock", "Paper", "Scissors"],
    rules:
      "Rock beats scissors, paper beats rock, scissors beat paper. Choose in secret; matching choices draw.",
    payoff: cyclic(3),
    hint: "Choose each gesture one third of the time. Any fixed choice has a counter, and a uniform mix gives the other player no predictable advantage.",
  },
  {
    id: "pennies",
    name: "Matching pennies",
    source: "Games/MatrixClassics/Rules.lean",
    options: ["Heads", "Tails"],
    rules:
      "Each player secretly picks a side. Player 1 wins if the coins match; Player 2 wins if they differ.",
    payoff: (a, b) => (a === b ? 1 : -1),
    hint: "Randomize heads and tails equally. A pattern lets the other player predict whether to match or differ.",
  },
  {
    id: "kicks",
    name: "Penalty kicks",
    source: "Games/MatrixClassics/Rules.lean",
    options: ["Left", "Right"],
    rules:
      "Player 1 kicks and Player 2 dives. A save is worth 0 points to the kicker. An unblocked left kick earns 1 and an unblocked right kick earns 2.",
    payoff: (a, b) => (a === b ? 0 : a + 1),
    hint: "Kicker: go left two thirds of the time. Keeper: dive right two thirds of the time. These mixes protect the expected payoff; no choice guarantees the result of one kick.",
  },
  {
    id: "five",
    name: "Five-gesture cycle",
    source: "Games/MatrixClassics/Rules.lean",
    options: ["A", "B", "C", "D", "E"],
    rules:
      "Choose one of five signs in secret. Each beats the signs one and three places behind it in the cycle A–B–C–D–E. Ties draw.",
    payoff: cyclic(5),
    hint: "Choose each sign one fifth of the time. Each beats two others and loses to two others, so a uniform mix cannot be exploited.",
  },
];
export function randomChoice(game, seat, weights) {
  if (weights) {
    let draw = Math.random() * weights.reduce((sum, w) => sum + w, 0);
    for (const [option, weight] of weights.entries()) {
      draw -= weight;
      if (draw < 0) return option;
    }
  }
  if (game.id === "kicks")
    return Math.random() < (seat === 1 ? 2 / 3 : 1 / 3) ? 0 : 1;
  return Math.floor(Math.random() * game.options.length);
}
export function payoffAgainstMix(game, seat, weights, move) {
  const total = weights.reduce((sum, w) => sum + w, 0);
  const points = weights.reduce((sum, w, i) => sum + w *
    (seat === 1 ? game.payoff(move, i) : -game.payoff(i, move)), 0);
  return `${points}/${total}`;
}
export const poker = {
  id: "kuhn",
  name: "Kuhn poker · two players",
  source: "Games/KuhnPoker/Rules.lean",
  rules:
    "Each player antes one chip and receives a different card (J < Q < K). Check or bet one chip. Facing a bet, fold or call. After two checks or a call, the higher card wins.",
};
export const cards = ["Jack", "Queen", "King"];
export function pokerOptions(history) {
  return history.endsWith("b") ? ["Fold", "Call"] : ["Check", "Bet"];
}
export function pokerPolicy(history, card) {
  // Probability of the second option: one equilibrium from the standard family (alpha = 1/3).
  const rates = {
    "": [1 / 3, 0, 1],
    x: [1 / 3, 0, 1],
    b: [0, 1 / 3, 1],
    xb: [0, 2 / 3, 1],
  };
  return rates[history][card];
}
export function pokerResult(history, deal) {
  if (history === "bf") return 1;
  if (history === "xbf") return -1;
  if (history === "xx" || history.endsWith("c"))
    return Math.sign(deal[0] - deal[1]) * (history === "xx" ? 1 : 2);
  return null;
}
