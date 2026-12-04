// A sum of three different impartial games, played with the Sprague–Grundy strategy.
import { el, range } from "./kit.mjs";

// Each part is a pile with its own move rule; grundy(n) is its Nim-heap equivalent.
export const parts = [
  { name: "Nim heap", note: "take any number", take: (n) => range(n).map((k) => k + 1), grundy: (n) => n },
  { name: "Take 1–3", note: "take 1, 2 or 3", take: (n) => [1, 2, 3].filter((k) => k <= n), grundy: (n) => n % 4 },
  { name: "Take 1 or 2", note: "take 1 or 2", take: (n) => [1, 2].filter((k) => k <= n), grundy: (n) => n % 3 },
];
export const start = () => [5, 6, 7];
export const moves = (piles) => piles.flatMap((n, i) => parts[i].take(n).map((k) => [i, k]));
export const play = (piles, [i, k]) => piles.map((n, j) => (j === i ? n - k : n));
export const nimSum = (piles) => piles.reduce((x, n, i) => x ^ parts[i].grundy(n), 0);
// A move to a position of nim-sum 0, or null if every move loses against perfect play.
export const winningMove = (piles) => moves(piles).find((m) => nimSum(play(piles, m)) === 0) || null;

export const grundySum = {
  id: "grundy-sum",
  name: "Sum of games · three piles, three rules",
  source: "catalog/SpragueGrundy/Theorem.toml",
  purpose: "Replace each pile by the Nim heap it behaves like, then make the XOR zero.",
  rules:
    "On your turn, move in exactly one pile, following that pile's own rule. Whoever takes the last stone of the whole table wins.",
  mount(view) {
    let piles = start(),
      turn = 1;
    const seat = (t) => (view.friend ? "Player " + (t === 1 ? 1 : 2) : t === 1 ? "You" : "Computer");
    function draw() {
      view.board.replaceChildren();
      view.clearActions();
      const row = el("div", "grundy-row");
      piles.forEach((n, i) => {
        const pile = el("div", "grundy-pile");
        pile.append(el("strong", "", parts[i].name), el("span", "", "●".repeat(n) || "—"), el("small", "", `${n} left · ${parts[i].note}`));
        row.append(pile);
      });
      view.board.append(row);
      if (!piles.some(Boolean)) {
        view.status(seat(-turn) + (seat(-turn) === "You" ? " win!" : " wins!"));
        return;
      }
      view.status(seat(turn) === "You" ? "Your turn" : seat(turn) + "’s turn");
      for (const m of moves(piles))
        view.button(`${parts[m[0]].name}: take ${m[1]}`, () => {
          act(m);
        });
    }
    function act(m) {
      let said = `${seat(turn)} took ${m[1]} from ${parts[m[0]].name}.`;
      piles = play(piles, m);
      turn = -turn;
      if (!view.friend && turn === -1 && piles.some(Boolean)) {
        const reply = winningMove(piles) || moves(piles)[0];
        piles = play(piles, reply);
        said += ` Computer took ${reply[1]} from ${parts[reply[0]].name}.`;
        turn = 1;
      }
      view.say(said);
      draw();
    }
    draw();
    return {
      hint() {
        const values = piles.map((n, i) => `${parts[i].name} ≈ heap ${parts[i].grundy(n)}`).join(", ");
        const m = winningMove(piles);
        return `${values}. Their XOR is ${nimSum(piles)}. ` +
          (m ? `Take ${m[1]} from ${parts[m[0]].name} to make it 0.` : "It is already 0: every move hands your opponent a win, so make a small move and hope for a mistake.");
      },
    };
  },
};
