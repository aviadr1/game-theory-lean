// Chess and two endgame trainers (K+Q vs K, K+R vs K) for the game room.
// Rules live in chess-core.mjs, the exact endgame tables in chess-endgame.mjs;
// this file only wires them to the page.
import { el, useStyles } from "./kit.mjs";
import * as core from "./chess-core.mjs";
import * as eg from "./chess-endgame.mjs";

const GLYPH = { k: "♚", q: "♛", r: "♜", b: "♝", n: "♞", p: "♟" };
const NAME = { k: "king", q: "queen", r: "rook", b: "bishop", n: "knight", p: "pawn" };
const pieceName = (p) => `${core.colorOf(p) === "w" ? "white" : "black"} ${NAME[p.toLowerCase()]}`;
const sideName = (c) => (c === "w" ? "White" : "Black");

// Moves so far as numbered text: "1. e4 e5 2. Nf3".
function record(sans, firstTurn = "w") {
  const parts = [];
  sans.forEach((m, i) => {
    const ply = i + (firstTurn === "b" ? 1 : 0);
    if (ply % 2 === 0) parts.push(`${ply / 2 + 1}. ${m}`);
    else if (i === 0) parts.push(`1… ${m}`);
    else parts[parts.length - 1] += " " + m;
  });
  return parts.slice(-8).join("  ");
}

// Draw the 8×8 board into view.board. opts: { selected, targets, last, canPick(sq), onSquare(sq) }.
function drawBoard(view, s, opts) {
  const grid = el("div", "chess-board");
  grid.setAttribute("role", "grid");
  grid.setAttribute("aria-label", "Chess board, White at the bottom");
  for (let r = 7; r >= 0; r--)
    for (let f = 0; f < 8; f++) {
      const sq = r * 8 + f,
        p = s.board[sq];
      const b = el("button", "chess-sq " + ((r + f) % 2 ? "light" : "dark"));
      b.type = "button";
      if (p) {
        const g = el("span", "chess-piece " + (core.colorOf(p) === "w" ? "white" : "black"), GLYPH[p.toLowerCase()]);
        g.setAttribute("aria-hidden", "true");
        b.append(g);
      }
      if (f === 0) b.append(el("span", "chess-rank", String(r + 1)));
      if (r === 0) b.append(el("span", "chess-file", core.FILES[f]));
      const target = opts.targets.has(sq);
      if (sq === opts.selected) b.classList.add("selected");
      if (target) b.classList.add(p ? "target capture" : "target");
      if (opts.last && (sq === opts.last.from || sq === opts.last.to)) b.classList.add("last");
      if (p && p.toLowerCase() === "k" && opts.check === sq) b.classList.add("check");
      b.setAttribute(
        "aria-label",
        `${core.sqName(sq)}, ${p ? pieceName(p) : "empty"}${target ? ", legal target" : ""}${sq === opts.selected ? ", selected" : ""}`,
      );
      if (!(target || opts.canPick(sq) || sq === opts.selected)) b.disabled = true;
      b.addEventListener("click", () => opts.onSquare(sq));
      grid.append(b);
    }
  view.board.replaceChildren(grid);
}

// A board the human plays on by clicking a piece and then a target, or by the
// move list. play(move) is called with a legal core move.
function boardController(view, getState, isHuman, play) {
  let selected = null,
    pendingPromo = null;
  const ctl = {
    last: null,
    reset() {
      selected = null;
      pendingPromo = null;
    },
    render(extraButtons = () => {}) {
      const s = getState();
      const moves = core.legalMoves(s);
      const over = core.outcome(s, moves);
      const human = !over && isHuman();
      const mine = human ? moves : [];
      const targets = new Set(mine.filter((m) => m.from === selected).map((m) => m.to));
      drawBoard(view, s, {
        selected,
        targets,
        last: ctl.last,
        check: core.inCheck(s) ? core.kingSquare(s.board, s.turn) : null,
        canPick: (sq) => mine.some((m) => m.from === sq),
        onSquare(sq) {
          if (targets.has(sq)) {
            const options = mine.filter((m) => m.from === selected && m.to === sq);
            if (options.length > 1) pendingPromo = options;
            else {
              selected = null;
              return play(options[0]);
            }
          } else selected = selected === sq || !mine.some((m) => m.from === sq) ? null : sq;
          ctl.render(extraButtons);
          const again = view.board.querySelector(".chess-sq.selected, .chess-sq.target");
          if (again) again.focus();
        },
      });
      view.clearActions();
      if (pendingPromo) {
        const label = el("span", "chess-label", "Promote to:");
        view.actions.append(label);
        for (const m of pendingPromo)
          view.button(NAME[m.promo.toLowerCase()], () => {
            pendingPromo = null;
            selected = null;
            play(m);
          });
        view.button("Cancel", () => {
          pendingPromo = null;
          ctl.render(extraButtons);
        });
        return { moves, over };
      }
      if (human) {
        const list = selected === null ? mine : mine.filter((m) => m.from === selected);
        for (const m of list) view.button(core.san(s, m, moves), () => play(m)).setAttribute("aria-label", "Play " + core.san(s, m, moves));
      }
      extraButtons();
      return { moves, over };
    },
  };
  return ctl;
}

// Each mount gets a fresh number, so a computer move scheduled by an old match is dropped.
let mounts = 0;

export const chess = {
  id: "chess",
  name: "Chess · full rules",
  source: "catalog/Chess/Value.toml",
  rules:
    "Standard chess: click one of your pieces, then a highlighted square (or use the move buttons). Checkmate wins; stalemate, the 50-move rule, threefold repetition and insufficient material are draws.",
  mount(view) {
    useStyles(import.meta.url, "chess.css");
    const me = ++mounts;
    let s = core.parseFen(core.START_FEN),
      human = "w",
      sans = [],
      thinking = false;
    const isHuman = () => view.friend || s.turn === human;
    const ctl = boardController(view, () => s, () => isHuman() && !thinking, apply);
    function apply(m) {
      const moves = core.legalMoves(s);
      const name = core.san(s, m, moves);
      sans.push(name);
      view.say(`${view.friend ? sideName(s.turn) : s.turn === human ? "You" : "Computer"} played ${name}.`);
      s = core.makeMove(s, m);
      ctl.last = m;
      ctl.reset();
      draw();
    }
    function draw() {
      const { over } = ctl.render(() => {
        if (!view.friend && sans.length === 0 && !thinking)
          view.button(human === "w" ? "Play Black instead" : "Play White instead", () => {
            human = human === "w" ? "b" : "w";
            draw();
          });
      });
      view.describe(sans.length ? record(sans) : "White moves first.");
      if (over) {
        const who = over.winner === null ? "Draw" : view.friend ? `${sideName(over.winner)} wins` : over.winner === human ? "You win" : "Computer wins";
        view.status(`${who} · ${over.reason}`);
        return;
      }
      const check = core.inCheck(s) ? " (check)" : "";
      if (isHuman()) view.status((view.friend ? `${sideName(s.turn)} to move` : "Your turn") + check);
      else {
        view.status("Computer is thinking…" + check);
        thinking = true;
        setTimeout(() => {
          if (me !== mounts) return;
          const { move } = core.bestMove(s, { timeMs: 250 });
          thinking = false;
          apply(move);
        }, 60);
      }
    }
    draw();
    return {
      hint() {
        const over = core.outcome(s);
        const value =
          "Whether chess is a win or a draw is unknown (the challenge is open; most believe a draw). ";
        if (over) return value + "This game is over.";
        const r = core.bestMove(s, { timeMs: 250 });
        const sc = (r.score / 100) * (s.turn === "w" ? 1 : -1);
        return (
          value +
          `Heuristic suggestion for ${sideName(s.turn)}: ${core.san(s, r.move)} ` +
          `(alpha-beta search ${r.depth} plies deep, material plus piece-square scores; ` +
          `estimate ${sc >= 0 ? "+" : ""}${Math.abs(sc) > 900 ? "mate in sight" : sc.toFixed(1)} for White). ` +
          "Basics: develop knights and bishops, castle early, don't leave pieces undefended."
        );
      },
    };
  },
};

// ---- Endgame trainers ----

// Why the table's best move is good, in words a learner can use.
export function explain(kind, wk, wp, bk, move) {
  const [nk, np] = move.piece === "K" ? [move.to, wp] : [wk, move.to];
  if (eg.blackMoves(kind, nk, np, bk).length === 0) return "it is checkmate";
  const before = eg.boxSize(kind, wk, wp, bk),
    after = eg.boxSize(kind, nk, np, bk);
  if (after < before) return `it shrinks the black king's box from ${before} to ${after} squares`;
  if (move.piece === "K") {
    const df = Math.abs((nk & 7) - (bk & 7)),
      dr = Math.abs((nk >> 3) - (bk >> 3));
    if ((df === 0 && dr === 2) || (dr === 0 && df === 2))
      return "it takes the opposition (kings face each other two squares apart), so a check next drives the black king back";
    return `your king walks up to help: a lone ${NAME[kind]} cannot mate without it`;
  }
  return "it keeps the box closed and passes the move, so the black king has to give ground";
}

function trainer(kind, target) {
  const piece = kind.toUpperCase();
  const label = kind === "q" ? "queen" : "rook";
  return {
    id: kind === "q" ? "chess-kqk" : "chess-krk",
    name: `Endgame trainer · king and ${label} vs king`,
    source: kind === "q" ? "catalog/Chess/KQKMateIn10.toml" : "catalog/Chess/KRKMateIn16.toml",
    solo: true,
    rules:
      `You are White with king and ${label}; the computer defends the lone black king as well as possible. ` +
      `The start needs all ${target} moves even with perfect play: mate within ${target} of your moves to succeed. Stalemate or losing the ${label} is a draw.`,
    mount(view) {
      useStyles(import.meta.url, "chess.css");
      const me = ++mounts;
      let s = null,
        sans = [],
        used = 0,
        table = null;
      const where = () => {
        const b = s.board;
        return [b.indexOf("K"), b.indexOf(piece), b.indexOf("k")];
      };
      const ctl = boardController(view, () => s, () => s.turn === "w", apply);
      function apply(m) {
        const moves = core.legalMoves(s);
        sans.push(core.san(s, m, moves));
        s = core.makeMove(s, m);
        used++;
        let said = `You played ${sans.at(-1)}.`;
        if (!core.outcome(s)) {
          const [wk, wp, bk] = where();
          const reply = eg.bestBlack(table, wk, wp, bk);
          const cm = core.legalMoves(s).find((x) => x.from === bk && x.to === reply.to);
          sans.push(core.san(s, cm));
          s = core.makeMove(s, cm);
          said += ` Black replied ${sans.at(-1)}.`;
          m = cm;
        }
        ctl.last = m;
        ctl.reset();
        view.say(said);
        draw();
      }
      function draw() {
        const { over } = ctl.render();
        view.describe(`Moves used: ${used} of ${target}.\n${record(sans)}`);
        if (over) {
          if (over.reason === "checkmate")
            view.status(used <= target ? `Mate in ${used}! Within ${target} moves.` : `Mate, but in ${used} moves (target ${target}).`);
          else view.status(`Draw · ${over.reason === "insufficient material" ? `Black took the ${label}` : over.reason}`);
          return;
        }
        const [wk, wp, bk] = where();
        const left = eg.dtmWhite(table, wk, wp, bk);
        view.status(used + left <= target ? `Your move · ${target - used} left` : `Your move · past the ${target}-move target, but still mate it`);
      }
      view.status("Building the endgame table…");
      setTimeout(() => {
        if (me !== mounts) return;
        table = eg.table(kind);
        const starts = eg.hardestStarts(table);
        const [wk, wp, bk] = view.setup ? starts[0] : starts[Math.floor(Math.random() * starts.length)];
        const board = Array(64).fill(null);
        board[wk] = "K";
        board[wp] = piece;
        board[bk] = "k";
        s = { ...core.parseFen("8/8/8/8/8/8/8/8 w - - 0 1"), board };
        draw();
      }, 30);
      return {
        hint() {
          if (!s) return "The table is still loading.";
          if (core.outcome(s)) return "This game is over; press New match for another start.";
          const [wk, wp, bk] = where();
          const best = eg.bestWhite(table, wk, wp, bk);
          const cm = core.legalMoves(s).find((x) => x.from === (best.piece === "K" ? wk : wp) && x.to === best.to);
          const left = eg.dtmWhite(table, wk, wp, bk);
          return (
            `Best move: ${core.san(s, cm)}, because ${explain(kind, wk, wp, bk, best)}. ` +
            `With best play it is mate in ${left} from here (exact distance-to-mate table computed by retrograde analysis in this page; the defender also plays from it, always choosing the slowest mate). ` +
            (kind === "q"
              ? "Plan: use the queen a knight's move away from the king to shrink its box to the edge, never leave it with no moves (stalemate), then bring your king up."
              : "Plan: the rook cuts the king off along a rank or file; bring your king into opposition and check to push it back one row at a time.")
          );
        },
      };
    },
  };
}

export const chessKqk = trainer("q", 10);
export const chessKrk = trainer("r", 16);
export const chessGames = [chess, chessKqk, chessKrk];

// One-line learning objective shown under each game's name in the room.
const purposes = {
  chess: "Play full chess against a searching computer. Nobody knows whether perfect play wins for White or draws.",
  "chess-kqk": "Mate the lone king within 10 moves by shrinking its box with the queen.",
  "chess-krk": "Mate the lone king within 16 moves with the king and rook working together.",
};
for (const g of chessGames) g.purpose = purposes[g.id];
