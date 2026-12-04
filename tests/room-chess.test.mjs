import { test } from "node:test";
import assert from "node:assert/strict";
import * as core from "../site/rooms/chess-core.mjs";
import * as eg from "../site/rooms/chess-endgame.mjs";
import { explain } from "../site/rooms/chess.mjs";
import { rng } from "../site/rooms/kit.mjs";

const fen = core.parseFen;
const KIWIPETE = "r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq - 0 1";
const sans = (s) => core.legalMoves(s).map((m) => core.san(s, m)).sort();
const play = (s, ...names) => names.reduce((st, n) => core.makeMove(st, core.legalMoves(st).find((m) => core.san(st, m) === n)), s);

test("perft from the start position: 20, 400, 8902", () => {
  const s = fen(core.START_FEN);
  assert.deepEqual([1, 2, 3].map((d) => core.perft(s, d)), [20, 400, 8902]);
});

test("perft from Kiwipete: 48, 2039", () => {
  const s = fen(KIWIPETE);
  assert.deepEqual([1, 2].map((d) => core.perft(s, d)), [48, 2039]);
});

test("perft on en-passant and promotion test positions", () => {
  assert.deepEqual([1, 2, 3].map((d) => core.perft(fen("8/2p5/3p4/KP5r/1R3p1k/8/4P1P1/8 w - - 0 1"), d)), [14, 191, 2812]);
  assert.deepEqual([1, 2].map((d) => core.perft(fen("rnbq1k1r/pp1Pbppp/2p5/8/2B5/8/PPP1NnPP/RNBQK2R w KQ - 1 8"), d)), [44, 1486]);
});

test("FEN round trip", () => {
  assert.equal(core.toFen(fen(KIWIPETE)), KIWIPETE);
  assert.equal(core.toFen(play(fen(core.START_FEN), "e4")), "rnbqkbnr/pppppppp/8/8/4P3/8/PPPP1PPP/RNBQKBNR b KQkq e3 0 1");
});

test("checkmate and stalemate are detected", () => {
  const mate = play(fen(core.START_FEN), "f3", "e5", "g4", "Qh4#");
  assert.deepEqual(core.outcome(mate), { winner: "b", reason: "checkmate" });
  assert.deepEqual(core.outcome(fen("7k/5Q2/6K1/8/8/8/8/8 b - - 0 1")), { winner: null, reason: "stalemate" });
  assert.equal(core.outcome(fen(core.START_FEN)), null);
});

test("castling: allowed, blocked through check, and rights lost after a king move", () => {
  const s = fen("r3k2r/8/8/8/8/8/8/R3K2R w KQkq - 0 1");
  assert.ok(sans(s).includes("O-O") && sans(s).includes("O-O-O"));
  const castled = play(s, "O-O");
  assert.equal(castled.board[core.sqIndex("g1")], "K");
  assert.equal(castled.board[core.sqIndex("f1")], "R");
  assert.equal(castled.castling, "kq");
  // A black rook on f8 attacks f1: no short castling; on d8 attacks d1: no long castling.
  assert.ok(!sans(fen("5r2/3k4/8/8/8/8/8/R3K2R w KQ - 0 1")).includes("O-O"));
  assert.ok(!sans(fen("3r4/5k2/8/8/8/8/8/R3K2R w KQ - 0 1")).includes("O-O-O"));
  // Cannot castle out of check.
  assert.ok(!sans(fen("4r3/2k5/8/8/8/8/8/R3K2R w KQ - 0 1")).some((m) => m.startsWith("O-O")));
  // b1 may be attacked for long castling (the king does not cross it).
  assert.ok(sans(fen("1r6/5k2/8/8/8/8/8/R3K2R w KQ - 0 1")).includes("O-O-O"));
  const walked = play(s, "Kd1", "Kd8", "Ke1", "Ke8");
  assert.ok(!sans(walked).some((m) => m.startsWith("O-O")));
});

test("en passant: available only right after the double step, removes the pawn", () => {
  const s = play(fen(core.START_FEN), "e4", "a6", "e5", "d5");
  assert.ok(sans(s).includes("exd6"));
  const after = play(s, "exd6");
  assert.equal(after.board[core.sqIndex("d5")], null);
  assert.equal(after.board[core.sqIndex("d6")], "P");
  const late = play(s, "a3", "a5");
  assert.ok(!sans(late).includes("exd6"));
  // Pinned along the rank: en passant would expose the king.
  assert.ok(!sans(fen("8/8/8/K2pP2r/8/8/8/7k w - d6 0 1")).includes("exd6"));
});

test("promotion offers all four pieces, with captures and check marks", () => {
  const s = fen("1n5k/P7/8/8/8/8/8/K7 w - - 0 1");
  const promos = sans(s).filter((m) => m.includes("="));
  assert.deepEqual(promos, ["a8=B", "a8=N", "a8=Q", "a8=R", "axb8=B", "axb8=N", "axb8=Q+", "axb8=R+"].sort());
  assert.equal(play(s, "axb8=N").board[core.sqIndex("b8")], "N");
});

test("draw rules: insufficient material, 50 moves, threefold repetition", () => {
  assert.ok(core.insufficientMaterial(fen("8/8/8/4k3/8/8/8/4K1N1 w - - 0 1").board));
  assert.ok(core.insufficientMaterial(fen("8/8/8/4k3/8/b7/8/2B1K3 w - - 0 1").board)); // same-coloured bishops
  assert.ok(!core.insufficientMaterial(fen("8/8/2b5/4k3/8/8/8/2B1K3 w - - 0 1").board));
  assert.ok(!core.insufficientMaterial(fen("8/8/8/4k3/8/8/8/4K1NN w - - 0 1").board));
  assert.equal(core.outcome(fen("8/8/8/4k3/8/8/8/R3K3 w - - 100 80")).reason, "50-move rule");
  const s = play(fen(core.START_FEN), "Nf3", "Nf6", "Ng1", "Ng8", "Nf3", "Nf6", "Ng1");
  assert.equal(core.outcome(s), null);
  assert.equal(core.outcome(play(s, "Ng8")).reason, "threefold repetition");
});

test("SAN disambiguates and marks mate", () => {
  assert.ok(sans(fen("k7/8/8/8/8/8/8/KN3N2 w - - 0 1")).includes("Nbd2"));
  assert.ok(sans(fen("6k1/5ppp/8/8/8/8/8/K3R3 w - - 0 1")).includes("Re8#"));
});

test("the chess bot plays only legal moves, finds mate in one, and is fast", () => {
  const random = rng(7);
  let s = fen(core.START_FEN);
  for (let i = 0; i < 16 && !core.outcome(s); i++) {
    const t = Date.now();
    const { move } = core.bestMove(s, { timeMs: 150, random });
    assert.ok(Date.now() - t < 1000);
    assert.ok(core.legalMoves(s).some((m) => core.san(s, m) === core.san(s, move)));
    s = core.makeMove(s, move);
  }
  const m = core.bestMove(fen("6k1/5ppp/8/8/8/8/8/K3R3 w - - 0 1"), { random }).move;
  assert.equal(core.san(fen("6k1/5ppp/8/8/8/8/8/K3R3 w - - 0 1"), m), "Re8#");
});

// Endgame tables.
const legalWhiteToMove = function* (kind) {
  for (let wk = 0; wk < 64; wk++)
    for (let wp = 0; wp < 64; wp++)
      for (let bk = 0; bk < 64; bk++) {
        if (wk === wp || wk === bk || wp === bk) continue;
        if (Math.max(Math.abs((wk & 7) - (bk & 7)), Math.abs((wk >> 3) - (bk >> 3))) <= 1) continue;
        if (eg.blackInCheck(kind, wk, wp, bk)) continue;
        yield [wk, wp, bk];
      }
};

for (const [kind, target] of [["q", 10], ["r", 16]]) {
  const P = kind.toUpperCase();
  const T = eg.table(kind);
  const state = (wk, wp, bk, turn) => {
    const board = Array(64).fill(null);
    board[wk] = "K";
    board[wp] = P;
    board[bk] = "k";
    return { ...fen(`8/8/8/8/8/8/8/8 ${turn} - - 0 1`), board };
  };

  test(`K${P}K: every White-to-move position is a win, in at most ${target} moves, and ${target} occurs`, () => {
    let max = 0;
    for (const [wk, wp, bk] of legalWhiteToMove(kind)) {
      const d = eg.dtmWhite(T, wk, wp, bk);
      assert.ok(d >= 1 && d <= target);
      max = Math.max(max, d);
    }
    assert.equal(max, target);
    assert.equal(T.max, target);
  });

  test(`K${P}K: table moves agree with the full chess rules`, () => {
    const random = rng(kind === "q" ? 3 : 5);
    const all = [...legalWhiteToMove(kind)];
    for (let n = 0; n < 400; n++) {
      const [wk, wp, bk] = all[Math.floor(random() * all.length)];
      const ws = state(wk, wp, bk, "w");
      const coreW = core.legalMoves(ws).map((m) => m.from + ">" + m.to).sort();
      const tbW = eg.whiteMoves(kind, wk, wp, bk).map((m) => (m.piece === "K" ? wk : wp) + ">" + m.to).sort();
      assert.deepEqual(tbW, coreW);
      // Black to move in the position after White's best move.
      const best = eg.bestWhite(T, wk, wp, bk);
      const [nk, np] = best.piece === "K" ? [best.to, wp] : [wk, best.to];
      const bs = state(nk, np, bk, "b");
      const coreB = core.legalMoves(bs).map((m) => m.to).sort();
      assert.deepEqual(eg.blackMoves(kind, nk, np, bk).map((m) => m.to).sort(), coreB);
      assert.equal(eg.dtmBlack(T, nk, np, bk), eg.dtmWhite(T, wk, wp, bk) - 1);
      if (best.dtm === 0) assert.equal(core.outcome(bs).reason, "checkmate");
      assert.equal(typeof explain(kind, wk, wp, bk, best), "string");
    }
  });

  test(`K${P}K trainer: perfect play from a hardest start mates in exactly ${target}, the defender always moves legally`, () => {
    const starts = eg.hardestStarts(T);
    assert.ok(starts.length > 0);
    for (const start of starts.slice(0, 6)) {
      let s = state(...start, "w");
      let used = 0;
      while (!core.outcome(s)) {
        const [wk, wp, bk] = [s.board.indexOf("K"), s.board.indexOf(P), s.board.indexOf("k")];
        if (s.turn === "w") {
          const b = eg.bestWhite(T, wk, wp, bk);
          const m = core.legalMoves(s).find((x) => x.from === (b.piece === "K" ? wk : wp) && x.to === b.to);
          s = core.makeMove(s, m);
          used++;
        } else {
          const r = eg.bestBlack(T, wk, wp, bk);
          const m = core.legalMoves(s).find((x) => x.from === bk && x.to === r.to);
          assert.ok(m, "defender move must be legal");
          s = core.makeMove(s, m);
        }
      }
      assert.equal(core.outcome(s).reason, "checkmate");
      assert.equal(used, target);
    }
  });

  test(`K${P}K defender takes a hanging ${P} and avoids mate otherwise`, () => {
    const random = rng(11);
    let s = state(...eg.hardestStarts(T)[0], "w");
    // A random White player: the defender must always answer legally; if the piece hangs it is taken.
    for (let i = 0; i < 60 && !core.outcome(s); i++) {
      const moves = core.legalMoves(s);
      s = core.makeMove(s, moves[Math.floor(random() * moves.length)]);
      if (core.outcome(s)) break;
      const [wk, wp, bk] = [s.board.indexOf("K"), s.board.indexOf(P), s.board.indexOf("k")];
      const r = eg.bestBlack(T, wk, wp, bk);
      const m = core.legalMoves(s).find((x) => x.from === bk && x.to === r.to);
      assert.ok(m);
      if (eg.blackMoves(kind, wk, wp, bk).some((x) => x.capture)) assert.equal(r.to, wp);
      s = core.makeMove(s, m);
    }
  });
}
