import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

import { checkConstruction } from "../site/rooms/cap-constructions.mjs";
import { rng } from "../site/rooms/kit.mjs";
import * as tiles from "../site/rooms/tables-maps.mjs";
import { newStacks } from "../site/rooms/tables-cards.mjs";
import { handGames, payoffAgainstMix } from "../site/hand-games.mjs";
import { runDeck, runMoves, runPlay, runPosition, runSolver } from "../site/rooms/tables-shed.mjs";

const setups = JSON.parse(readFileSync(new URL("../site/challenge-setups.json", import.meta.url)));

test("higher-dimensional cap certificates report invalid coordinates, duplicates and lines", () => {
  for (const dimension of [5, 6, 7]) {
    const prefix = "0".repeat(dimension - 1);
    const points = [0, 1, 2].map(n => prefix + n);
    assert.match(checkConstruction(prefix + "3", dimension).error, /digits/);
    assert.match(checkConstruction(points[0] + " " + points[0], dimension).error, /twice/);
    assert.match(checkConstruction(points.join(" "), dimension).error, /Line found/);
    const {size, next} = checkConstruction(points.slice(0, 2).join(" "), dimension);
    assert.equal(size, 2);
    assert.ok(next > 2);
  }
});

test("the tile challenge replays legal placements and offers a merge of rival markers", () => {
  const opening = setups["Carcassonne/MeepleLock"];
  let {state} = tiles.settle(tiles.newTiles(rng(opening.seed)));
  for (const [cell, rot, side] of opening.placements)
    state = tiles.settle(tiles.placeTile(state, cell, tiles.rotate(state.deck[0], rot), side)).state;
  assert.equal(state.turn, 0);
  const ownersShare = board => tiles.summary(board, state.markers).some(f => f.count.every(n => n > 0));
  assert.equal(ownersShare(state.board), false);
  assert.ok(tiles.placements(state.board, state.deck[0]).some(({cell, rot}) =>
    ownersShare(tiles.placeTile(state, cell, tiles.rotate(state.deck[0], rot), null).board)));
});

test("the 63-spot board has room for a legal first line and a new midpoint", () => {
  const state = tiles.newSprouts(setups["Sprouts/Sprouts63"].spots);
  const [a, b] = state.spots;
  const stroke = [a, { x: (a.x + b.x) / 2, y: a.y }, b];
  const result = tiles.checkCurve(state, stroke);
  assert.ok(result.ok, result.reason);
  const next = tiles.applyCurve(state, result);
  assert.equal(next.spots.length, 64);
  assert.equal(tiles.totalLives(next), 188);
});

test("the standard cooperative deal uses the 50-card distribution and five cards per player", () => {
  const setup = setups["Hanabi/TwoPlayerOptimalScore"];
  const state = newStacks(rng(setup.seed), setup.standardDeck);
  assert.deepEqual(state.hands.map(h => h.length), [5, 5]);
  const all = [...state.deck, ...state.hands.flat()];
  for (let c = 0; c < 5; c++)
    assert.deepEqual([1, 2, 3, 4, 5].map(v => all.filter(card => card.c === c && card.v === v).length), [3, 2, 2, 2, 1]);
  assert.equal(state.clues, 8);
});

test("matrix setups give the correct expected payoff for each seat", () => {
  const game = handGames.find(g => g.id === "kicks");
  const [kicker, keeper] = setups["MatrixClassics/PenaltyKickEquilibrium"].mix;
  for (const move of [0, 1]) {
    assert.equal(payoffAgainstMix(game, 1, keeper, move), "2/3");
    assert.equal(payoffAgainstMix(game, -1, kicker, move), "-2/3");
  }
});

test("the open-hand ending has one winning first move", () => {
  const { top, hands, stock } = setups["Taki/OpenHandSolver"].endgame;
  const {cards, state} = runPosition(runDeck(), top, hands, stock);
  const solver = runSolver(cards);
  const outcomes = runMoves(cards, state).map(m => [cards[m.id].k, solver.value(runPlay(cards, state, m))]);
  assert.deepEqual(outcomes, [["num", -1], ["stop", 1]]);
});
