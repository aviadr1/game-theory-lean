// Every challenge's `play` link must open a game that exists.
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { standardBoards, gridGames } from "../site/board-games.mjs";
import { pileGames } from "../site/pile-games.mjs";
import { classicBoards } from "../site/classic-boards.mjs";
import { handGames, poker } from "../site/hand-games.mjs";
import { roomGroups } from "../site/rooms/index.mjs";

const read = (path) => readFileSync(new URL("../" + path, import.meta.url), "utf8");

test("every playable challenge links to an existing game", () => {
  const ids = new Set(
    [...standardBoards, ...gridGames, ...pileGames, ...classicBoards, ...handGames, poker,
      ...roomGroups.flatMap(([, list]) => list)].map((g) => g.id),
  );
  // Games defined inside the room itself, e.g. { id: "gobblers", name: "Gobblet Gobblers" }.
  for (const [, id] of read("site/game-room.mjs").matchAll(/\{ id: "([a-z0-9-]+)", name: "/g)) ids.add(id);
  const { problems } = JSON.parse(read("site/catalog.json"));
  const setups = JSON.parse(read("site/challenge-setups.json"));
  for (const [id, setup] of Object.entries(setups))
    assert.ok(ids.has(setup.game), `challenge-setups.json: ${id} uses unknown game "${setup.game}"`);
  assert.ok(problems.length > 0);
  for (const p of problems) {
    if (p.math_only) {
      assert.equal(p.play, null);
      assert.ok(p.math.trim());
      assert.ok(!setups[p.id]);
      continue;
    }
    assert.ok(p.play, `${p.id} has no play link`);
    // games.html?game=<id>, or games.html?game=<id>&challenge=<this challenge> when the room
    // opens the challenge's own starting position: [setup] in its catalog entry, built into site/challenge-setups.json.
    const game = /^games\.html\?game=([a-z0-9-]+)(?:&challenge=([\w/]+))?$/.exec(p.play);
    if (game) {
      assert.ok(ids.has(game[1]), `${p.id} links to unknown game "${game[1]}"`);
      if (game[2]) {
        assert.equal(game[2], p.id, `${p.id} opens another challenge's position`);
        assert.equal(setups[p.id]?.game, game[1], `${p.id}: no [setup] in catalog/${p.id}.toml for this game`);
      }
    }
    else {
      const anchor = /^index\.html#([\w-]+)$/.exec(p.play);
      assert.ok(anchor, `${p.id}: unexpected play link ${p.play}`);
      assert.match(read("site/index.html"), new RegExp(`id="${anchor[1]}"`), `${p.id}: no #${anchor[1]} on the homepage`);
    }
  }
});
