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

test("every challenge links to a playable game", () => {
  const ids = new Set(
    [...standardBoards, ...gridGames, ...pileGames, ...classicBoards, ...handGames, poker,
      ...roomGroups.flatMap(([, list]) => list)].map((g) => g.id),
  );
  const { problems } = JSON.parse(read("site/catalog.json"));
  assert.ok(problems.length > 0);
  for (const p of problems) {
    assert.ok(p.play, `${p.id} has no play link`);
    const game = /^games\.html\?game=([a-z0-9-]+)$/.exec(p.play);
    if (game) assert.ok(ids.has(game[1]), `${p.id} links to unknown game "${game[1]}"`);
    else {
      const anchor = /^index\.html#([\w-]+)$/.exec(p.play);
      assert.ok(anchor, `${p.id}: unexpected play link ${p.play}`);
      assert.match(read("site/index.html"), new RegExp(`id="${anchor[1]}"`), `${p.id}: no #${anchor[1]} on the homepage`);
    }
  }
});
