const test = require('node:test');
const assert = require('node:assert/strict');
const { brief, triage } = require('./triage.cjs');

const pr = { html_url: 'https://github.com/example/games/pull/42' };
const file = (filename, status = 'modified') => ({ filename, status, additions: 2, deletions: 7 });

test('mixed contributions keep every relevant review and count only solution lines', () => {
  const files = [file('Solutions/Nim/Win.lean'), file('Solutions/Nim/Lose.lean', 'added'),
    file('Games/Nim/Rules.lean'), file('Problems/Nim/Win.lean'), file('catalog/Nim/Win.toml'),
    file('GameTheory/Forcing.lean'), file('scripts/verify-proofs.py')];
  const result = brief({ ...pr, changed_files: files.length }, files);
  assert.deepEqual(result.labels, ['review: foundation', 'review: game', 'review: problem',
    'review: solution', 'review: solution revision', 'review: tooling']);
  assert.match(result.body, /\+4 \/ −14 lines/);
  assert.match(result.body, /existing problem statement changed/);
});

test('moving an accepted problem into Solutions preserves the old path in review', () => {
  const moved = { ...file('Solutions/Nim/X.lean', 'renamed'), previous_filename: 'Problems/Nim/X.lean' };
  const result = brief({ ...pr, changed_files: 1 }, [moved]);
  assert.deepEqual(result.labels, ['review: problem', 'review: solution']);
  assert.match(result.body, /existing problem statement changed/);
});

test('an incomplete list cannot drop review labels', () => {
  assert.throws(() => brief({ ...pr, changed_files: 3001 }, []), /Incomplete file list/);
});

test('repeat pushes update a single bot note and preserve maintainer labels and comments', async () => {
  let files = [file('Solutions/Nim/X.lean', 'added')];
  let labels = ['statement-change'];
  const human = { id: 1, user: { login: 'contributor' }, body: '<!-- game-theory-lean:review-brief -->' };
  const comments = [human];
  const issues = {
    addLabels: async args => labels.push(...args.labels),
    removeLabel: async args => { labels = labels.filter(name => name !== args.name); },
    listComments: async () => comments,
    createComment: async ({ body }) => comments.push({ id: 2, user: { login: 'github-actions[bot]' }, body }),
    updateComment: async ({ comment_id, body }) => { comments.find(c => c.id === comment_id).body = body; },
  };
  const pulls = {
    get: async () => ({ data: { ...pr, changed_files: files.length, labels: labels.map(name => ({ name })),
      state: 'open', head: { sha: '123' }, base: { ref: 'main', sha: '456' } } }),
    listFiles: async () => files,
  };
  const github = { rest: { pulls, issues }, paginate: (fn, args) => fn(args) };
  const context = { repo: { owner: 'example', repo: 'games' }, issue: { number: 42 } };
  const core = { summary: { addRaw: () => ({ write: async () => {} }) } };
  const run = publish => triage(github, context, core, publish);

  await run(false);
  assert.deepEqual(labels, ['statement-change']);
  assert.equal(comments.length, 1);
  await run(true);
  await run(true);
  assert.equal(comments.length, 2);
  assert.deepEqual(labels, ['statement-change', 'review: solution']);
  files = [file('README.md')];
  await run(true);
  assert.deepEqual(labels, ['statement-change']);
  assert.equal(human.body, '<!-- game-theory-lean:review-brief -->');
  assert.match(comments[1].body, /No game, problem/);
});

test('a film gets a watch review and any other changed problem still gets a problem review', () => {
  const film = { ...pr, title: '[video] Nim/Win how to mirror a move' };
  const files = [file('catalog/Nim/Win.toml'), file('site/catalog.json'), file('PROBLEMS.md')];
  const result = brief({ ...film, changed_files: files.length }, files);
  assert.deepEqual(result.labels, ['review: video']);
  assert.match(result.body, /Watch the film signed out/);
  files.push(file('Problems/Nim/Win.lean'));
  assert.deepEqual(brief({ ...film, changed_files: files.length }, files).labels, ['review: problem', 'review: video']);
});
