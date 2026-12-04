// The bot owns the review labels below. Approval and review state belong to GitHub reviewers.
const guidance = {
  'review: video': 'Watch the film signed out. Try its linked position, compare the central claim with the checked proof or open statement, and confirm the creator credits.',
  'review: game': 'Check the rules variant, legal moves, and terminal positions against a playable example.',
  'review: problem': 'Read the question in game terms and compare it with the formal proposition or catalog entry.',
  'review: solution': 'Match the strategy or refutation to its named problem and inspect the proof check.',
  'review: solution revision': 'Compare the old and new argument, including helpers and certificates. Which cases disappear or become easier to follow?',
  'review: foundation': 'Check the assumptions of the shared definitions and lemmas used by other games.',
  'review: tooling': 'Inspect changes to verification, dependencies, and workflow permissions before relying on the checks.',
};

function scope(path, status) {
  if (path.startsWith('catalog/') && path.endsWith('.toml')) return 'review: problem';
  if (/^(Games\/.*|Games)\.lean$/.test(path)) return 'review: game';
  if (/^Problems\/.*\.lean$/.test(path)) return 'review: problem';
  if (/^Solutions\/.*\.lean$/.test(path)) return status === 'added' ? 'review: solution' : 'review: solution revision';
  if (/^(GameTheory\/.*|GameTheory)\.lean$/.test(path)) return 'review: foundation';
  if (/^(\.github\/|scripts\/|Verify\.lean$|lean-toolchain$|lakefile\.(lean|toml)$|lake-manifest\.json$)/.test(path)) return 'review: tooling';
}

const marker = '<!-- game-theory-lean:review-brief -->';

function brief(pr, files) {
  // GitHub caps the files endpoint at 3,000. Never publish a partial classification.
  if (files.length !== pr.changed_files) throw new Error('Incomplete file list. Inspect the full PR diff.');
  const labels = new Set();
  // The title routes the review. The separate scope check enforces the TOML field-level diff.
  const film = /^\[video\] ([A-Za-z0-9]+\/[A-Za-z0-9]+)(?:\s|$)/.exec(pr.title || "");
  const filmCatalog = film && `catalog/${film[1]}.toml`;
  let added = 0, removed = 0;
  let existingStatement = false;
  for (const file of files) {
    const paths = [file.filename];
    if (file.previous_filename) paths.push(file.previous_filename);
    for (const path of paths) {
      let status = file.status;
      if (file.previous_filename && file.filename.split('/')[0] !== file.previous_filename.split('/')[0]) {
        status = path === file.filename ? 'added' : 'removed';
      }
      const label = path === filmCatalog && status === "modified" ? "review: video" : scope(path, status);
      if (label) labels.add(label);
      if (path.startsWith('Problems/') && path.endsWith('.lean') && status !== 'added') existingStatement = true;
    }
    if (paths.some(path => path.startsWith('Solutions/') && path.endsWith('.lean'))) {
      added += file.additions;
      removed += file.deletions;
    }
  }

  const lines = [marker, '### Review brief', '', ...[...labels].sort().map(label => '- ' + guidance[label])];
  if (!labels.size) lines.push('No game, problem, solution, foundation, or verification files changed.');
  if (labels.has('review: solution') || labels.has('review: solution revision')) {
    lines.push('', `GitHub diff for solution files: **+${added} / −${removed} lines**. Helpers elsewhere and certificate node counts need separate comparison.`);
  }
  if (existingStatement) lines.push('', '**An existing problem statement changed.** Inspect the old claim alongside the new one. The statement-freeze check records the maintainer exception.');
  lines.push('', `[Changed files](${pr.html_url}/files) · [Proof and CI results](${pr.html_url}/checks)`);
  return { labels: [...labels].sort(), body: lines.join('\n') };
}

async function triage(github, context, core, publish) {
  const { pulls, issues } = github.rest;
  const pull = { ...context.repo, pull_number: context.issue.number };
  const issue = { ...context.repo, issue_number: context.issue.number };
  const { data: before } = await pulls.get(pull);
  const files = await github.paginate(pulls.listFiles, { ...pull, per_page: 100 });
  const { data: pr } = await pulls.get(pull);
  if (pr.state !== 'open' || pr.base.ref !== 'main' || pr.head.sha !== before.head.sha || pr.base.sha !== before.base.sha || pr.title !== before.title) {
    core.info('PR closed or changed during review. Skipping this snapshot.');
    return;
  }
  const { labels, body } = brief(pr, files);
  await core.summary.addRaw(body).write();
  if (!publish) return;

  const current = pr.labels.map(label => label.name);
  const missing = labels.filter(label => !current.includes(label));
  if (missing.length) await issues.addLabels({ ...issue, labels: missing });
  for (const name of current.filter(name => Object.hasOwn(guidance, name) && !labels.includes(name))) {
    await issues.removeLabel({ ...issue, name });
  }
  const comments = await github.paginate(issues.listComments, { ...issue, per_page: 100 });
  const previous = comments.find(c => c.user?.login === 'github-actions[bot]' && c.body?.startsWith(marker));
  if (previous && previous.body !== body) {
    await issues.updateComment({ ...context.repo, comment_id: previous.id, body });
  } else if (!previous && labels.length) {
    await issues.createComment({ ...issue, body });
  }
}

module.exports = { brief, triage, guidance };
