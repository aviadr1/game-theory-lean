"""Publish the trusted main-branch scope check decision on the proposed commit."""
from itertools import count
import json
import os
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
from contribution_scope import check

MARKER = "<!-- game-theory-lean:one-contribution -->"


def api(endpoint, *args):
    return json.loads(subprocess.check_output(["gh", "api", endpoint, *args]))


def sticky_body(repo, head, scope=None, error=None):
    short = head[:7]
    if error is None:
        return "\n".join([
            MARKER,
            "### :+1: One contribution confirmed",
            "",
            f"`{scope}` passes the automated one-contribution scope check for `{short}`.",
        ])
    return "\n".join([
        MARKER,
        "### :x: One contribution check failed",
        "",
        str(error),
        "",
        f"*(Checked `{short}`. See [CONTRIBUTING.md](https://github.com/{repo}/blob/main/CONTRIBUTING.md#one-contribution-per-pull-request).)*",
    ])


def upsert_comment(repo, number, body):
    previous = None
    for page in count(1):
        comments = api(f"repos/{repo}/issues/{number}/comments?per_page=100&page={page}")
        for comment in comments:
            user = comment.get("user") or {}
            if user.get("login") == "github-actions[bot]" and (comment.get("body") or "").startswith(MARKER):
                previous = comment
                break
        if previous is not None or len(comments) < 100:
            break
    if previous is not None:
        if previous.get("body") != body:
            api(f"repos/{repo}/issues/comments/{previous['id']}", "-X", "PATCH", "-f", "body=" + body)
    else:
        api(f"repos/{repo}/issues/{number}/comments", "-X", "POST", "-f", "body=" + body)


def main():
    number = int(os.environ["PR_NUMBER"])
    repo = os.environ["GITHUB_REPOSITORY"]
    run = f"https://github.com/{repo}/actions/runs/{os.environ['GITHUB_RUN_ID']}"
    pull = f"repos/{repo}/pulls/{number}"
    pr = api(pull)
    if pr["state"] != "open" or pr["base"]["ref"] != "main":
        return
    head = pr["head"]["sha"]

    def status(state, detail):
        api(f"repos/{repo}/statuses/{head}", "-X", "POST", "-f", "context=one-contribution",
            "-f", "state=" + state, "-f", "description=" + detail[:140], "-f", "target_url=" + run)

    status("pending", "Checking the contribution category and target.")
    try:
        subprocess.run(["git", "fetch", "--quiet", "--no-tags", "origin", "main",
                        f"refs/pull/{number}/head"], check=True)
        scope = check(pr["title"], pr["base"]["sha"], head)
    except (ValueError, subprocess.CalledProcessError) as error:
        # The commit status is the gate. Failing the job as well leaves a red `scope` check that
        # a later title edit (a separate run) can never clear, so report and finish.
        status("failure", str(error))
        upsert_comment(repo, number, sticky_body(repo, head, error=error))
        print(error, file=sys.stderr)
        return
    status("success", f"One contribution confirmed: {scope}")
    upsert_comment(repo, number, sticky_body(repo, head, scope=scope))


if __name__ == "__main__":
    main()
