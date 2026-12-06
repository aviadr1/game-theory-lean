"""Publish the trusted main-branch policy decision on the proposed commit."""
from itertools import count
import json
import os
from pathlib import Path
import subprocess
import sys
from urllib.parse import quote

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
from contribution_scope import check


def api(endpoint, *args):
    return json.loads(subprocess.check_output(["gh", "api", endpoint, *args]))


def main():
    number = int(os.environ["PR_NUMBER"])
    repo = os.environ["GITHUB_REPOSITORY"]
    run = f"https://github.com/{repo}/actions/runs/{os.environ['GITHUB_RUN_ID']}"
    pull = f"repos/{repo}/pulls/{number}"
    pr = api(pull)
    if pr["state"] != "open" or pr["base"]["ref"] != "main":
        return
    head = pr["head"]["sha"]
    command = "/scope-ok " + head

    def status(state, detail):
        api(f"repos/{repo}/statuses/{head}", "-X", "POST", "-f", "context=one-contribution",
            "-f", "state=" + state, "-f", "description=" + detail[:140], "-f", "target_url=" + run)

    status("pending", "Checking the contribution category, target, and maintainer sign-off.")
    try:
        subprocess.run(["git", "fetch", "--quiet", "--no-tags", "origin", "main",
                        f"refs/pull/{number}/head"], check=True)
        scope = check(pr["title"], pr["base"]["sha"], head)
        approved = False
        for page in count(1):
            comments = api(f"repos/{repo}/issues/{number}/comments?per_page=100&page={page}")
            for comment in comments:
                user = comment["user"]
                if comment["body"].rstrip() == command and user["type"] == "User":
                    permission = api(f"repos/{repo}/collaborators/{quote(user['login'], safe='')}/permission")
                    if permission["permission"] == "admin" or permission.get("role_name") == "maintain":
                        approved = True
                        break
            if approved or len(comments) < 100:
                break
        if not approved:
            raise ValueError(f"{scope}: review for one purpose, then a maintainer comments {command}")
    except (ValueError, subprocess.CalledProcessError) as error:
        # The commit status is the gate. Failing the job as well leaves a red `scope` check that
        # a later /scope-ok comment (a separate run) can never clear, so report and finish.
        status("failure", str(error))
        print(error, file=sys.stderr)
        return
    status("success", f"One contribution confirmed: {scope}")


if __name__ == "__main__":
    main()
