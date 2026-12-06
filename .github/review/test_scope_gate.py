"""Approval belongs to an authorized human, this commit, and a passing scope check.

A refusal posts a failure status and the job still succeeds, so the red check does not outlive a
later approval comment."""
from contextlib import redirect_stderr
from io import StringIO
import os
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import scope_gate

HEAD = "a" * 40


class StatusTests(unittest.TestCase):
    def run_gate(self, body, role="admin", user_type="User", mixed=False):
        states = []

        def github(endpoint, *args):
            if "/statuses/" in endpoint:
                states.extend(x for x in args if x.startswith("state="))
                return {}
            if "/comments?" in endpoint:
                return [{"user": {"login": "owner", "type": user_type}, "body": body}]
            if endpoint.endswith("/permission"):
                return {"permission": role, "role_name": role}
            return {"state": "open", "base": {"ref": "main", "sha": "base"},
                    "head": {"sha": HEAD}, "title": "[tooling] one change"}

        env = {"PR_NUMBER": "7", "GITHUB_REPOSITORY": "example/game", "GITHUB_RUN_ID": "1"}
        with patch.dict(os.environ, env), patch.object(scope_gate, "api", github), \
                patch.object(scope_gate.subprocess, "run"), \
                patch.object(scope_gate, "check", return_value="tooling", side_effect=ValueError("mixed") if mixed else None), \
                redirect_stderr(StringIO()):
            scope_gate.main()  # a refusal is a failure status, never a failed job
        return states

    def test_decisions(self):
        command = "/scope-ok " + HEAD
        for body, role, user_type, mixed, expected in [
            (command, "admin", "User", False, "success"),
            (command, "maintain", "User", False, "success"),
            (command, "admin", "User", True, "failure"),
            (command, "read", "User", False, "failure"),
            (command, "admin", "Bot", False, "failure"),
            ("/scope-ok " + "b" * 40, "admin", "User", False, "failure"),
        ]:
            with self.subTest(role=role, user_type=user_type, mixed=mixed, expected=expected):
                self.assertEqual(self.run_gate(body, role, user_type, mixed), ["state=pending", "state=" + expected])
