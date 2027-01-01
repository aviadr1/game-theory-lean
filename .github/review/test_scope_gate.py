"""Scope gate posts success or failure automatically from the mechanical scope check.

A refusal posts a failure status and the job still succeeds, so a red check does not outlive a
later title edit."""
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
    def run_gate(self, mixed=False, author="stranger", existing_comments=None):
        states = []
        comment_calls = []

        def github(endpoint, *args):
            if "/statuses/" in endpoint:
                states.extend(x for x in args if x.startswith("state="))
                return {}
            if "/comments?" in endpoint:
                return existing_comments if existing_comments is not None else []
            if "/issues/" in endpoint and "/comments" in endpoint:
                method = args[1] if len(args) >= 2 and args[0] == "-X" else "GET"
                body = next((x[5:] for x in args if x.startswith("body=")), "")
                comment_calls.append((method, endpoint, body))
                return {"id": 99}
            return {"state": "open", "base": {"ref": "main", "sha": "base"},
                    "head": {"sha": HEAD}, "title": "[tooling] one change",
                    "user": {"login": author, "type": "User"}}

        env = {"PR_NUMBER": "7", "GITHUB_REPOSITORY": "example/game", "GITHUB_RUN_ID": "1"}
        with patch.dict(os.environ, env), patch.object(scope_gate, "api", github), \
                patch.object(scope_gate.subprocess, "run"), \
                patch.object(scope_gate, "check", return_value="tooling", side_effect=ValueError("mixed") if mixed else None), \
                redirect_stderr(StringIO()):
            scope_gate.main()  # a refusal is a failure status, never a failed job
        return states, comment_calls

    def test_automated_scope_decision_and_sticky_comment(self):
        states, calls = self.run_gate(mixed=False, author="stranger")
        self.assertEqual(states, ["state=pending", "state=success"])
        self.assertEqual(len(calls), 1)
        self.assertEqual(calls[0][0], "POST")
        self.assertIn(scope_gate.MARKER, calls[0][2])
        self.assertIn(":+1:", calls[0][2])
        self.assertIn("`tooling`", calls[0][2])

        states, calls = self.run_gate(mixed=True, author="stranger")
        self.assertEqual(states, ["state=pending", "state=failure"])
        self.assertEqual(len(calls), 1)
        self.assertEqual(calls[0][0], "POST")
        self.assertIn(scope_gate.MARKER, calls[0][2])
        self.assertIn(":x:", calls[0][2])
        self.assertIn("mixed", calls[0][2])

    def test_updates_existing_sticky_comment_in_place(self):
        old_comment = {
            "id": 42,
            "user": {"login": "github-actions[bot]"},
            "body": scope_gate.sticky_body("example/game", HEAD, error="mixed"),
        }
        states, calls = self.run_gate(mixed=False, author="owner", existing_comments=[old_comment])
        self.assertEqual(states, ["state=pending", "state=success"])
        self.assertEqual(len(calls), 1)
        self.assertEqual(calls[0][0], "PATCH")
        self.assertEqual(calls[0][1], "repos/example/game/issues/comments/42")
        self.assertIn(":+1:", calls[0][2])

    def test_skips_comment_update_when_unchanged(self):
        same_comment = {
            "id": 42,
            "user": {"login": "github-actions[bot]"},
            "body": scope_gate.sticky_body("example/game", HEAD, scope="tooling"),
        }
        states, calls = self.run_gate(mixed=False, author="owner", existing_comments=[same_comment])
        self.assertEqual(states, ["state=pending", "state=success"])
        self.assertEqual(calls, [])
