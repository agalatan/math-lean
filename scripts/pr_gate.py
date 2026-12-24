"""Refuse /land when GitHub has no successful PR gate on the requested head."""
import json
import subprocess
import sys


def require_green(pr, sha):
    if pr["headRefOid"] != sha:
        raise ValueError("the head changed")
    found = False
    for check in pr["statusCheckRollup"]:
        if check["__typename"] == "CheckRun":
            name = check["name"]
            if check["status"] != "COMPLETED" or check["conclusion"] not in ("SUCCESS", "SKIPPED", "NEUTRAL"):
                raise ValueError(f"{name} has not passed")
            if name == "PR gate" and check["workflowName"] == "Check":
                if check["conclusion"] != "SUCCESS":
                    raise ValueError("PR gate did not succeed")
                found = True
        elif check["__typename"] != "StatusContext" or check["state"] != "SUCCESS":
            raise ValueError("a commit status is pending or red")
    if not found:
        raise ValueError("no PR gate from Check on this commit")


def require_candidate(base, source, tree):
    """Use only the exact tested tree with its two parents in the checked order."""
    actual = subprocess.check_output(
        ["git", "show", "-s", "--format=%P %T", "refs/heads/merge-candidate"], text=True
    ).split()
    if actual != [base, source, tree]:
        raise ValueError("the candidate differs from the checked merge")


if __name__ == "__main__":
    try:
        if sys.argv[1] == "--candidate":
            require_candidate(*sys.argv[2:])
        else:
            number, requested = sys.argv[1:]
            data = subprocess.check_output(["gh", "pr", "view", number, "--json", "headRefOid,statusCheckRollup"])
            require_green(json.loads(data), requested)
    except ValueError as exc:
        sys.exit(f"Cannot land. {exc}")
