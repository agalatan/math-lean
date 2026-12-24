"""Refuse /land when GitHub has no successful PR gate on the requested head."""
import json
import subprocess
import sys


def latest_run(runs, number, sha):
    """Only the current PR's Check workflow can supply the required gate."""
    matches = [r for r in runs if r["event"] == "pull_request" and r["head_sha"] == sha
               and any(p["number"] == number for p in r["pull_requests"])]
    if not matches:
        raise ValueError("no Check run for this PR and commit")
    return max(matches, key=lambda r: r["id"])


def require_green(pr, sha, run):
    if pr["headRefOid"] != sha:
        raise ValueError("the head changed")
    if run["status"] != "completed" or run["conclusion"] != "success":
        raise ValueError("the latest PR run has not passed")
    found = False
    for check in pr["statusCheckRollup"]:
        if check["__typename"] == "CheckRun":
            name = check["name"]
            # The rollup may include a cancelled push or jobs from another
            # run. The required result belongs to this PR run alone.
            if check["workflowName"] == "Check" and f"/actions/runs/{run['id']}/job/" not in check["detailsUrl"]:
                continue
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
            endpoint = ("repos/{owner}/{repo}/actions/workflows/check.yml/runs"
                        f"?event=pull_request&head_sha={requested}&per_page=100")
            runs = json.loads(subprocess.check_output(["gh", "api", endpoint]))["workflow_runs"]
            run = latest_run(runs, int(number), requested)
            data = subprocess.check_output(["gh", "pr", "view", number, "--json", "headRefOid,statusCheckRollup"])
            require_green(json.loads(data), requested, run)
    except ValueError as exc:
        sys.exit(f"Cannot land. {exc}")
