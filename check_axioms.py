"""Reproduce the Lean axiom report and compare it with the recorded baseline."""

import difflib
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REPORT_LINE = re.compile(r"^'(.+)' (does not depend on any axioms|depends on axioms: \[(.+)\])$")
EXPECTED_DECLARATIONS = 154


def check_report(report, expected_names):
    names = []
    for line in report:
        match = REPORT_LINE.fullmatch(line)
        if match is None:
            raise SystemExit(f"Unexpected line in Lean axiom report: {line}")
        name, _, raw_axioms = match.groups()
        if raw_axioms is not None:
            unexpected = set(raw_axioms.split(", ")) - ALLOWED_AXIOMS
            if unexpected:
                raise SystemExit(f"{name} uses unexpected axioms: {', '.join(sorted(unexpected))}")
        names.append(name)

    if names != expected_names:
        raise SystemExit("Lean's report does not cover the expected declarations in audit order.")


def main():
    audit_file = ROOT / "AllAxioms.lean"
    commands = audit_file.read_text(encoding="utf-8").splitlines()
    expected_names = [
        line.removeprefix("#print axioms ")
        for line in commands if line.startswith("#print axioms ")
    ]
    if len(expected_names) != EXPECTED_DECLARATIONS or len(set(expected_names)) != EXPECTED_DECLARATIONS:
        raise SystemExit(f"Expected {EXPECTED_DECLARATIONS} distinct declarations in {audit_file.name}.")

    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", audit_file.name],
        cwd=ROOT,
        stdout=subprocess.PIPE,
        encoding="utf-8",
        check=False,
    )
    if result.returncode != 0:
        sys.stderr.write(result.stdout)
        return result.returncode

    baseline = ROOT / "AllAxioms_output.txt"
    expected = baseline.read_text(encoding="utf-8").splitlines()
    observed = result.stdout.splitlines()
    check_report(observed, expected_names)
    if observed != expected:
        for line in difflib.unified_diff(expected, observed, fromfile=baseline.name, tofile="Lean report", lineterm=""):
            print(line, file=sys.stderr)
        return 1
    print(f"Verified the recorded axiom reports for all {len(expected_names)} audited Lean declarations.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
