"""Check the aggregate, its axiom dependencies and deliberate type mismatches.

Run lake env python3 -B check_t3.py after building the package.
"""
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
NAME = "CyclotomicCascade.PeelingCerts.all_peeling_and_mixed_verified"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check_report(output):
    line = " ".join(output.split())
    match = re.fullmatch(re.escape(f"'{NAME}' depends on axioms: ") + r"\[([^\]]+)\]", line)
    if match is None:
        raise ValueError("Missing or unexpected dependency report")
    deps = [a.strip() for a in match[1].split(",")]
    if len(set(deps)) != len(deps) or not set(deps) <= ALLOWED:
        raise ValueError(f"Unexpected axiom list {deps}")


def check_lean(source):
    return subprocess.run(
        ["lean", "-j1", "-DwarningAsError=true", "--stdin"], input=source,
        cwd=HERE, encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300,
    )


def main():
    source = (HERE / "T3Audit.lean").read_text(encoding="utf-8")
    good = check_lean(source)
    print(good.stdout, flush=True)
    good.check_returncode()
    check_report(good.stdout)
    for old, new, projection in (
        ("718", "717", "left"),
        ("verifyMixedP6Family 14", "verifyMixedP6Family 13", "right"),
    ):
        if source.count(old) != 1:
            raise ValueError(f"Expected one occurrence of {old}")
        result = check_lean(source.replace(old, new))
        if (result.returncode != 1 or result.stdout.count("error:") != 1 or
                "error: Type mismatch" not in result.stdout or
                f"all_peeling_and_mixed_verified.{projection}" not in result.stdout):
            raise RuntimeError(f"Wrong response to {new} control\n{result.stdout[:1200]}")
        print(f"Lean rejected {new} at projection {projection}.")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main()
