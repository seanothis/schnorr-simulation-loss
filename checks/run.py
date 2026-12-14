"""Run every exact diagnostic in isolation, stopping at the first failure."""
from pathlib import Path
import subprocess
import sys

CHECKS = (
    "check_table.py",
    "check_examples.py",
    "check_scalars.py",
    "controls.py",
    "independent.py",
    "bellman.py",
    "singleton.py",
    "examples.py",
    "scalars.py",
    "last_lookup.py",
    "plateau.py",
)


def main():
    if len(sys.argv) != 1:
        raise SystemExit("Usage: python3 checks/run.py")
    if not __debug__:
        raise SystemExit("Enable assertions. Remove -O or -OO and unset PYTHONOPTIMIZE.")
    directory = Path(__file__).resolve().parent
    for i, script in enumerate(CHECKS, start=1):
        print(f"[{i}/{len(CHECKS)}] {script}", flush=True)
        cmd = [sys.executable, "-I", "-S", "-B", str(directory / script)]
        result = subprocess.run(cmd, cwd=directory.parent)
        if result.returncode:
            raise SystemExit(f"FAILED {script} (exit status {result.returncode})")
    print(f"PASS. All {len(CHECKS)} finite diagnostics completed.")


if __name__ == "__main__":
    main()
