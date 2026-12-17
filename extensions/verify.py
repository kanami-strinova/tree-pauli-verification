"""Check the published extension files and run finite tests."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CHECKS = (
    "cycle12", "check_corridor", "exhaustive_corridor", "random_cycle",
    "check_cut_star", "check_join", "staircase_check", "check_graft",
    "joint_check", "calc",
)


def main():
    entries = (HERE / "SHA256SUMS.txt").read_text(encoding="ascii").splitlines()
    for line in entries:
        expected, name = line.split("  ", 1)
        if sha256((HERE / name).read_bytes()).hexdigest() != expected:
            raise SystemExit(f"Digest mismatch for {name}")
    print(f"Verified {len(entries)} files", flush=True)
    for name in CHECKS:
        print(f"Running {name}.py", flush=True)
        subprocess.run([sys.executable, "-B", f"{name}.py"], cwd=HERE, check=True)
    print(f"PASS {len(CHECKS)} finite checks. The asymptotic proofs need separate review.")


if __name__ == "__main__":
    main()
