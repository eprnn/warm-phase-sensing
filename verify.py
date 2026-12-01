"""Replay all three numerical checks with the current Python interpreter."""
from pathlib import Path
import subprocess
import sys

checks = Path(__file__).resolve().parent / "checks"
for script, reference in [
    ("verify.py", "EXPECTED-MEMORY.txt"),
    ("verify_bounds.py", "EXPECTED-BOUNDS.txt"),
    ("verify_pairs.py", "EXPECTED-PAIRS.txt"),
]:
    actual = subprocess.check_output([sys.executable, "-I", "-B", str(checks / script)])
    if actual != (checks / reference).read_bytes():
        raise SystemExit(f"Reference output differs for {script}")
    print(f"Passed {script}")
