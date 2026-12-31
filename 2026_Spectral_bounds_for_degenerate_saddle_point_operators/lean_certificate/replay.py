"""Rebuild and audit the proof package and match it to the checked-in paper."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PAPER = ROOT.parent / "saddle_point_spectral_bounds.tex"


def run(*args):
    subprocess.run(args, cwd=ROOT, check=True)


def main():
    os.environ["PYTHONUTF8"] = "1"
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cached", action="store_true",
                        help="use the pinned dependency checkout and its existing compiled imports")
    parser.add_argument("--output", type=Path, help="new directory for the replay records")
    args = parser.parse_args()
    if args.output:
        report = args.output.resolve()
    else:
        staging = ROOT / "build"
        staging.mkdir(exist_ok=True)
        report = Path(tempfile.mkdtemp(prefix="run-", dir=staging)) / "replay"
    if report.exists():
        parser.error(f"the output directory already exists: {report}")
    if not args.cached:
        imports = sorted({line.split()[1] for path in (ROOT / "Saddle").glob("*.lean")
                          for line in path.read_text(encoding="utf-8").splitlines()
                          if line.startswith("import Mathlib.")})
        run("lake", "exe", "cache", "get", *imports)
    run("lake", "env", sys.executable, "verify.py", "--kernel", "--report-dir", str(report))
    run(sys.executable, "records/coverage/verify-coverage.py", str(PAPER),
        str(PAPER.with_suffix(".pdf")), str(report / "declarations.csv"))
    prefix = subprocess.check_output(["lake", "env", "lean", "--print-prefix"],
                                     cwd=ROOT, text=True).strip()
    run(sys.executable, "negative-controls.py", str(Path(prefix) / "bin"), str(ROOT / "verify.py"))
    print(f"Verified the proof package. Fresh records: {report}", flush=True)


if __name__ == "__main__":
    main()
