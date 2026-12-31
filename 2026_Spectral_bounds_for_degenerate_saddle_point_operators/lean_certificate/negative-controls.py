"""Exercise the certificate verifier in miniature, isolated projects.

Usage: python negative-controls.py /path/to/pinned/bin /path/to/original/verify.py
All files and the synthetic test axiom live in a fresh temporary directory.
"""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

def main(binary, verifier):
    tests = [
        ("proved", "True.intro", "", True, "PASS 1 named declarations"),
        ("placeholder", "by sorry", "", False, "Forbidden proof shortcut"),
        ("type_error", "(0 : Nat)", "", False, "type mismatch"),
        ("extra_axiom", "Tripwire.trigger", "import Tripwire\n", False, "Tripwire.trigger"),
    ]
    with tempfile.TemporaryDirectory() as scratch:
        top = Path(scratch)
        deps = top / "deps"
        deps.mkdir()
        env = dict(os.environ, PATH=str(binary) + os.pathsep + os.environ["PATH"],
                   LEAN_PATH=str(deps), PYTHONDONTWRITEBYTECODE="1")
        (deps/"Tripwire.lean").write_text("namespace Tripwire\naxiom trigger : True\nend Tripwire\n")
        subprocess.run(["lean", "-o", "Tripwire.olean", "Tripwire.lean"], cwd=deps, env=env, check=True)
        for name, proof, extra, success, marker in tests:
            directory = top / name
            (directory/"Saddle").mkdir(parents=True)
            shutil.copyfile(verifier, directory/"verify.py")
            shutil.copyfile(verifier.with_name("AuditAll.lean"), directory/"AuditAll.lean")
            (directory/"Saddle.lean").write_text("import Saddle.Control\n")
            # The positive control also checks nested comments and Unicode names.
            comment = "/- See the /- example -/ below.\ninstance has a descriptive name. -/\n" if success else ""
            declaration = "δ" if success else "control"
            (directory/"Saddle/Control.lean").write_text(extra + "namespace Saddle\n" + comment
                + "theorem " + declaration + " : True := " + proof + "\nend Saddle\n")
            result = subprocess.run([sys.executable, "verify.py", "--kernel", "--report-dir", "result"],
                cwd=directory, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if ((result.returncode==0) != success) or marker.lower() not in result.stdout.lower():
                raise AssertionError(f"{name}: {result.stdout}")
            print(f"{name}: expected {'accept' if success else 'reject'} observed ({marker})")
if __name__ == "__main__":
    main(*(Path(x).resolve() for x in sys.argv[1:]))
