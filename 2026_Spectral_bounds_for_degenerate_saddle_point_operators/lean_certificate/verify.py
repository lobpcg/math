"""Clean Lean build, transitive axiom audit, and optional independent kernel replay.

Use 'lake env python3 verify.py --kernel --report-dir /path/to/new-directory'.
Dependency directories in LEAN_PATH are reused. Project .olean files are never reused.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
import hashlib
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
DECL = re.compile(r"^(?P<private>private\s+)?(?:noncomputable\s+)?(?P<kind>def|theorem|lemma|abbrev|structure|instance)\s+(?P<name>[^\W\d][\w']*)")
FORBIDDEN = re.compile(r"\b(?:axiom|sorry|admit|native_decide|unsafe)\b")
STANDARD = {"propext", "Quot.sound", "Classical.choice"}


def source_code(text):
    """Blank comments and strings while preserving positions and line numbers."""
    result = list(text)
    depth = 0
    string = False
    i = 0
    while i < len(text):
        pair = text[i:i + 2]
        if not string and pair == "/-":
            depth += 1
            result[i:i + 2] = "  "
            i += 2
        elif depth and pair == "-/":
            depth -= 1
            result[i:i + 2] = "  "
            i += 2
        elif not depth and not string and pair == "--":
            end = text.find("\n", i)
            end = len(text) if end < 0 else end
            result[i:end] = " " * (end - i)
            i = end
        elif not depth and string and text[i] == chr(92) and i + 1 < len(text):
            result[i:i + 2] = [" ", "\n" if text[i + 1] == "\n" else " "]
            i += 2
        else:
            if not depth and text[i] == '"':
                string = not string
                result[i] = " "
            elif (depth or string) and text[i] != "\n":
                result[i] = " "
            i += 1
    return "".join(result)


def order_modules(modules):
    waiting = {p: {m.replace(".", "/") + ".lean" for m in re.findall(
        r"^import (Saddle(?:\.[A-Za-z0-9_]+)*)$", text, re.M)}
        for p, text in modules.items()}
    built = []
    while waiting:
        ready = sorted(p for p, deps in waiting.items() if deps <= set(built))
        if not ready:
            raise ValueError(f"Missing or cyclic local dependencies: {waiting}")
        for p in ready:
            built.append(p)
            del waiting[p]
    return built


def run(command, cwd, env):
    result = subprocess.run(command, cwd=cwd, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(f"{command}\n{result.stdout}")
    return result.stdout


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--kernel", action="store_true")
    parser.add_argument("--jobs", type=int, default=2, choices=range(1,5), help="parallel compiler/checker processes")
    parser.add_argument("--report-dir", type=Path, required=True)
    args = parser.parse_args()
    report = args.report_dir.resolve()
    report.mkdir(exist_ok=False, parents=True)
    modules = {p.relative_to(ROOT).as_posix(): p.read_text(encoding="utf-8") for p in
               sorted((ROOT/"Saddle").glob("*.lean"), key=lambda p: p.as_posix()) + [ROOT/"Saddle.lean"]}
    names = {}
    for file, text in modules.items():
        stripped = source_code(text)
        if FORBIDDEN.search(stripped):
            raise ValueError(f"Forbidden proof shortcut in {file}")
        scope = []
        for line, source_line in enumerate(stripped.splitlines(),1):
            source_line=source_line.rstrip()
            group = re.match(r"^(namespace|section) (\S+)$",source_line)
            if group:
                scope.append(group.groups())
            elif source_line.startswith("end "):
                if not scope or scope.pop()[1] != source_line[4:].strip():
                    raise ValueError(f"Unbalanced namespace in {file}:{line}")
            match = DECL.match(source_line)
            if not match:
                continue
            name = ".".join([v for k,v in scope if k == "namespace"]+[match["name"]])
            if name in names:
                raise ValueError(f"Repeated name: {name}")
            names[name] = (file, line, match["kind"], bool(match["private"]))
    order = order_modules(modules)
    if not set(modules) == set(order):
        raise ValueError("Module inventory mismatch")
    paths = [str(Path(v).resolve()) for v in os.environ.get("LEAN_PATH", "").split(os.pathsep) if v]
    paths = [v for v in paths if not (Path(v)/"Saddle.olean").exists() and not (Path(v)/"Saddle").is_dir()]
    with tempfile.TemporaryDirectory(prefix="saddle-clean-") as working:
        tmp = Path(working)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([working]+paths), LEAN_NUM_THREADS="1")
        build_log = [run(["lean", "--version"],tmp,env).strip()]
        if "version 4.36.0" not in build_log[0]:
            raise ValueError("Expected Lean 4.36.0")
        def compile_one(file):
            p = tmp/file
            p.parent.mkdir(exist_ok=True,parents=True)
            p.write_bytes(modules[file].encode("utf-8"))
            out = run(["lean", "-DwarningAsError=true","-o", str(p.with_suffix(".olean").relative_to(tmp)),file],tmp,env)
            print("BUILD",file,flush=True)
            return f"{file}  PASS  {hashlib.sha256(p.read_bytes()).hexdigest()}\n{out}".rstrip()
        # A module only starts once all its local imports have compiled.
        deps={f:{m.replace(".","/")+".lean" for m in re.findall(
            r"^import (Saddle(?:\.[A-Za-z0-9_]+)*)$",modules[f],re.M)} for f in order}
        finished=set()
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while len(finished)<len(order):
                ready=[f for f in order if f not in finished and deps[f]<=finished]
                if not ready:
                    raise ValueError("Missing or cyclic local import")
                build_log.extend(pool.map(compile_one,ready))
                finished.update(ready)
        (report/"build.log").write_text("\n".join(build_log)+"\n")
        shutil.copyfile(ROOT/"AuditAll.lean",tmp/"AuditAll.lean")
        raw=run(["lean","-DwarningAsError=true","AuditAll.lean"],tmp,env)
        full=[]
        indexed={}
        for line in raw.splitlines():
            pieces=line.split("\t")
            if len(pieces)!=5 or pieces[0]!="AUDIT":
                raise ValueError(f"Unrecognized environment output: {line}")
            _,mod,internal,user,deps=pieces
            extra=set(filter(None,deps.split(",")))-STANDARD
            if extra:
                raise ValueError(f"{internal}: {extra}")
            full.append((mod,internal,user,deps))
            indexed[(mod,user)]=deps
        with (report/"all-environment-axioms.csv").open("w",newline="") as f:
            writer=csv.writer(f)
            writer.writerow(["module","internal_name","user_name","transitive_axioms"])
            writer.writerows(sorted(full))
        public=[n for n,data in names.items() if not data[3]]
        (tmp/"Audit.lean").write_text("import Saddle\n"+"\n".join("#print axioms "+n for n in public)+"\n")
        axout=run(["lean","Audit.lean"],tmp,env)
        (report/"axioms.log").write_text(axout)
        rows=[]
        for name,(file,line,kind,private) in names.items():
            mod=file.removesuffix(".lean").replace("/",".")
            if (mod,name) not in indexed:
                raise ValueError(f"{name} absent from imported environment of {mod}")
            deps=set(filter(None,indexed[(mod,name)].split(",")))
            if not private:
                rx = r"'"+re.escape(name)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
                matches=list(re.finditer(rx,axout))
                if len(matches)!=1:
                    raise ValueError(f"Missing or duplicate audit entry for {name}")
                printed={d.strip() for d in (matches[0][1] or "").split(",") if d.strip()}
                if printed!=deps:
                    raise ValueError(f"Axiom inventory mismatch for {name}")
            rows.append([name,kind,file,line,",".join(sorted(deps)),"private" if private else "public"])
        with (report/"declarations.csv").open("w",newline="") as f:
            writer=csv.writer(f)
            writer.writerow(["name","kind","file","line","transitive_axioms","visibility"])
            writer.writerows(rows)
        (tmp/"Statements.lean").write_text("import Saddle\n"+"\n".join("#check "+n for n in public)+"\n")
        (report/"statements.txt").write_text(run(["lean","Statements.lean"],tmp,env))
        if args.kernel:
            # One checker per module keeps memory bounded and replays each project's
            # new declarations against its previously compiled dependency environment.
            def replay(file):
                module=file.removesuffix(".lean").replace("/",".")
                msg=run(["leanchecker","--verbose",module],tmp,env)
                if f"replaying {module}" not in msg:
                    raise ValueError(f"Replay target not observed for {module}")
                print("KERNEL",module,flush=True)
                return msg.strip()
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                klog=list(pool.map(replay,(f for f in order if f!="Saddle.lean")))
            (report/"kernel-replay.log").write_text("\n".join(klog)+"\n")
    print(f"PASS {len(names)} named declarations, {sum(t[2] in {'theorem','lemma'} for t in names.values())} theorems.")


if __name__=="__main__":
    main()
