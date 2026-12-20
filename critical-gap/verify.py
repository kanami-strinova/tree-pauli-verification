"""Rebuild the local Lean modules in an empty temporary directory and replay them.
Usage: after fetching mathlib, run 'lake env python verify.py'. Python 3.9+.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
LEAN = os.getenv("LEAN_EXE", "lean")
FILES = sorted(ROOT.glob("*.lean"))
JOBS = int(os.getenv("PROOF_JOBS", "3"))


def run(cwd, args, env):
    result = subprocess.run([LEAN, *args], cwd=cwd, env=env, encoding="utf-8",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        print(result.stdout, flush=True)
        raise SystemExit(f"Lean failed on {args}")
    return result.stdout.strip()


def check():
    paths = [Path(d).resolve() for d in os.getenv("LEAN_PATH", "").split(os.pathsep) if d]
    if "MATHLIB4" in os.environ:
        m = Path(os.environ["MATHLIB4"]).resolve()
        paths += [m / ".lake/build/lib/lean", *sorted((m / ".lake/packages").glob("*/.lake/build/lib/lean"))]
    local = {ROOT, (ROOT / ".lake/build/lib/lean").resolve()}
    paths = [d for d in paths if d.is_dir() and d not in local]
    if not any((p / "Mathlib").is_dir() for p in paths):
        raise SystemExit("Use lake env python verify.py with the matching Mathlib cache.")
    with tempfile.TemporaryDirectory(prefix="lean-replay-") as temp:
        work = Path(temp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [work, *paths])))
        version = run(work, ["--version"], env)
        print(version, flush=True)
        if "version 4.19.0," not in version:
            raise SystemExit("Expected Lean 4.19.0")
        modules = {p.stem for p in FILES}
        deps = {}
        for path in FILES:
            code = path.read_text(encoding="utf-8")
            if re.search(r"\b(sorry|admit|sorryAx|native_decide|unsafe|axiom|axioms)\b",
                         re.sub(r"#print axioms .+", "", code)) and path.stem != "Audit":
                raise SystemExit(f"Review disallowed source term in {path.name}")
            imports = set(re.findall(r"(?m)^import\s+([A-Za-z0-9_.]+)", code))
            deps[path.stem] = imports.intersection(modules)
            shutil.copyfile(path, work / path.name)
            print(hashlib.sha256(path.read_bytes()).hexdigest(), path.name)
        if not {'Audit', 'Direct', 'CritThreshold', 'CritKLMoments'} <= modules:
            raise SystemExit("Missing proof sources")
        if set(re.findall(r"\x60(\w+)", (work / "Audit.lean").read_text(
                encoding="utf-8").split("let env")[0])) != modules - {"Audit"}:
            raise SystemExit("Audit module list differs from the source set")
        def compile_module(m):
            return run(work, ["-j2", "-DwarningAsError=true", m + ".lean",
                              "-o", m + ".olean"], env)
        done = set()
        with ThreadPoolExecutor(max_workers=JOBS) as pool:
            running = {}
            while len(done) != len(modules):
                for m in sorted(modules - done - set(running.values())):
                    if deps[m] <= done:
                        running[pool.submit(compile_module, m)] = m
                if not running:
                    raise SystemExit("Cyclic imports")
                result = next(as_completed(running))
                m = running.pop(result)
                print(f"PASS {m}.lean", result.result(), sep="\n", flush=True)
                done.add(m)
    print("PASS clean build and audit", flush=True)


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    check()
