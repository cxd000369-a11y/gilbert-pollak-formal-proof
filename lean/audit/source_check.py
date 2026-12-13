"""Run after lake build, under lake env. Every file is elaborated again."""
from concurrent.futures import ThreadPoolExecutor
from check_lock import sources
from make_checks import inventory, probes
from datetime import datetime, timezone
from pathlib import Path
import os, shlex, subprocess, sys


def now():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def run_one(task):
    path, names = task
    cmd = ["lean", "-j1", "--trust=0", "-DwarningAsError=true"]
    # Probe private theorems inside the defining file. Use a second
    # in-memory elaboration only, never editing the archived source.
    data = None
    if names:
        data = path.read_text()+"\n"+probes(names)
        cmd.append("--stdin")
    else:
        cmd.append(str(path))
    ts = now()
    r = subprocess.run(cmd, input=data, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    desc = shlex.join(cmd)
    if names:
        desc += f"  # stdin = {path} plus {len(names)} private checks"
    return ts, now(), desc, r.returncode, r.stdout


print("cwd:", Path.cwd())
print("LEAN_PATH:", os.environ["LEAN_PATH"])
files = sources()
private = {}
for source, _, priv, name in inventory():
    if priv:
        private.setdefault(source, []).append(name)
tasks = [(f,[]) for f in files] + list(private.items())
jobs = int(os.environ.get("GP_CHECK_JOBS","3"))
print("workers:", jobs, "files:", len(files), flush=True)
errors = 0
with ThreadPoolExecutor(max_workers=jobs) as pool:
    for start, finish, cmd, code, data in pool.map(run_one, tasks):
        print(f"{start}\n$ {cmd}\n{data}{finish} exit_code={code}",flush=True)
        errors += int(code != 0)
print(f"checked={len(files)} private batches={len(private)} failures={errors}")
sys.exit(1 if errors else 0)
