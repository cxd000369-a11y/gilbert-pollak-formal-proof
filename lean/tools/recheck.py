"""Offline audit of the archived evidence. Does not build Lean or edit the archive."""
from pathlib import Path
from tempfile import TemporaryDirectory
import csv, hashlib, os, shutil, subprocess, sys

root = Path(__file__).resolve().parents[1]
os.chdir(root)
def check(p, label):
    if not p:
        raise RuntimeError(label)

def run(*args, capture=False):
    r = subprocess.run([sys.executable, "-B", *args], check=True, stdout=subprocess.PIPE if capture else None)
    return r.stdout

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def check_files():
    covered = set()
    for row in Path("SHA256SUMS").read_text().splitlines():
        digest, name = row.split("  ",1)
        p = Path(name)
        check(not p.is_absolute() and ".." not in p.parts and p not in covered, name)
        covered.add(p)
        check(sha(p)==digest, name)
    for prefix in ("GP", "GP135", "audit", "frozen", "tools", "evidence", "docs"):
        for p in Path(prefix).rglob("*"):
            if p.is_file() and "__pycache__" not in p.parts:
                check(p in covered,p)
    print("Files verified",len(covered),flush=True)

check_files()
run("audit/check_lock.py","--inputs",capture=True)
src = Path("evidence")
log = src/"logs"
def success(p):
    check(p.read_text().strip()=="0",p)
success(src/"driver.exit")
check((src/"driver.log").read_text().rstrip().endswith("OK all"),"driver")
for k in ("compare", "original", "guide", "foundations"):
    success(src/"crosscheck"/(k+".exit"))
with (log/"status.tsv").open(newline="") as f:
    rows = list(csv.DictReader(f,delimiter="\t",quoting=csv.QUOTE_NONE))
check(len(rows)==20 and len({r["step"] for r in rows})==20 and rows[-1]["step"]=="verify","steps")
for row in rows:
    step = row["step"]
    success(log/(step+".exit"))
    s = (log/(step+".log")).read_text().splitlines()
    check(row["exit"]=="0" and s[1:3]==["start="+row["start_utc"],"$ "+row["command"]] and
          s[-2:]==["end="+row["end_utc"],"exit_code=0"],step)
for line in (log/"clean-compare.log").read_text().splitlines():
    pair=line.split()
    if len(pair)==2 and len(pair[0])==64:
        check(sha(Path(pair[1]))==pair[0],pair)
print("Recorded commands verified",len(rows),"plus cross-checks",flush=True)

with TemporaryDirectory() as temp:
    dest=Path(temp)/"evidence"
    shutil.copytree(src,dest)
    # The driver appends the verify exit record only after that process returns.
    # Check it above and recreate its original input in this temporary copy.
    p=dest/"logs/status.tsv"
    p.write_bytes(b"".join(p.read_bytes().splitlines(keepends=True)[:-1]))
    run("audit/make_checks.py","--index",dest/"index.tsv")
    run("audit/verify.py",dest)
    for p in ("index.tsv","tables/axioms.tsv","tables/routes.tsv"):
        check(sha(dest/p)==sha(src/p),p)
    output = Path(temp)/"Guide.html"
    run("tools/guide.py",dest,output)
    check(sha(output)==sha(Path("Guide.html")),"Guide")
print("Offline audit passed. Use bash replay.sh all for a fresh kernel run.")
