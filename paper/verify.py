"""Recompile both papers and check the examples without modifying the supplied files."""
from hashlib import sha256
from pathlib import Path
import os
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
ORIGINAL = ROOT / "history"


def check_file(file, expected):
    b = file.read_bytes()
    h = sha256(b).hexdigest()
    print(h, file.name, len(b), "bytes", flush=True)
    if h != expected:
        raise SystemExit("Unexpected digest: " + file.name)


def main():
    subprocess.run([sys.executable, "-B", "build.py", "--compare"], cwd=ROOT, check=True)
    print("Checking draft 178", flush=True)
    check_file(ORIGINAL / "GP-178.tex", "7cbebfdc3d45fb1472ab3f6e25e6f3c997f1fee0c024832e0d75b964db9be9cb")
    check_file(ORIGINAL / "GP-178.pdf", "8c8fbd67e307f6f614fdb2cefc1d882bba00882860b89c5d215d226e94cd86ac")
    check_file(ORIGINAL / "check_examples.py", "6801c47debc8811ffb8bd2d4b992dd17997f0126b511341d10d07d632b101ea0")
    check_file(ORIGINAL / "examples.json", "c9557a3562fd2fee790e2d788f93764f425ca09e485f3693ee6dee7a2e72b9ef")
    output = subprocess.check_output([sys.executable, "-I", "-S", "check_examples.py"], cwd=ORIGINAL)
    if output != (ORIGINAL / "examples.json").read_bytes():
        raise SystemExit("Example output differs")
    print("Example output matches the draft record.", flush=True)
    env = dict(os.environ, SOURCE_DATE_EPOCH="1797091200", FORCE_SOURCE_DATE="1", TZ="Asia/Hong_Kong")
    command = ["xelatex", "-no-shell-escape", "-halt-on-error", "-file-line-error",
               "-interaction=nonstopmode", "GP-178.tex"]
    with TemporaryDirectory() as work:
        temp = Path(work)
        shutil.copyfile(ORIGINAL / "GP-178.tex", temp / "GP-178.tex")
        for _ in range(2):
            result = subprocess.run(command, cwd=temp, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
            if result.returncode:
                raise SystemExit(result.stdout.decode(errors="replace"))
        if (temp / "GP-178.pdf").read_bytes() != (ORIGINAL / "GP-178.pdf").read_bytes():
            raise SystemExit("Rebuilt 178 PDF differs. Check XeTeX and CJK fonts in history/BUILD.md.")
    print("Both supplied PDFs match fresh XeLaTeX builds.")


if __name__ == "__main__":
    main()
