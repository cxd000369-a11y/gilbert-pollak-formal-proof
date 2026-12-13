"""Exercise the input checks on disposable copies. No network or Lean required."""
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]


def verify(work, label, *command, expect=None):
    result = subprocess.run([sys.executable, "-B", *command], text=True, capture_output=True, cwd=work)
    if expect is None:
        if result.returncode != 0:
            raise SystemExit(result.stderr)
        print("Accepted", label)
    elif result.returncode == 0 or expect not in result.stderr:
        raise SystemExit("Unexpected response for " + label + "\n" + result.stderr)
    else:
        print("Rejected", label, "as expected")


def main():
    with TemporaryDirectory() as name:
        work = Path(name)
        for path in ("GP", "GP135", "audit", "frozen"):
            shutil.copytree(ROOT / path, work / path)
        for path in ("GP.lean", "GP135.lean", "lean-toolchain", "lakefile.toml",
                     "lake-manifest.json", "replay.sh"):
            shutil.copyfile(ROOT / path, work / path)
        inspect = ("audit/check_lock.py", "--inputs")
        verify(work, "original public inputs", *inspect)
        for path, marker in [
            ("GP.lean", "input GP.lean"),
            ("GP/Problem.lean", "input GP/Problem.lean"),
            ("GP135/Tree.lean", "input GP135/Tree.lean"),
            ("audit/Replay.lean", "input audit/Replay.lean"),
            ("lake-manifest.json", "input lake-manifest.json"),
            ("frozen/135-ordinary.md", "input frozen/135-ordinary.md"),
            ("frozen/source-pins.md", "public pin file"),
        ]:
            file = work / path
            original = file.read_bytes()
            file.write_bytes(original + b" ")
            verify(work, "one added byte in " + path, *inspect, expect=marker)
            file.write_bytes(original)
        (work / "GP/Problem.lean").rename(work / "backup")
        verify(work, "missing specification", *inspect, expect="FileNotFoundError")
        (work / "backup").rename(work / "GP/Problem.lean")
        extra = work / "GP/AdditionalModule.lean"
        extra.write_bytes(b"import GP.Problem\n")
        verify(work, "extra module", *inspect, expect="exact module list")
        extra.unlink()
        verify(work, "restored inputs", *inspect)
        fake = work / "GP-Ordinary-Lean-20261213.zip"
        fake.write_bytes(b"\0" * 4559568)
        verify(work, "wrong bytes with recorded ZIP name and size",
               str(ROOT / "tools/verify_origins.py"), str(fake), expect="unknown or duplicate input")
    print("All input controls passed.")


if __name__ == "__main__":
    main()
