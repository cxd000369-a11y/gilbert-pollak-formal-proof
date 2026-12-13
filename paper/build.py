"""Build the manuscript in a clean directory. Requires Python 3.10+ and XeLaTeX."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def main():
    files = [Path("main.tex")]
    for sub in ("figures", "sections"):
        files.extend(sorted(p.relative_to(ROOT) for p in (ROOT / sub).glob("*.tex")))
    digest = sha256()
    for f in files:
        digest.update(f.as_posix().encode() + b"\0" + sha256((ROOT / f).read_bytes()).digest())
    # Stable trailer ID and metadata timestamp in a fixed TeX environment.
    env = dict(os.environ, SOURCE_DATE_EPOCH="1797091200", FORCE_SOURCE_DATE="1",
               TZ="Asia/Hong_Kong")
    tex = r"\def\SourceID{" + digest.hexdigest()[:32] + r"}\input{main.tex}"
    command = ["xelatex", "-interaction=nonstopmode", "-no-shell-escape",
               "-halt-on-error", "-file-line-error", "-jobname=manuscript", tex]
    with TemporaryDirectory() as name:
        work = Path(name)
        for f in files:
            (work / f).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / f, work / f)
        last = None
        for i in range(1, 5):
            result = subprocess.run(command, cwd=work, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
            out = result.stdout.decode(errors="replace")
            if result.returncode:
                raise SystemExit(out)
            aux = (work / "manuscript.aux").read_bytes()
            if last == aux and "Rerun" not in out:
                break
            last = aux
        else:
            raise SystemExit("Cross-references did not stabilize.\n" + out)
        log = (work / "manuscript.log").read_text(errors="replace")
        bad = re.findall(r"^.*(?:Overfull \\[hv]box|Missing character|(?:LaTeX|Package [\w-]+|"
                         r"xdvipdfmx:) [Ww](?:arning|ARNING)|undefined references).*$",
                         out + "\n" + log, flags=re.M)
        if bad:
            raise SystemExit("\n".join(dict.fromkeys(bad)))
        data = (work / "manuscript.pdf").read_bytes()
        dest = ROOT / "manuscript.pdf"
        print("TeX sources", len(files), "digest", digest.hexdigest(), "passes", i)
        print(sha256(data).hexdigest(), " manuscript.pdf", len(data), "bytes")
        if sys.argv[1:] == ["--compare"]:
            if data != dest.read_bytes():
                raise SystemExit("The PDF differs. Check TeX, fonts, platform and revision.")
            print("The rebuilt bytes match manuscript.pdf.")
        elif not sys.argv[1:]:
            dest.write_bytes(data)
        else:
            raise SystemExit("Usage: python3 build.py [--compare]")


if __name__ == "__main__":
    main()
