"""Keep source and license attributions with the generated kernel input.

No binary of the compiler, exporter, checker or their libraries is copied.
"""
import json
from pathlib import Path
import shutil
import sys

from inventory import PROJECT, LEAN, digest, read, require


def record(out):
    dest = out / "upstream"
    dest.mkdir(exist_ok=False)
    modules = {}
    with (out / "closure.tsv").open() as f:
        for line in f:
            mod = line.split("\t", 2)[1].rstrip("\n")
            key = mod.split(".")[0]
            if key not in {"GPEven", "GP", "GP135"}:
                modules.setdefault(key, set()).add(mod)
    require(set(modules) == {"Init", "Mathlib", "Aesop", "Batteries"}, "review external inputs")
    deps = {d["name"]: d for d in json.loads((PROJECT / "lake-manifest.json").read_text())["packages"]}
    lines = [
        "all.ndjson is a machine translation of a selection of kernel declarations,",
        "generated with lean4export. It includes project and upstream declarations.",
        "No change to the upstream mathematical statements is intended. Generated",
        "recursors belong to their source inductive blocks. These notices cover",
        "upstream components only. No project-wide license is assigned here.", "",
    ]
    with (dest / "headers.txt").open("w", encoding="utf-8") as heads, \
            (dest / "modules.tsv").open("w", encoding="utf-8") as rows:
        print("module\tsource_sha256\tolean_sha256\turl", file=rows)
        for key in sorted(modules):
            if key == "Init":
                base = Path(read("lean", "--print-prefix"))
                src = base / "src/lean"
                url = f"https://github.com/leanprover/lean4/blob/{LEAN}/src"
            else:
                spec = deps[key.lower()]
                src = base = PROJECT / ".lake/packages" / spec["name"]
                url = spec["url"].removesuffix(".git") + "/blob/" + spec["rev"]
            title = f"{key}: {len(modules[key])} modules. {url}"
            print(title)
            lines.append(title)
            shutil.copyfile(base / "LICENSE", dest / f"{key}.LICENSE")
            for notice in ("NOTICE", "NOTICE.txt", "NOTICE.md"):
                if (base / notice).exists():
                    shutil.copyfile(base / notice, dest / f"{key}.{notice}")
            for mod in sorted(modules[key]):
                rel = mod.replace(".", "/") + ".lean"
                file = src / rel
                text = file.read_text(encoding="utf-8")
                start = text.index("/-")
                end = text.index("-/", start) + 2
                header = text[start:end]
                require("pache" in header and end < 5000, f"review header for {mod}")
                lib = base / ("lib/lean" if key == "Init" else ".lake/build/lib/lean")
                olean = (lib / rel).with_suffix(".olean")
                print(mod, digest(file), digest(olean), f"{url}/{rel}", sep="\t", file=rows)
                print(mod, header, "", sep="\n", file=heads)
    (dest / "README.txt").write_text("\n".join(lines) + "\n", encoding="utf-8")


if __name__ == "__main__":
    record(Path(sys.argv[1]))
