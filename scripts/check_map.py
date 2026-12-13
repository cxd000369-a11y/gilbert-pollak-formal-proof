"""Match paper references and line links against declarations in a completed Lean run."""
import argparse
import csv
import io
from pathlib import Path
import re
from check_tree import ROOT, require

LEAN = ROOT / "lean"
MAIN = "GP.gilbert_pollak"
TARGETS = (MAIN, MAIN + "_standard", MAIN + "_library")
SHEET = ROOT / "docs/proof-map.tsv"


def records(path, key):
    with path.open(encoding="utf-8", newline="") as stream:
        return {row[key]: row for row in csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE)}


def absolute(name):
    return name if name.startswith(("GP.", "GP135.")) or name == "OrdinaryGilbertPollak" else "GP." + name


def make_map(tables):
    constants = records(tables / "constants.tsv", "declaration")
    index = records(tables / "axioms.tsv", "kernel_name")
    md = (ROOT / "docs/proof-map.md").read_text(encoding="utf-8")
    mark = chr(96)
    links = re.findall(r"\[" + mark + r"([\w.]+)" + mark + r"\]\(\.\./lean/([\w/]+\.lean)#L(\d+)\)(†?)", md)
    require(len(links) == len(re.findall(r"\]\(\.\./lean/[^)]+#L", md)), "Unparsed source link")
    linked = {}
    for short, file, line, dagger in links:
        name = absolute(short)
        entry = constants[name]
        require(entry["local"] == "1" and entry["module"].replace(".", "/") + ".lean" == file, name)
        text = (LEAN / file).read_text(encoding="utf-8").splitlines()[int(line)-1]
        require(name.split(".")[-1] in text, f"{name} at {file}:{line}")
        if name in index:
            checked = index[name]
            require((checked["file"], checked["line"], checked["in_main"], checked["visibility"])
                    == (file, line, entry[MAIN], "public"), name)
            require(bool(dagger) == (entry[MAIN] == "0"), "Dagger: " + name)
        else:
            require(entry["kind"] != "theorem" and not dagger, "Definition: " + name)
        row = (name, "lean/" + file, line, entry["module"], entry["kind"], *(entry[k] for k in TARGETS))
        require(linked.setdefault(name, row) == row, "Inconsistent duplicate link: " + name)
    tex = (ROOT / "paper/sections/formal.tex").read_text(encoding="utf-8")
    # Library names, namespaces and local filenames are not project declarations.
    other = {"G.edgeFinset", "GP.", "GP.lean", "GP/Problem.lean", "GP135",
             "GP135.", "SimpleGraph", "Sym2.lift", "dist"}
    cited = {absolute(n) for n in re.findall(r"\\id\{([^}]+)\}", tex) if n not in other}
    require(cited and cited <= linked.keys(), f"Unmapped article references: {cited - linked.keys()}")
    require(len(linked) >= 95, "Missing source locations")
    print(f"Checked {len(links)} links to {len(linked)} declarations including {len(cited)} from Section 11.")
    result = io.StringIO()
    table = csv.writer(result, delimiter="\t", lineterminator="\n")
    table.writerow(("name", "source", "line", "module", "kind", *TARGETS, "named_in_section_11"))
    for name, row in sorted(linked.items()):
        table.writerow((*row, int(name in cited)))
    return result.getvalue().encode()


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--tables", type=Path, default=LEAN / "evidence/tables")
    cli.add_argument("--output", type=Path, help="write a new file instead of comparing the recorded map")
    args = cli.parse_args()
    result = make_map(args.tables)
    if args.output:
        with args.output.open("xb") as f:
            f.write(result)
    else:
        require(SHEET.read_bytes() == result, "proof-map.tsv differs")
        print("Recorded map matches.")
