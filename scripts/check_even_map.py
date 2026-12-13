"""Check the GP 199 map against source positions and optionally a full audit."""
import argparse
import csv
from collections import defaultdict
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
DOC = ROOT / "docs/even"
ROOTS = (LEAN / "audit199/roots.txt").read_text().splitlines()
HEADINGS = {
    "基本": "1　点集、合并树与边值",
    "6": "2　所有组共用的面内延拓",
    "11": "3　斜率、严格性与逐杆求和",
    "21": "4　从违例到原图上的命题 P",
    "33": "5　恢复取等者、构造、计数与锋利性",
}


def require(cond, message):
    if not cond:
        raise ValueError(message)


def table(path):
    with path.open(encoding="utf-8", newline="") as f:
        yield from csv.DictReader(f, delimiter="\t")


def read_map():
    entries = defaultdict(list)
    index = {}
    for row in table(DOC / "proof-map.tsv"):
        n = row["declaration"]
        file = row["file"]
        path = LEAN / file
        require(path.resolve().is_relative_to(LEAN) and path.suffix == ".lean", file)
        line = int(row["line"])
        require(line > 0, n)
        src = path.read_text(encoding="utf-8").splitlines()[line - 1]
        m = re.search(r"\b(?:def|theorem|lemma|abbrev|structure|class|inductive)\s+([\w.']+)", src)
        require(m and (n == m[1] or n.endswith("." + m[1])), f"{path}:{line} {n}")
        pos = (file, line)
        require(index.setdefault(n, pos) == pos, n)
        entries[(row["item"], row["pages"], row["point"])].append(n)
    require(set(ROOTS) <= index.keys(), "omitted roots")
    ids = [key[0] for key in entries]
    require(len(ids) == len(set(ids)), "duplicate map entry")
    require([i for i in ids if i.isdecimal()] == list(map(str, range(1, 40))), "lemma range")
    require({"P", "A", "E", "达到", "计数", "锋利", "等号", "双", "面"} <= set(ids), "scope")
    print(f"OK {len(entries)} map items, {len(index)} declarations, {len(ROOTS)} audit roots")
    return entries, index


def render(entries, index):
    rows = []
    for (key, pages, point), names in entries.items():
        if key in HEADINGS:
            rows += ["", "## " + HEADINGS[key], "",
                     "| 论文 | 页 | 核对内容 | 声明与源码行 |", "| --- | --- | --- | --- |"]
        def link(n):
            file, line = index[n]
            short = n.removeprefix("GP.Even.")
            return f"[`{short}`](../../lean/{file}#L{line})"
        refs = "<br>".join(map(link, names))
        rows.append(f"| {key} | {pages} | {point} | {refs} |")
    return "\n".join(rows) + "\n\n"


def verify_run(folder, index):
    needed = set(index)
    seen = set()
    with (folder / "closure.tsv").open() as f:
        for row in f:
            n, mod, *_ = row.rstrip("\n").split("\t")
            if n in needed:
                require(mod.replace(".", "/") + ".lean" == index[n][0], n)
                seen.add(n)
    require(needed == seen, f"unreachable {needed-seen}")
    exported = {row.split("\t")[0] for row in (folder / "export.tsv").read_text().splitlines()
                if row.endswith("\t1")}
    require(needed <= exported, "map declarations missing in export")
    # Check direct membership in a theorem's transitive dependency set.
    groups = defaultdict(set)
    for row in table(folder / "membership.tsv"):
        n = row.pop("declaration")
        if n in needed:
            groups[n].update(k for k, v in row.items() if v == "1")
    require(needed == groups.keys() and all(groups.values()), "orphan map declaration")
    for n in ROOTS:
        require(n in groups[n], n)
    print("OK all map entries are in the audited closure and export, with the indicated module")
    print("declaration\tproof_roots")
    for n in sorted(needed):
        print(n, ",".join(r for r in ROOTS if r in groups[n]), sep="\t")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--checks", type=Path)
    ap.add_argument("--write", action="store_true", help="refresh the tables in proof-map.md")
    args = ap.parse_args()
    entries, index = read_map()
    path = DOC / "proof-map.md"
    text = path.read_text()
    a, b = "<!-- begin rows -->\n", "<!-- end rows -->"
    require(text.count(a) == text.count(b) == 1, "map delimiters")
    expected = text.partition(a)[0] + a + render(entries, index) + b + text.partition(b)[2]
    if args.write:
        path.write_text(expected, encoding="utf-8")
    else:
        require(text == expected, "table differs from TSV")
    if args.checks:
        verify_run(args.checks, index)


if __name__ == "__main__":
    main()
