"""Compare Lean's root closures with the pinned lean4export 3.1.0 input to Nanoda.

This audit parses the expressions, not just the declaration headers. It
reconstructs direct dependencies using Lean 4.19.0's ConstantInfo and
Expr.getUsedConstantsAsSet convention, adding mutual inductive type names.
It also checks closure of all extra records (including generated recursors)
that the exporter emits in indivisible blocks. Nanoda checks their types.
"""
from array import array
from collections import Counter
from hashlib import sha256
from pathlib import Path
import argparse
import json
import re

AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
META = {
    "lean": {"version": "4.19.0", "githash": "6caaee842e9495688c1567e78c0e68dbb96942aa"},
    "exporter": {"version": "3.1.0", "name": "lean4export"},
    "format": {"version": "3.1.0"},
}


def require(ok, what):
    if not ok:
        raise ValueError(what)


def lines(path):
    return path.read_text(encoding="utf-8").splitlines()


def write_lines(path, items):
    with path.open("w", encoding="utf-8") as f:
        for item in items:
            print(item, file=f)


def altered_prefix(ndjson):
    """One changed de Bruijn index through the first complete inductive block."""
    parts = []
    with Path(ndjson).open("rb") as f:
        for raw in f:
            parts.append(raw)
            require(len(parts) < 10000, "expected an early inductive block")
            if "inductive" in json.loads(raw):
                break
    head = b"".join(parts)
    edit = head.replace(b'"bvar":0', b'"bvar":1', 1)
    require(head != edit, "missing control index")
    return edit


def closure(graph, start):
    seen, todo = set(), list(start)
    while todo:
        x = todo.pop()
        if x not in seen:
            seen.add(x)
            todo.extend(graph[x])
    return seen


class Export:
    def __init__(self):
        self.names = [""]
        self.columns = [array("i") for _ in range(4)]
        self.kind, self.graph, self.pack = {}, {}, {}
        self.rules, self.extra = {}, {}
        self.projections = set()
        self.meta = None
        self.nrules = self.rows = 0

    def expr(self, row):
        # Rows are in topological order. Each expression has at most
        # three children. The last column holds a constant's name index.
        i = row.pop("ie")
        require(i == len(self.columns[0]) and len(row) == 1, "bad expr id")
        key, v = next(iter(row.items()))
        a = b = c = ref = -1
        if key == "const":
            ref = v["name"]
        elif key == "app":
            a, b = v["fn"], v["arg"]
        elif key in ("forallE", "lam"):
            a, b = v["type"], v["body"]
        elif key == "letE":
            a, b, c = v["type"], v["value"], v["body"]
        elif key == "proj":
            a = v["struct"]
            self.projections.add(self.names[v["typeName"]])
        elif key == "mdata":
            a = v["expr"]
        else:
            require(key in ("natVal", "strVal", "bvar", "sort"), key)
        require(max(a, b, c) < i, "forward reference")
        self.columns[0].append(a)
        self.columns[1].append(b)
        self.columns[2].append(c)
        self.columns[3].append(ref)

    def deps(self, roots):
        first, second, third, ref = self.columns
        seen, out, todo = set(), set(), list(roots)
        while todo:
            i = todo.pop()
            if i in seen:
                continue
            seen.add(i)
            if ref[i] != -1:
                out.add(self.names[ref[i]])
            if first[i] != -1:
                todo.append(first[i])
            if second[i] != -1:
                todo.append(second[i])
            if third[i] != -1:
                todo.append(third[i])
        return out

    def decl(self, rec, kind):
        n = self.names[rec["name"]]
        require(n not in self.kind and n, "duplicate or anonymous declaration " + n)
        require(not rec.get("isUnsafe") and rec.get("safety", "safe") == "safe", n)
        seeds = [rec["type"]]
        if kind in ("thm", "def", "opaque"):
            seeds.append(rec["value"])
        deps = self.deps(seeds)
        if kind == "types":
            deps.update(self.names[k] for k in rec["ctors"] + rec["all"])
        if kind == "ctors":
            deps.add(n)
        if kind == "recs":
            deps.update(self.names[k] for k in rec["all"])
            self.nrules += len(rec["rules"])
            self.rules[n] = self.deps(x["rhs"] for x in rec["rules"])
        self.kind[n], self.graph[n] = kind, deps
        return n

    def parse(self, path):
        digest = sha256()
        quot = set()
        with path.open("rb") as f:
            for raw in f:
                self.rows += 1
                digest.update(raw)
                row = json.loads(raw)
                if "ie" in row:
                    self.expr(row)
                elif "in" in row:
                    require(len(self.names) == row["in"], "bad name id")
                    obj = row.get("str", row.get("num"))
                    stem = self.names[obj["pre"]]
                    end = obj["str"] if "str" in obj else str(obj["i"])
                    self.names.append(stem + "." + end if stem else end)
                elif "il" in row:
                    continue
                elif "meta" in row:
                    require(self.meta is None and row["meta"] == META, "metadata")
                    self.meta = row["meta"]
                elif "inductive" in row:
                    block = {self.decl(rec, kind) for kind in ("types", "ctors", "recs")
                             for rec in row["inductive"][kind]}
                    for n in block:
                        self.pack[n] = block
                else:
                    kind, rec = next(iter(row.items()))
                    require(len(row) == 1 and kind in ("thm", "def", "opaque", "quot", "axiom"), kind)
                    n = self.decl(rec, kind)
                    if kind == "quot":
                        quot.add(n)
        for n in quot:
            self.pack[n] = quot
        require(self.meta == META, "missing metadata")
        self.hash = digest.hexdigest()
        print(f"SHA256 {self.hash}  {path.name}")
        print("Exported", len(self.graph), "declarations", dict(sorted(Counter(self.kind.values()).items())))
        require({n for n, k in self.kind.items() if k == "axiom"} == AXIOMS, "axiom set")
        refs = self.projections.union(*self.graph.values(), *self.rules.values())
        require(refs <= self.kind.keys(), f"unbound refs {sorted(refs - self.kind.keys())[:20]}")
        print("All references, including recursor rules and projection types, resolve.")


def verify(ndjson, out, root_file):
    for test in ("targets", "kernel", "wide", "export", "nanoda", "readback"):
        require(lines(out / (test + ".exit")) == ["0"], test)
    names = lines(out / "closure.names")
    require(names and len(names) == len(set(names)), "empty or duplicate closure list")
    want = set(names)
    roots = lines(root_file)
    require(roots and len(roots) == len(set(roots)), "empty or duplicate root list")
    require(set(roots) <= want, "missing kernel roots")
    wide = set(lines(out / "wide.names"))
    require(want <= wide, "wide audit omits closure members")
    types = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$",
                       (out / "targets.log").read_text(), re.M)
    require([n for n, _ in types] == roots, "axiom report")
    require(all(set(a.split(", ")) == AXIOMS for _, a in types), "unexpected project axiom")
    kernel_sizes = {}
    for kind, size in (("kernel", len(names)), ("wide", len(wide))):
        report = (out / (kind + ".log")).read_text()
        require(f"replaying {size} declarations, base imports = 0, trustLevel = 0" in report and
                report.rstrip().endswith("kernel replay complete"), kind + " replay")
        require(set(re.findall(r"^allowed axiom (.+)$", report, re.M)) == AXIOMS, kind + " axioms")
        if kind == "kernel":
            require("nonlogical compiler entry excluded" not in report, "exclusion from closure")
        else:
            require("selected 332 local modules" in report, "partial project")
        details = re.findall(r"^([^:\n]+): (\d+) dependencies \(inclusive\), axioms #\[([^\]]+)\]$", report, re.M)
        require([n for n, _, _ in details] == roots, kind + " missing root log")
        for n, sz, a in details:
            require(set(a.split(", ")) == AXIOMS, kind + " " + n)
            require(kernel_sizes.setdefault(n, int(sz)) == int(sz), kind + " closure size")
    print(f"All {len(roots)} axiom reports match both kernel runs. Broad check: {len(wide)} declarations.")
    cfg = json.loads((out / "strict.json").read_text())
    require(cfg == json.loads((root_file.parent / "strict.json").read_text()) and
            (out / cfg["export_file_path"]).resolve() == ndjson.resolve(), "wrong strict input")
    tight = json.loads((out / "reject-choice.json").read_text())
    require(tight == {**cfg, "permitted_axioms": ["propext", "Quot.sound"]}, "negative policy")
    require(lines(out / "negative.exit") == ["1"] and
            'unpermitted axiom "Classical.choice"' in (out / "negative.log").read_text(),
            "negative control")
    print("Tightened policy rejected the identical input at Classical.choice as expected.")
    require(cfg["unpermitted_axiom_hard_error"] is True and
            cfg["unsafe_permit_all_axioms"] is False and
            set(cfg["permitted_axioms"]) == AXIOMS and len(cfg["permitted_axioms"]) == 3,
            "Nanoda policy")
    exp = Export()
    exp.parse(ndjson)
    nvalues = sum(t in ("def", "thm", "opaque") for t in exp.kind.values())
    require(lines(out / "readback.log") == [
        f"Read {exp.rows} records, {len(exp.columns[0])} expressions",
        f"Matched {len(exp.graph)} declarations, {nvalues} bodies, {exp.nrules} recursor rules",
        f"OK all {len(roots)} targets included, alpha-equivalent types and values"], "expression readback")
    require(lines(out / "altered.exit") == ["1"] and
            (out / "altered-prefix.ndjson").read_bytes() == altered_prefix(ndjson) and
            "type mismatch Equivalence" in (out / "altered.log").read_text(), "readback control")
    print("Structural readback counts and changed-index rejection agree.")
    nano = lines(out / "nanoda.log")
    require((out / "nanoda.exit").read_text().strip() == "0", "Nanoda exit")
    require(nano[-1] == f"Checked {len(exp.graph)} declarations with no errors", nano[-1])
    require({line.split()[1].split(".{")[0] for line in nano if line.startswith("axiom ")}
            == AXIOMS, "Nanoda axiom report")
    require(set(roots) <= {n for n, k in exp.kind.items() if k == "thm"}, "unexported theorem")
    require(closure(exp.graph, roots) == want, "Lean and NDJSON closures differ")
    print(f"All {len(roots)} theorem roots and all {len(want)} dependencies are present.")
    kernel_graph, modules = {}, {}
    for row in lines(out / "closure.tsv"):
        n, m, *edges = row.split("\t")
        require(n in want and n not in kernel_graph, f"unexpected or repeated name {n}")
        kernel_graph[n], modules[n] = set(edges), m
        require(kernel_graph[n] == exp.graph[n], f"edge mismatch {n}: {kernel_graph[n] ^ exp.graph[n]}")
    require(kernel_graph.keys() == want, "incomplete kernel graph")
    print(f"Matched {sum(map(len, kernel_graph.values()))} direct dependency edges.")
    require(all(modules[n].split(".")[0] in ("Mathlib", "Init")
                for n, t in exp.kind.items() if t == "opaque"), "unexpected opaque")
    write_lines(out / "opaque.tsv", (f"{n}\t{modules[n]}" for n in sorted(exp.kind)
                                      if exp.kind[n] == "opaque"))
    # A recursor and its rules can be exported even when not called by any root.
    packed = {n: ds | exp.pack.get(n, set()) | exp.rules.get(n, set()) for n, ds in exp.graph.items()}
    require(closure(packed, roots) == exp.graph.keys(), "unexplained additional records")
    extra = sorted(exp.graph.keys() - want)
    print("Block records beyond the dependency set:", len(extra),
          dict(sorted(Counter(exp.kind[n] for n in extra).items())))
    write_lines(out / "export.tsv", (f"{n}\t{exp.kind[n]}\t{int(n in want)}" for n in sorted(exp.graph)))
    write_lines(out / "extra.tsv", (f"{n}\t{exp.kind[n]}" for n in extra))
    banned = {"GP.gilbert_pollak", "GP.gilbert_pollak_standard", "GP.gilbert_pollak_library"}
    groups = {}
    summary = ["root\tclosure\tproject\tpropext\tClassical.choice\tQuot.sound"]
    for n in roots:
        deps = closure(exp.graph, [n])
        require(len(deps) == kernel_sizes[n], f"kernel count {n}")
        require(deps == closure(kernel_graph, [n]), f"different dependency set for {n}")
        require(not deps & banned, f"{n} uses {deps & banned}")
        if n in ("GP199.lowerE", "GP199.lowerA", "GP.Even.every_network", "GP199.theoremP"):
            forbidden = [c for c in deps if modules[c].startswith(("GPEven.Path", "GPEven.ZigRealize",
                         "GPEven.Equality", "GPEven.ZigProjection", "GPEven.ZigPassage",
                         "GPEven.ZigFour", "GPEven.Main"))]
            require(not forbidden, f"reverse dependency {forbidden}")
        local = {d for d in deps if modules[d].split(".")[0] in {"GP", "GPEven", "GP135"}}
        groups[n] = deps
        flags = "\t".join(str(int(a in deps)) for a in ("propext", "Classical.choice", "Quot.sound"))
        summary.append(f"{n}\t{len(deps)}\t{len(local)}\t{flags}")
    contact = {"GP.Even.every_network", "GP.Even.Selected.impossible", "GP.Even.Geom.faceLocalAll",
               "GP.Even.edgeF_rules", "GP.Even.faceF_rules"}
    for n in ["GP199.theoremP", "GP199.lowerA", "GP199.lowerE", "GP199.theoremA", "GP199.theoremE"]:
        require(contact <= groups[n], f"missing geometric comparison for {n}")
    recovery = {"GP.Even.norm_paths", "GP.Even.SplitTree.recovered", "GP.Even.countOK_of_witness",
                "GP.Zig.chain_unique", "GP.Zig.two_optima", "GP.Zig.realize"}
    for n in ["GP199.theoremA", "GP199.theoremE"]:
        require(recovery <= groups[n], f"missing classification for {n}")
    print("Independent lower bounds, geometric comparison and classification dependencies checked.")
    write_lines(out / "roots.tsv", summary)
    write_lines(out / "membership.tsv", ["declaration\t" + "\t".join(roots)] +
                [name + "\t" + "\t".join(str(int(name in groups[n])) for n in roots) for name in names])
    print("\n".join(summary))
    print("OK complete root coverage, direct edges and all generated records")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ndjson", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    verify(args.ndjson, args.out, Path(__file__).with_name("roots.txt"))
