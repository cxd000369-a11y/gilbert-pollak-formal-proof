"""Recompute dependency reachability from direct edges and compare all recorded checks."""
import csv, re, sys
from collections import Counter, deque
from pathlib import Path
from check_lock import sources, insist
from make_checks import inventory

R = Path(sys.argv[1]).resolve()
T = R/"tables"
L = R/"logs"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def table(path):
    with path.open(encoding="utf-8",newline="") as f:
        yield from csv.DictReader(f, delimiter="\t",quoting=csv.QUOTE_NONE)

def names(path):
    rows = path.read_text().splitlines()
    insist(len(rows)==len(set(rows)),f"duplicate in {path}")
    return set(rows)

def walk(graph, roots):
    seen = {}
    queue = deque((r,None) for r in roots)
    while queue:
        x, parent = queue.popleft()
        if x in seen:
            continue
        seen[x] = parent
        queue.extend((y,x) for y in graph[x] if y not in seen)
    return seen

def route(parents, x):
    result = []
    while x is not None:
        result.append(x)
        x = parents[x]
    return " -> ".join(reversed(result))

def printed(path):
    out = {}
    for s in path.read_text().splitlines():
        m = re.match(r"^'(.+)' depends on axioms: \[(.*)\]$",s)
        free = re.match(r"^'(.+)' does not depend on any axioms$",s)
        if not m and not free:
            continue
        k = (m or free)[1]
        ax = set(m[2].split(", ")) if m else set()
        insist(ax<=ALLOWED and k not in out,(k,ax))
        out[k] = ax
    return out

def main():
    checks = list(table(L/"status.tsv"))
    for row in checks:
        insist(row["exit"]=="0" and (L/(row["step"]+".exit")).read_text().strip()=="0",row)
    need = {"inputs","index","main-build","main-lock","main-statement","main-guard","clean-stage",
            "clean-before","clean-build","clean-lock","clean-statement","clean-guard","clean-compare",
            "clean-source","clean-axioms","clean-project","clean-closure","clean-everything","clean-deps"}
    insist(need=={x["step"] for x in checks},"missing steps")
    for part in ("statement","guard"):
        a,b = ((L/(step+"-"+part+".log")).read_text().splitlines()[3:-2] for step in ("main","clean"))
        insist(a==b,part)
    logs = (L/"clean-source.log").read_text()
    insist(logs.count(" -j1 --trust=0 -DwarningAsError=true ") == len(sources())+
           len({s for s,_,p,_ in inventory() if p}),"source check count")
    insist("failures=0" in logs,"source errors")
    mods = names(T/"modules.txt")
    local_modules = {str(f.with_suffix("")).replace("/",".") for f in sources()}
    detected = {m for m in mods if m.split(".")[0] in ("GP","GP135")}
    insist(local_modules == detected, local_modules ^ detected)
    imports = [r["imports"] for r in table(T/"imports.tsv") if r["module"]=="GP.Problem"]
    insist(imports and all(m.startswith(("Mathlib.","Init")) for m in imports),imports)
    print("Modules", len(mods), "Local modules",len(local_modules), "Problem imports",imports)
    rows = list(table(T/"constants.tsv"))
    roots = list(rows[0])[4:]
    entries = {d["declaration"]: d for d in rows}
    local = {n for n,d in entries.items() if d["local"]=="1"}
    insist(len(rows)==len(entries),"duplicate declaration names")
    insist({n for n,d in entries.items() if d["module"] in local_modules}==local, "local set")
    axioms = {n for n,d in entries.items() if d["kind"]=="axiom"}
    insist(axioms==ALLOWED,"unexpected union of axioms")
    skipped = {d["declaration"] for d in table(T/"compiler.tsv")}
    insist(not (skipped & entries.keys()),"executable entry in logical closure")
    graph = {n:[] for n in entries}
    reverse = {n:[] for n in entries}
    edges = 0
    with (T/"direct.tsv").open() as f:
        insist(next(f).rstrip()=="declaration\tuses","edge header")
        for s in f:
            x,y = s.rstrip("\n").split("\t")
            graph[x].append(y)
            reverse[y].append(x)
            edges += 1
    allNames = set(walk(graph, local))
    insist(allNames==entries.keys(),"project closure")
    insist(names(R/"clean-project.txt")==local, "project replay mismatch")
    insist(names(R/"clean-everything.txt")==allNames,"complete replay mismatch")
    print("Logical union",len(allNames),"local",len(local),"direct edges",edges,"compiler-only",len(skipped))
    reach = {}
    for root in roots:
        reach[root]=walk(graph,[root])
        rebuilt = set(reach[root])
        wanted = {x for x,d in entries.items() if d[root]=="1"}
        insist(rebuilt==wanted, f"closure differs for {root}")
        print(root, "closure",len(rebuilt), "local",len(local & rebuilt), "axioms",sorted(rebuilt & axioms))
    g, s, b = "GP.gilbert_pollak", "GP.gilbert_pollak_standard", "GP.gilbert_pollak_library"
    insist(names(R/"clean-closure.txt")==set().union(*(reach[k].keys() for k in (g,s,b))),
           "three-target kernel replay mismatch")
    insist({"OrdinaryGilbertPollak","GP.Standard.M_isLeast",g}<=reach[b].keys(), "independent formulation")
    insist({"GP.Standard.lengths_eq","GP.standard_candidates",g}<=reach[s].keys(), "standard formulation")
    insist(all(entries[n]["module"]=="GP.Problem" for n in local & reach["OrdinaryGilbertPollak"].keys()),
           "unexpected local contribution to problem statement")
    need_main = """GP.finite_superset GP.M_attained GP.terminal_trial GP.geoUltra_H_eq_M
        GP.MST.Route.mst_max GP.MST.Spanning.threshold GP.MST.Spanning.count_components
        GP.Ultra.fees GP.Ultra.p_rules GP.Ultra.p_singleton GP.Ultra.p_sharp
        GP.planar GP.vertex_chord GP.chord GP.network GP.Trial.exists_best GP.compact_scores
        GP.Trial.Valid.reduce GP.Trial.Best.trim GP.Trial.Best.full_balanced
        GP.Trial.Best.avoid_inner GP.Trial.Best.avoid_open GP.Trial.Best.motion_balanced
        GP.Trial.TopD.slope GP.Trial.Balanced.compatible GP.Trial.Ready.connected
        GP.Trial.Ready.edge_lower GP.Trial.Locked.rank GP.Trial.interior
        GP.Drawing.face_bound GP.Drawing.two_face_bound GP.Drawing.hull_count
        GP.Drawing.tight_triangle GP.Trial.Valid.triangle GP.Trial.Valid.as_tree
        GP.triangle_contact GP.triangle_chord GP135.Tree.section5_boundary
        GP135.interior_chord GP135.extend_rules GP.le_S GP.candidates_nonempty""".split()
    insist(set(need_main)<=reach[g].keys(), sorted(set(need_main) - reach[g].keys()))
    print("Required calls in main closure:",len(need_main))
    with (T/"routes.tsv").open("w") as f:
        f.write("target\tdependency\tshortest_chain\n")
        for root in roots:
            for n in sorted(local & reach[root].keys()):
                f.write(f"{root}\t{n}\t{route(reach[root],n)}\n")
    # The ancestor set of each axiom gives its exact users, independently
    # of the #print axioms command and independently of the root columns.
    users = {a:walk(reverse,[a]) for a in sorted(axioms)}
    public = printed(L/"clean-axioms.log")
    private = printed(L/"clean-source.log")
    hist = Counter()
    count = 0
    with (T/"axioms.tsv").open("w") as f:
        f.write("file\tline\tvisibility\tkernel_name\tin_main\taxioms\n")
        for src,line,priv,name in inventory():
            m=str(src.with_suffix("")).replace("/",".")
            kn = f"_private.{m}.0.{name}" if priv else name
            insist(kn in local and entries[kn]["kind"]=="theorem" and entries[kn]["module"]==m,kn)
            reported = private["_private._stdin.0."+name] if priv else public[name]
            actual = {a for a in axioms if kn in users[a]}
            insist(reported==actual, (kn, reported, actual))
            output = ", ".join(sorted(actual))
            hist[output]+=1
            count+=1
            f.write(f"{src}\t{line}\t{'private' if priv else 'public'}\t{kn}\t{int(kn in reach[g])}\t{output}\n")
    insist(count==len(public)+len(private),"theorem count")
    print("All source theorems",count,"public",len(public),"private",len(private))
    for flags, n in hist.items():
        print(n,flags or "(no axioms)")
    print("All checks passed: raw edge traversal, closure replays, definitions, theorem coverage, allowed axioms.")

if __name__=="__main__":
    main()
