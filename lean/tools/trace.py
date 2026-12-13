"""Look up a shortest path in the recorded Lean dependency graph, offline."""
import argparse
from collections import deque
import csv
import pathlib

HERE = pathlib.Path(__file__).resolve().parents[1] / "evidence/tables"
MAIN = "GP.gilbert_pollak"


def records(path):
    with path.open(encoding="utf-8", newline="") as stream:
        yield from csv.reader(stream, delimiter="\t", quoting=csv.QUOTE_NONE)


def check(ok, message):
    if not ok:
        raise SystemExit(message)


def read_graph(folder):
    declarations = records(folder / "constants.tsv")
    head = next(declarations)
    check(head[:4] == ["module", "declaration", "kind", "local"], "Unexpected constants format")
    roots = head[4:]
    check(len(roots) == len(set(roots)) == 13, "Expected the 13 recorded roots")
    info = {}
    for module, name, kind, local, *flags in declarations:
        check(name not in info and len(flags) == len(roots), "Bad declaration record")
        check({local, *flags} <= {"0", "1"}, "Bad membership flags")
        info[name] = (module, kind, local, flags)
    graph = {name: [] for name in info}
    edges = records(folder / "direct.tsv")
    check(next(edges) == ["declaration", "uses"], "Unexpected direct edge format")
    for before, after in edges:
        check(before in graph and after in graph, "Unknown dependency")
        graph[before].append(after)
    return roots, info, graph


def search(graph, root):
    parents = {root: None}
    pending = deque([root])
    while pending:
        name = pending.popleft()
        for used in graph[name]:
            if used not in parents:
                parents[used] = name
                pending.append(used)
    return parents


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("target", nargs="?", help="full kernel name, including the namespace")
    arg.add_argument("--root", default=MAIN, help="starting name (default %(default)s)")
    arg.add_argument("--tables", type=pathlib.Path, default=HERE, help="saved or newly generated tables/")
    arg.add_argument("--list", action="store_true", help="recompute all 13 root sizes and check membership")
    opt = arg.parse_args()
    if not opt.list and not opt.target:
        arg.error("supply a target name or --list")
    roots, info, graph = read_graph(opt.tables)
    if opt.list:
        print("    all   local  root")
    for k, root in enumerate(roots):
        if not opt.list and root != opt.root:
            continue
        parents = search(graph, root)
        check(parents.keys() == {n for n, rec in info.items() if rec[3][k] == "1"},
              "Reachability disagrees with constants.tsv for " + root)
        if opt.list:
            local = sum(info[n][2] == "1" for n in parents)
            print(f"{len(parents):7} {local:7}  {root}")
    if not opt.target:
        return
    if opt.root not in info or opt.target not in info:
        arg.error("name absent from the recorded logical union (check spelling and namespace)")
    parents = search(graph, opt.root)
    if opt.target not in parents:
        print(f"No dependency path from {opt.root} to {opt.target} in the recorded graph.")
        raise SystemExit(1)
    steps = []
    name = opt.target
    while name is not None:
        steps.append(name)
        name = parents[name]
    print(f"Shortest path of {len(steps)-1} edges in {len(parents)} reachable declarations")
    for k, name in enumerate(reversed(steps)):
        module, kind, _, _ = info[name]
        print(f"{k:3d}  {name}  [{module}, {kind}]")


if __name__ == "__main__":
    main()
