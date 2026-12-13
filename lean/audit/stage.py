"""Make an empty build directory. Only the pinned package directory is linked."""
from pathlib import Path
from check_lock import sources, insist, sha
import shutil, sys

def extras():
    return [Path("lean-toolchain"), Path("lake-manifest.json"),Path("lakefile.toml"),
            Path("replay.sh"), *sorted(Path("audit").glob("*.py")),
            *sorted(Path("audit").glob("*.lean")), *sorted(Path("frozen").glob("*.md"))]

def main():
    mode, dest = sys.argv[1:3]
    root = Path.cwd()
    copy = Path(dest).resolve()
    insist(root != copy and mode in ("stage","compare"), "mode or destination")
    if mode == "stage":
        copy.mkdir(exist_ok=False)
        (copy/".lake").mkdir()
        (copy/".lake/packages").symlink_to((root/".lake/packages").resolve(),target_is_directory=True)
    print("Original",root,"\nComparison",copy)
    print("Pinned packages", (copy/".lake/packages").resolve(strict=True))
    for path in sources()+extras():
        target = copy/path
        if mode == "stage":
            target.parent.mkdir(parents=True,exist_ok=True)
            shutil.copy2(path,target)
        insist(target.read_bytes()==path.read_bytes(),str(path))
        print(sha(path.read_bytes()),path)
    if mode=="stage":
        insist(not (copy/".lake/build").exists(),"clean project must have no build outputs")
        insist(not any(copy.glob("**/*.olean")),"no local oleans allowed")
        print("No local .lake/build or project .olean. Ready to rebuild.")
    else:
        same = 0
        for src in sources():
            path=Path(".lake/build/lib/lean")/src.with_suffix(".olean")
            h1 = sha(path.read_bytes())
            h2 = sha((copy/path).read_bytes())
            same += int(h1==h2)
            print(h1,h2,path)
        print(f"identical .olean digests {same}/{len(sources())}")
        print("Source, lock, audit and input bytes identical.")
if __name__=="__main__":
    main()
