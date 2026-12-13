"""Verify the private delivery objects if available, without extracting or running them.

Pass one or more source/ZIP files in any order. File identities are established
by size and SHA-256, independently of their local names or filename extensions.
No private file is needed by the public build.
"""
from hashlib import sha256
from io import BytesIO
from pathlib import Path, PurePosixPath
from zipfile import ZipFile
import argparse
import json

ROOT = Path(__file__).resolve().parents[1]
SOURCE = "dcd3b2553b266b6380e788ea6d78db1c189a4018aeb44422b7379574c876782d"
MAIN = "43d09ec04fa0655e890c2c0a2474833c9255120eed7d452d98b69dab04e6e428"
HISTORY = "ced69fbbbe6780c0f90c2757e56cd17ef1a8cbf91bf6a6f9649bcb3e00c2bcfb"
SIZES = {SOURCE: 825510, MAIN: 4559568, HISTORY: 961618}


def digest(data):
    return sha256(data).hexdigest()


def require(test, reason):
    if not test:
        raise ValueError(reason)


def path_ok(name):
    p = PurePosixPath(name)
    return not p.is_absolute() and ".." not in p.parts and p.as_posix() == name and "\\" not in name


def payload(raw, count):
    marker = chr(96) * 3
    block = raw.decode().split(marker + "json\n", 1)[1].split("\n" + marker, 1)[0]
    obj = json.loads(block)
    files = {}
    for row in obj["files"]:
        name, data = row["path"], row["utf8"].encode()
        require(name not in files and path_ok(name), name)
        require(digest(data) == row["sha256"] and len(data) == row["byte_size"], name)
        files[name] = data
    require(len(files) == count, "payload count")
    return obj, files


def check_rows(files, name, count=None, exact=False):
    seen = set()
    for line in files[name].decode().splitlines():
        pin, path = line.split("  ", 1)
        require(path not in seen and path_ok(path), path)
        require(digest(files[path]) == pin, path)
        seen.add(path)
    if count is not None:
        require(len(seen) == count, name)
    if exact:
        require(seen == set(files) - {name}, "incomplete manifest")
    return seen


def members(data, root="", first_checkpoint=False):
    files = {}
    repeated = []
    with ZipFile(BytesIO(data)) as z:
        require(z.testzip() is None, "CRC")
        for item in z.infolist():
            require(not item.is_dir() and item.filename.startswith(root), "archive layout")
            name = item.filename[len(root):]
            require(path_ok(name), name)
            raw = z.read(item)  # read this entry even if two names coincide
            if name in files:
                # The authenticated 01-ABCD/source.zip writes the same
                # 39-byte root module twice under two different timestamps.
                require(first_checkpoint and name == "GP135.lean" and raw == files[name], name)
                require(digest(raw) == "11747086193874a25cda772fedb3dca7af650200da56de559cf337c643189e93",
                        "unexpected checkpoint 01 duplicate")
                repeated.append(name)
            files[name] = raw
    require(repeated == (["GP135.lean"] if first_checkpoint else []), "duplicate list")
    if repeated:
        print("01-ABCD GP135.lean duplicate verified as two identical 39-byte entries.")
    return files


def tree(files, prefix):
    return {k[len(prefix):]: b for k, b in files.items() if k.startswith(prefix)}


def verify_public(files):
    names = sorted(k for k in files if k.startswith("GP") and k.endswith(".lean"))
    require(len(names) == 73, "proof count")
    fixed = ["replay.sh", "lakefile.toml", "lake-manifest.json", "lean-toolchain", "frozen/178.md"]
    audit = [k for k in files if k.startswith("audit/") and k != "audit/check_lock.py"]
    for key in names + fixed + audit:
        require((ROOT / key).read_bytes() == files[key], key)
    require(files["audit/check_lock.py"] == (ROOT / "tools/historical/check_lock.py").read_bytes(),
            "original input checker")
    original = files["frozen/135.md"].splitlines(keepends=True)
    excerpt = (ROOT / "frozen/135-ordinary.md").read_bytes().splitlines(keepends=True)
    spans = [(44, 47), (50, 53), (58, 61), (67, 122), (124, 139), (144, 229)]
    for start, end in spans:
        for number in range(start, end + 1):
            expected = original[number - 1]
            # Keep the lower-bound argument and omit three forward references.
            if number in (61, 204):
                expected = (expected.decode().rsplit("。", 2)[0] + "。\n").encode()
            elif number == 173:
                expected = expected.decode().split("。", 1)[1].encode()
            require(expected == excerpt[number - 1], "135 line " + str(number))
    _, previous = payload(files["frozen/prior.md"], 76)
    reused = ["lean-toolchain", "lake-manifest.json"] + [k for k in names if k.startswith("GP135")]
    require(len(reused) == 7 and all(files[k] == previous[k] for k in reused), "reused files")
    print("73 proof modules, 5 inputs and drivers,", len(audit), "audit files, original checker,")
    print("167 complete lines and 3 partial lines of 135, 76 earlier payloads and 7 verbatim reused files verified.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", type=Path, nargs="+")
    docs = {}
    for file in parser.parse_args().files:
        require(file.stat().st_size in SIZES.values(), "unexpected file size")
        data = file.read_bytes()
        key = digest(data)
        require(key in SIZES and key not in docs and len(data) == SIZES[key], "unknown or duplicate input")
        docs[key] = data
        print("Authenticated", key, len(data), "bytes")
    source = None
    if SOURCE in docs:
        meta, source = payload(docs[SOURCE], 99)
        require(meta["zip_sha256"] == MAIN and meta["zip_byte_size"] == SIZES[MAIN], "ZIP identity")
        print("Source handoff verified (99 files).")
        verify_public(source)
    if MAIN in docs:
        files = members(docs[MAIN], "GP-Ordinary/")
        check_rows(files, "SHA256SUMS", 163, True)
        print("Complete archive CRC and 163 checksums verified.")
        original = {k: b for k, b in files.items() if not k.startswith("evidence/")
                    and k not in {"SHA256SUMS", "Guide.html"}}
        require(len(original) == 99, "source count")
        if source is not None:
            require(source == original, "handoff versus archive")
            print("All 99 handoff files exactly match the archive.")
        else:
            source = original
            verify_public(source)
    if HISTORY in docs:
        history = members(docs[HISTORY], "GP-Ordinary-checkpoints/")
        check_rows(history, "SHA256SUMS", 333, True)
        print("History archive CRC and 333 checksums verified.")
        folders = sorted({k.split("/")[0] for k in history if "/" in k})
        require(len(folders) == 6, "history count")
        for i, (folder, count) in enumerate(zip(folders, (28, 62, 74, 71, 75, 87)), 1):
            require(folder.startswith(f"{i:02}-"), folder)
            stage = tree(history, folder + "/")
            if i < 3:
                inner = members(stage["source.zip"], first_checkpoint=(i == 1))
                require(len(inner) == (30 if i == 1 else 64), "nested archive")
                print(folder, "nested ZIP CRC and", len(inner), "unique paths checked.")
                stage.update(inner)
            checked = check_rows(stage, "hashes.txt", count)
            print(folder, len(checked), "stage digests verified.")
            if i == 6:
                verify_public(stage)
                if source is not None:
                    same = set(source).intersection(stage)
                    require(len(same) == 90 and all(source[k] == stage[k] for k in same),
                            "checkpoint 06 versus source handoff")
                    print("90 shared files of checkpoint 06 match the source handoff.")
    print("All supplied objects verified.")


if __name__ == "__main__":
    main()
