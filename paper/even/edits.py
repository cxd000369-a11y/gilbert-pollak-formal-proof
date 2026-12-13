"""Apply only the documented changes to GP-199 review draft 4.0.

Run from the paper/even directory. With --check, compare both editable
files and the dependency table with the expected revised bytes.
"""
from hashlib import sha256
from pathlib import Path
import re
import sys

base = Path(__file__).resolve().parent
frozen = base / "frozen"
for row in (frozen / "SHA256SUMS").read_text().splitlines():
    digest, filename = row.split()
    if sha256((frozen / filename).read_bytes()).hexdigest() != digest:
        raise ValueError(filename)


def emit(filename, text):
    data = text.encode("utf-8")
    if sys.argv[1:] == ["--check"]:
        if (base / filename).read_bytes() != data:
            raise ValueError("Mismatch " + filename)
    elif len(sys.argv) == 1:
        (base / filename).write_bytes(data)
    else:
        raise SystemExit("usage: python3 edits.py [--check]")
    print(sha256(data).hexdigest(), filename)
    return sha256(data).hexdigest()


def revised(tex):
    name = "GP-199." + ("tex" if tex else "md")
    src = (frozen / name).read_text(encoding="utf-8")

    def edit(old, new, count=1):
        nonlocal src

        def math(s):
            if not tex:
                return s
            return re.sub(r"\$([^$]+)\$", lambda m: r"\(" + m[1] + r"\)", s)
        a, b = math(old), math(new)
        if src.count(a) != count:
            raise ValueError((name, a, count, src.count(a)))
        src = src.replace(a, b)

    edit("审阅稿 4.0", "修订稿 4.1", 3 if tex else 1)
    edit("审阅范围", "核验范围")
    edit("内部纸面候选证明。下界不依赖取等分类、普通 Gilbert–Pollak 不等式或数值计算。未经外部同行评审或形式化验收。",
         "下界独立于取等分类、普通 Gilbert–Pollak 结论及数值计算。AI 参与研究、撰写、Lean 形式化与内部审查。尚未经外部同行评审。")
    edit("对每个高度 $a$，关系", r"对每个 $a\ge0$，关系")
    edit("仅有以下两种给定数据和放置可以取等，且都达到。",
         "存在网络取等，当且仅当给定数据和放置属于以下两种情形之一。")
    edit("这里对同一固定点集按几何网络计数。", "固定终端坐标，按网络在平面中的点集计数。")
    edit(r"任意真实点集使用引理 1 的 $\lambda$，便满足定理 A 的全部假设。",
         r"$n\ge4$ 为偶数时，真实点集取引理 1 的 $\lambda$，满足定理 A 的假设。")
    edit("任一第三点看紧边所成的角严格锐。",
         "从第三支撑点指向紧边两端的向量内积为正，夹角可为零。")
    edit("命题 P　任意部分放置及原图定位", r"命题 P　全标签数 $n\ge4$，任意部分放置及原图定位")
    edit(r"固定 $\lambda$、整棵树的一套计费以及 $\ell=4\mathcal B$。允许任意部分放置、任意偶和表。",
         r"固定 $\lambda$、全树的一套可行计费与 $\ell=4\mathcal B$。任取非空支撑子集及合法放置，任取偶和表。")
    edit(r"命题 P 不要求 $n$ 偶。", r"$n$ 可奇可偶，支撑点可少于四个。")
    edit("若根高为一，所有规定距离均为一。", "若根高为一，所有异标规定距离均为一。")
    if tex:
        edit("Candidate argument for independent review.",
             "Even terminal sets, equality and geometric multiplicity.")
        edit("6fa5711b058d337f279ca2765b7fa082", mdhash[:32], 2)
    return emit(name, src)


mdhash = revised(False)
revised(True)
deps = (frozen / "DEPENDENCIES.md").read_text(encoding="utf-8")
deps = deps.replace("审阅稿 4.0", "修订稿 4.1").replace("第三点看紧边严格锐", "第三点到紧边两端的向量内积为正")
emit("DEPENDENCIES.md", deps)
