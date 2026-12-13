# 《逐层距离与偶数点的最短连接》

[45 页 PDF](GP-199.pdf) · [可编辑 TeX](GP-199.tex) · [Markdown](GP-199.md) · [依赖表](DEPENDENCIES.md) · [修订说明与独立审查](../../audits/even/README.md) · [论文与 Lean 的对照](../../docs/even/proof-map.md)

本目录的修订稿 4.1 对应软件版本 v2.0.0。编号 199 指这份论文本身。底本是 2026 年 12 月 13 日的审阅稿 4.0。[冻结副本](frozen)含原始 Markdown、TeX 和依赖表，三个文件的 SHA-256 均记录在 [frozen/SHA256SUMS](frozen/SHA256SUMS)。保留原稿的候选说明，便于读者审查改动。后续扩展未并入本稿。

## 校验与重排

在本目录运行下列命令。第一行检查冻结副本。第二行从底本重算两份正文及依赖表，逐字节与提交的修订稿比较。无参数执行 `python3 edits.py` 会写出修订版三个文本文件。全部插图都是 TeX 源中的 TikZ 代码。

```bash
(cd frozen && sha256sum --check SHA256SUMS)
python3 -B edits.py --check
out=$(mktemp -d)
bash build.sh "$out"
cmp GP-199.pdf "$out/GP-199.pdf"
```

脚本运行两遍 XeLaTeX，关闭 shell escape，检查交叉引用、缺字、溢出与总页数。时间固定为 UTC 2026-12-13 00:00，`SOURCE_DATE_EPOCH=1797120000`。PDF 的两个 trailer ID 取相应 Markdown 摘要的前 16 字节。排版采用 Debian 的 XeTeX 3.141592653-2.6-0.999996、xdvipdfmx 20240305 和 Poppler 25.03.0。不同 TeX 发行版、字体或 PDF 驱动可能改变输出字节。正式验收另做同环境逐字节比较。

| 依赖 | 本次版本 |
| --- | --- |
| texlive-base、texlive-xetex、texlive-pictures、texlive-latex-recommended | 2024.20250309-1 |
| texlive-latex-extra | 2024.20250309-2 |
| texlive-lang-cjk、texlive-lang-chinese | 2024.20250309-1 |
| tex-gyre、fonts-texgyre、fonts-texgyre-math | 20180621-6 |
| fonts-noto-cjk | 1:20240730+repack1-1 |

需 `xeCJK`、`fontspec`、`unicode-math`、`tikz` 和 `fc-match`。TeX Gyre Heros、Pagella、Pagella Math 按文件名加载。中文使用 Noto Sans CJK SC 和 Noto Serif CJK SC。PDF 嵌入所需字形的子集。有关字体的说明见[字体声明](../../docs/notices/README.md)。

## 修订稿的 SHA-256

| 文件 | SHA-256 |
| --- | --- |
| GP-199.md | `d11defd1799faab9921acab03527862d310193c5651c5d64957a4453e53dfacb` |
| GP-199.tex | `891d0b4b42bd110e02c9ac02ff77d24a9bc93d0820aa8c363370daba1ca2a4e2` |
| DEPENDENCIES.md | `2a489265cf36aa7abfa5b925ecd50cf4f16fa404cfd85f9e1138fbe99940c4a1` |
| GP-199.pdf | `bc13465744ca8f936e6df8184715a39b385e1add13fc5329ddd241b285a6eac0` |

## English

This is the Chinese article *Layered distances and shortest connections for even terminal sets*. The publication source is revision 4.1. The review input 4.0 stays in `frozen/`. Running the four commands above checks the source hashes, replays the exact textual edits, typesets the article twice and compares it with the published PDF. XeLaTeX, the named fonts, Poppler and Fontconfig are required. The [English statement guide](../../docs/even/statement.md) explains the formal results and fixed-coordinate counting convention.
