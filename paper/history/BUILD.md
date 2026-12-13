# 接续178编译记录与复验方法

2026-12-13 香港时间。对象为《平面 Steiner 比值的下界》普通不等式完整审阅稿。原件接续135的旧记录仍在 frozen/GP-135.md，本记录仅适用于新版。

## 实际重建

在两个不同的空目录中，每个目录仅放入 GP-178.tex。每次关闭 shell escape，执行 XeLaTeX 两遍。两个目录的第 1、2 遍均正常退出，均为 17 页。首遍有尚未生成的页码、书签目标及交叉引用提示。末遍无未定义引用、缺字、排版溢出或欠满告警。fontspec 探测了 Noto 中未使用的斜体，日志保留信息行，正文使用常规和粗体中文。

| 交付文件 | 字节数 | SHA-256 |
| --- | ---: | --- |
| GP-178.pdf | 297,917 | 8c8fbd67e307f6f614fdb2cefc1d882bba00882860b89c5d215d226e94cd86ac |
| GP-178.tex | 47,064 | 7cbebfdc3d45fb1472ab3f6e25e6f3c997f1fee0c024832e0d75b964db9be9cb |
| GP-178.md | 35,843 | 2a42b6075973d283487a9fa0217bce65e79d077d2c0d017298fae0cdfd736cc2 |

- 同一工具链下两份 PDF 字节完全相同。逐页 144 dpi 图像、版面文字、17 个书签、首页 5 个节跳转和 6 个不同文献地址均一致。7 个字体子集均嵌入并有 Unicode 对照。已检查版心、公式和图文的显示。
- logs/copy1 和 logs/copy2 各含两遍完整引擎日志、命令行输出和 run.json。logs/visual.json 给出逐页像素摘要。日志所示 12 月 12 日 16 时 UTC 是固定的构建时间，等于香港时间 12 月 13 日零时。
- 初排遇到与已有 strong 命令同名、路径箭头命令不兼容、文献段落长行溢出。改用 gpstrong、标准箭头和左齐文献排法，以上问题没有进入交付件。
- 结构检查对齐原件的七节、八项变更、47 个独立公式块、25 条编号引理或推论，以及 32 项依赖登记和 84 条直接依赖。所有登记项从 GP 可追溯，顺序无环。此项仅检查声明的依赖和载体，无法判定一项数学推理是否充分。

## 编译单个文件

完整 TeX Live 或等价发行版需有 XeLaTeX、xeCJK、fontspec、unicode-math、amsmath、geometry、fancyhdr、hyperref、bookmark、TikZ、TeX Gyre Pagella、Heros 及 Pagella Math。系统字体用 Noto Serif CJK SC 与 Noto Sans CJK SC，含粗体。三幅矢量图已嵌入 TeX。只编译单个 .tex 时不需本包其他文件、Python、网络或历史档案。

在空目录放一份 GP-178.tex 后执行以下命令。不要在原件目录直接覆盖保存的 PDF。

~~~sh
export SOURCE_DATE_EPOCH=1797091200
export FORCE_SOURCE_DATE=1
export TZ=Asia/Hong_Kong
xelatex -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode GP-178.tex
xelatex -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode GP-178.tex
sha256sum GP-178.pdf
~~~

实际环境为 Debian 13、XeTeX 3.141592653-2.6-0.999996（TeX Live 2025/dev/Debian）、xdvipdfmx 20240305、xeCJK 3.9.1、fontspec 2.9e、unicode-math 0.8r。中文包来自 texlive-lang-chinese、texlive-lang-cjk 2024.20250309-1，TeX Gyre 包来自 fonts-texgyre 与 fonts-texgyre-math 20180621-6。TeX 的 TEXINPUTS 与 OPENTYPEFONTS 在本机指向这些本地包的解包目录，等效于完整安装。在此共享工作区可先执行 source /workspace/scratch/texenv.sh。其他机器已有对应包时无需选择这个目录。

PDF 标识取 Markdown 摘要的前 128 位。更换引擎、字体或版本可能改变结果，先核对分发件摘要，再比较重建的正文和图像。

## 解压后的可选核对

在解压根目录下执行。Python 版本为 3.12.14，只有最后一步需要 PyMuPDF 1.26.6 与 Poppler 25.03.0。标准库程序用显式条件检查，正文不调用这些程序。

~~~sh
sha256sum -c SHA256SUMS
python3 -I -S typeset.py --check
python3 -I -S check_sources.py > source-check.replay
cmp source-check.replay logs/source-check.json
python3 -I -S check_examples.py > examples.replay
cmp examples.replay logs/examples.json
python3 -I -S rebuild.py new-build
python3 -B check_pdf.py new-build/GP-178.pdf
~~~

typeset.py 根据 GP-178.md、format.tex 和 figures.tex 生成单个 GP-178.tex。加上 --check 只比较字节。check_sources.py 核对指定冻结件、摘录范围、公式和依赖登记。check_examples.py 核对第 2.1 节平方展开、横向系数下界的常数、含桥示例面长、孤立单边的反例和四叶树上的余量抵消符号。程序只作校对，不是形式化证明。
