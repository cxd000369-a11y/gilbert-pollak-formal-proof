# 独立数学审查与处置记录

[审查全文](GP199-review.md) · [独立复算程序](GP199-checks.py) · [原运行输出](GP199-run.txt) · [冻结底本](../../paper/even/frozen/GP-199.md) · [4.1 修订稿](../../paper/even/GP-199.pdf)

审查于 2026-12-13 在与证明实现分开的 AI 会话中进行。审查者仅使用 199 审阅稿 4.0 和原依赖表，独立重建了下界、等号和树数两条证明链。这里的独立性指分开的内部审查过程。论文尚未经外部同行评审。复核时也检查了 [Lean 题面](../../lean/GPEven/Problem.lean)、[实参应用](../../lean/audit199/Guard.lean)、[逐项对照](../../docs/even/proof-map.md) 和实际依赖。书面报告没有代替内核验收。

## 影响结论的范围问题

**命题 P 的标签总数。** 冻结依赖表 P 行和梯度证明均要求全标签数至少四，原正文第 1.6 节标题未明说。孤立地将 P 用于三个标签时，正差部分已有反例。审查稿第 25 页取三角形边长 $1,L,L$，$L^2=33/32$，标记底边两端，用一组与补组在两条边上接一根杆。可行费给出的放大平方梯度超出量在 $(0.0107,0.0108)$，这两点间的费用差大于杆长。该计算可用附带脚本复算。

4.1 在第 7 页及 [P 的独立题面](../../lean/GPEven/ContactProblem.lean) 明确写出 $n\ge4$。这里 $n$ 计**全部标签**，可为奇数。坐标支撑只须非空，可以只有一个、两个或三个点。`GP.Even.every_network` 的 `hn` 约束 `Fintype.card L`。`s` 只用于放置和合法接点。组的并为 `Finset.univ`，偶性只要求 `W.card % 2 = 0`。任意可行计费都允许。取等蕴含整个原网络像在原图和临界闭面之内，且与原图的交为有限集。A 一开始就要求偶数且至少四。E 的两点情形独立证明。两条主定理均无须收窄。

**引理 3 的零角。** 第三点在紧边延长线上时夹角可以为零。第 5 页及依赖表修订为两条视线向量的内积为正。紧边上无第三点、平面性和异侧判据均可使用这个结论。没有增加一般位置条件。

## 其余澄清

| 位置 | 4.1 的处理 | 可检查入口 |
| --- | --- | --- |
| §1.1、§5.1 | 阈值类限于非负高度，规定距离为一限于异标 | `GP199.mst_threshold`、`GP199.merge_nodes`、`GP199.PositiveUltra` |
| §1.3 | 给定数据和位置满足坐标条件，当且仅当存在达到下界的网络。对任意给定网络只断言下界 | `GP199.theoremA`、`GP199.attainable_iff` |
| §1.3、§5.7 | 固定终端坐标，按几何并集计数。四点反射可能产生两个不同子集 | `GP199.optimal_iff_tree`、`GP199.four_count`、`GP199.chain_four` |
| §1.3 回到真实终端 | 调用 A 时注明偶数且至少四。两点单列 | `GP.Even.statementTwo`、`GP199.theoremE` |
| §1.6 | 明示全树可行计费、非空部分放置和任意偶和表 | `GP199.theoremP`、`GP.Even.every_network` |
| 首页及 PDF 属性 | 标注版本、AI 参与和外部同行评审状态 | [精确编辑脚本](../../paper/even/edits.py) |

未把后续更强猜想并入此版本。不同高度之间的约束不能缩减到父子。审查以共线坐标 $0,1,3,7$ 复核非相邻祖孙的反例，两条父子约束左边均等于一，跨两层的左边为 $109/105$。独立定义 `admissible` 检查每个严格嵌套对。附记一已弃用的参数也在脚本中用作负面对照。

## 复跑与证据边界

从仓库根目录执行。原环境为 Python 3.12.14、SymPy 1.14.0。使用其他版本时第一行会反映版本差异。不要禁用断言。

```bash
python3 -B audits/even/GP199-checks.py \
  --source paper/even/frozen/GP-199.md \
  --deps paper/even/frozen/DEPENDENCIES.md > /tmp/gp199-review-run.txt
cmp audits/even/GP199-run.txt /tmp/gp199-review-run.txt
```

复算包含 14 个边值比较顶点、1,584 个分划局部情形、123 项恒等式与符号检验，以及 110 组精确坐标样本。程序只校核这些计算。任意规模、分片覆盖、所有取等者和计数的证明由数学论证及 Lean 声明给出。

审查报告仅第 826、830、836 行替换私有档案定位符，改用仓库相对链接。数学内容、行号和原稿哈希保留。下表区分原摘要和可供下载的文件。

| 项目 | SHA-256 |
| --- | --- |
| 原内部审查 Markdown | `c7ffeb72cee5070cd37618afa656ec3b06a5a4d99417d270089300a50840f08c` |
| 公开审查 Markdown | `c46230f1d8c434e01da40c9768a57253bab6bf406c294b0c9b5f9686933ed70a` |
| 复算程序 | `59b48a577bcf448cfc4bdc85c8e0ac7184132d7743a605bda58811988c30695d` |
| 复算记录 | `05cf8f81cbafff875f25d15e2253afdd2c507d4538c954080c67f4436a011897` |

## English summary

A separate internal review reconstructed both parts of the argument. It identified an essential quantifier in Proposition P. The full label set must have at least four elements, as in the original dependency table. A counterexample for three labels uses just two contacts and a single segment. Smaller sets of *placed* labels are still allowed. Revision 4.1 also states the positive dot-product condition in Lemma 3 so that a zero viewing angle is included. The corrections leave A, E and the equality cases unchanged. The complete mathematics of the review and the original independent check program are supplied here. The three private archive locators are replaced with repository references.
