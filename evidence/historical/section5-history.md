> **历史材料。** 早期局部 Lean 核验，只覆盖指定接口。
>
> 本公开副本隐去内部链接或文件标识，原文所指路径和状态均属当时的档案。公开版路径见相应目录说明。
>
> 整理前文本的 SHA-256 为 `c8f8615e07829b6705df5d52a9a7bd44b98546c835768f275e04a2812be8d142`。

# GP 接续135 第5节 Lean 核验报告

2026 年 12 月 13 日 · 数学研究空间核验页

**可开始。** 对冻结稿第 5 节“沿树求和”给出了可重建的条件证明。在三角形、叶组分划与树的放置已经给定，且第 1 节顶点势规则与第 2 节边界弦界可用时，Lean 已证明共同仿射延拓、内部弦界和 **T/q − R = ∑δ + ∑Δ ≥ 0**。这一步保留原叶势，得到 T≥qR。未得到一般点集上的 S(X)≥qM(X)。

建议先看 `GP135/Tree.lean` 的 `section5_boundary`，再看 `GP135/Geometry.lean` 的 `BoundaryChord` 和 `GP135/Rules.lean` 的 `Rules`。表中所列证明和检查均可通过 `replay.sh` 复核。

## 本轮实际验证

| 操作 | 结果 | 核验依据 |
|---|---|---|
| 固定输入与工具链 | 通过 | 两份源文与 16 项交接文件校验一致。官方 Lean 二进制提交、Linux 压缩包摘要、mathlib HEAD、新旧锁及每个依赖的实际检出均已核对。 |
| 新主库 | 退出 0 | `records/main-build.log`，逐文件 `main-source-*.log`，`main-types-axioms.log`，`main-deps.log`。 |
| 空项目目录重建 | 退出 0 | `records/clean-before.log`、`clean-build.log` 显示仅复用依赖，Geometry、Rules、Tree、Witness 和入口重新编译。四份源码逐一复查，声明类型、公理输出及两份依赖表与主库一致。 |
| 旧工程 | 退出 0 | `records/old-replay.log` 为本轮运行原脚本的记录。另有两份 `old-source-*.log`、`old-types-axioms.log`、`old-deps.log`。两条旧分析引理复现，未引入新项目。 |
| 官方缓存 | 退出 1 | `records/bootstrap/cache.log` 记录 2,063 项下载失败。Mathlib.Init 样本和标准权限复试均报 `curl: (56) CONNECT tunnel failed, response 403`，退出 56。改为从锁定源码构建成功，未更换提交或关闭网络校验。 |

**公理与可信范围。** 对全部 37 条新定理及 2 条旧对外定理运行了 `#check` 与 `#print axioms`。每条传递公理集合均为 `propext`（命题外延）、`Classical.choice`（经典选择）、`Quot.sound`（商类型相容性）。逐文件复查用 `--trust=0 -DwarningAsError=true`。最终 Lean 证明源码中无 `sorry`、`admit`、`sorryAx`、自定义未证公理、外部判定器或原生计算断言。算术和有限分情况等战术生成的证明项交给 Lean 检查。脚本只负责重建、比对和导出结果。

**传递依赖。** 新项目审计导入 3,340 个模块（包括 Lean 标准环境）。附表 `records/gp135-constants.tsv` 逐列列出 14 条关键声明的证明依赖，合计 16,592 个不同常量，来自 716 个模块。其中 `Tree.section5_boundary` 一列有 16,432 个常量，含它本身。新库的导入列表和证明依赖表均没有旧项目。旧工程另列 3,331 个导入模块，两个旧声明合计 22,604 个常量。

**调试记录。** 初次完整构建中，三叶实例的第三个索引需显式归一为 `(2 : Fin 3)`。首次公理输出脚本曾因 Lean 4.19 不识别显示选项 `pp.width` 退出 1。修正后，以同一套最终证明和检查文件重跑。上表采用最终验收结果。

## 冻结输入和复现范围

核验对象为 r6.29x 接续135《平面 Steiner 比值与取等点集》。下文行号从冻结 Markdown 第一行起算，含前言、空行和 LaTeX 围栏。输入均只读。

| 输入 | 本轮核对 |
|---|---|
| GP 研究档案 中的接续135 | 28,415 字节，SHA-256 `07142040b2576914690eb324716cbcd1669e984d7a3389c6abc1b227af84974d`。取得完整 UTF-8 源文，独立重算一致。 |
| 核验页 中 2026-11-26 工程交接 | 24,466 字节，SHA-256 `acd8a1f06c6753c817a8f40d1a59ead062e3a9313526b8102329cee74b069ee7`。JSON 的 16 项逐文件核对长度和摘要，实际读取三份 Lean 源码、配置、锁、重放脚本及说明。 |
| 旧 ZIP | 交接记录为原版 0，24,448 字节，SHA-256 `d1e1ea979d6801b2c46c05c0cac8ff387fb0bd7d60401691bb6f5d72c98e79e7`。本轮未独立取得该 ZIP 字节。重放使用已校验的源文件副本。 |

两条精确 reference 可在 `inputs.json` 找到。历史日志只参加交接完整性校验。本轮证据记录在 `records/`。旧项目源码保留在 `legacy/`，主库入口只导入 GP135 下的证明。未执行九点或更高点数枚举。

## 纸面命题与 Lean 声明

以下省略命名空间 `GP135.`。完整类型和公理输出在 `records/main-types-axioms.log`。所有数均为精确实数或自然数。

| 原稿位置 | Lean 对应 | 实际内容 |
|---|---|---|
| 第 44–53 行与第 224 行 | `Plane`、`Tri`、`q`、`q_pos`、`triangle_exists` | 平面是 `EuclideanSpace ℝ (Fin 2)`，三角形是一组 `AffineBasis (Fin 3) ℝ Plane`，即三个仿射独立且张成平面的顶点。常量固定为 √3/2。 |
| 第 88、224 行 | `edge`、`OnSide`、`Inside`、`side_inside` | 边上点要求两个不同顶点和参数 t∈[0,1]。闭三角形用三个重心坐标均非负定义。用 mathlib 仿射基坐标和为一与点重构恒等式。 |
| 第 88、224 行 | `extend`、`extend_apply`、`extend_vertex`、`extend_edge` | 用同一组坐标仿射映射构造每个势，证明在顶点一致、边上恰为 (1−t)aᵢ+taⱼ。没有给不同组任选延拓。 |
| 第 91–92、224 行 | `Rules`、`Rules.biUnion`、`extend_rules`、`extend_biUnion` | 顶点处输入五条规则。闭三角形上的空组、符号、全集、互补、二元不交并规则由非负加权得到。对有限指标集归纳推出任意有限不交并。 |
| 第 110–144、224 行 | `BoundaryChord`、`onSide_of_zero`、`normalize_side`、`parallel_chord`、`affine_chord`、`interior_chord` | 仅输入边上两点的双侧绝对值估计，给出任意两平面点的相同界，因而覆盖内部杆与末杆。 |
| 第 97、224 行 | `Tree`、`Tree.labels`、`Tree.Separated`、`Tree.Partition`、`Tree.occurrences_labels`、`Tree.exactly_once` | 叶带非空标签组，分支的孩子由 Fin (n+1) 编号，同胞下游组两两不交，根下游为全集。每个标签在叶组中恰出现一次。 |
| 第 97–99、224–229 行 | `Tree.Placed`、`Tree.point_inside`、`Tree.length`、`Tree.leafSum`、`Tree.R`、`Tree.leaf_interpolation` | 叶在三边，分叉点在闭三角形。长度按父子之间的欧氏距离递归相加，叶势逐片相加。任意原图势只要在三边按给定值插值，叶端和就等于延拓的叶端和。 |
| 第 224–229 行 | `Tree.edge_balance`、`Tree.node_balance`、`Tree.delta_nonneg`、`Tree.Delta_nonneg`、`Tree.edgeSum_nonneg`、`Tree.nodeSum_nonneg` | 两个抵消恒等式对任意势成立。边项非负用弦界，内点项非负用有限不交并超可加。两类总和分别非负。 |
| 第 224–229 行 | `Tree.section5`、`Tree.contact_bound`、`Tree.section5_boundary` | 对满足条件的树给出差额恒等式、两步不等式和 T≥qR。最后一条使用原图叶端势。 |
| 本轮非空检查 | `Witness.star_valid`、`test_rules`、`test_chord`、`star_R`、`nonvacuous`（均在 Witness 内） | 对每个非退化三角形构造一棵有三个单标签叶、重心为根的树，并为它构造 H>0、R>0 的顶点数据。只检验接口的可满足性。 |

### 实际输入逐项核对

1. **标签与三角形。** L 是任意有限类型，带可判定相等。组是 `Finset L`，全集为 `univ`。顶点索引为 Fin 3，独立于 L。三角形的位置和树的放置是局部定理的输入。仍需把第 5 节前半部给出的三个支撑点、每片叶的所属边和所有树内点放入该接口。
2. **第 1 节顶点势。** 输入一个实数 H 和一张表 a(B,i)。`hv` 只在三个顶点分别要求 p∅=0，pB≤0，pX=−H，pB+p(X∖B)=−H，以及 A∩B=∅ 时 pA+pB≤p(A∪B)。原稿第 82–95 行的分层积分尚未构造成该表。内点规则、任意元不交并规则都在工程内推导。
3. **第 2 节边界弦界。** `hc` 对每组 B、每对顶点索引 i≠j 和 k≠l、每个 t,u∈[0,1] 要求 q·|interp(B,i,j,t)−interp(B,k,l,u)| ≤ dist(edge(i,j,t),edge(k,l,u))。它不量化内部点。还需证明三条边都是原支撑图的真实取等边，并从超度量和势定义证明原稿第 2 节。计数临时补边不能直接代入。
4. **叶端原势。** `section5_boundary` 另接收 g(B,x) 和 `hg`，后者是第 88 行对三条边的线性插值定义。g 在其余位置没有约束。可取 g 为工程构造的延拓，`extend_edge` 直接给出该条件。`section5` 无需 g。
5. **树。** `hp` 只给叶组分划，`hx` 只给位置。树按归纳类型生成，没有环或无穷支，重合位置按不同出现次数计算。未要求正杆、120° 平衡、三价或最短性。局部求和只需较少前提，特别允许零长杆。没有将任意网络预先宣称为这种树。

### 从边界弦到内部杆

对不同的 x、y，令 dᵢ 为两点第 i 个重心坐标之差，uᵢ=max(dᵢ,0)，vᵢ=max(−dᵢ,0)。因为 ∑dᵢ=0，u 和 v 总量同为 s。若 s=0，则两组全零，点重构将给出 x=y。两组各至少有一个零分量，除以正数 s 后各给出一个边上点 P、Q。逐个检查缺失坐标，确实是两顶点间的闭线段。重构得 x−y=s(P−Q)。

原稿把同一条直线延至边界。本模块使用一条平行弦。仿射势之差只由位移的线性像决定，故势差和距离都按 s 倍缩放。x=y 的情形单独处理。这里没有证明第 6 节所用的某条指定中线或指定对边的取等位置。

### 根项、符号与原式

记 Uᵥ 为子树下游标签并，xᵥ 为位置，p 为共同延拓。对每条父子边 e=(v,w) 定义

- Gₑ = p(U_w, x_w) − p(U_w, x_v)。
- δₑ = dist(x_v, x_w)/q − Gₑ。
- 对每个分叉点（含分叉根）定义 Δᵥ = p(U_v, x_v) − ∑w p(U_w, x_v)，求和遍历其孩子。

第一条树归纳给出 T/q − ∑Gₑ = ∑δₑ。第二条给出 ∑Gₑ − (叶势和 − 根势) = ∑Δᵥ。这里没有关于势的前提。分划给 U根=X，全集势给 p(X,x根)=−H，故括号恰为 R。对原图势 g 只在叶端换值。于是

**T/q − R = ∑δₑ + ∑Δᵥ ≥ 0，且 T/q ≥ ∑Gₑ ≥ R。**

δ 的符号由有向差不超过绝对值、双侧弦界与 q>0 给出。Δ 的符号直接来自不交并超可加。树只有一片叶时无分叉，两个空和均为零，分划强制该叶携全集。多分叉或重合叶不改变抵消。

### 非空检查的限度

在三角形的两个不同顶点间选出一个不同的笛卡尔分量 k，令 i、j 分别为该分量的高、低顶点。取 K=1+∑ᵥ|xᵥ,k|，H=2K。组含 i 时加 xₖ−K，含 j 时加 −xₖ−K，其余贡献零。用坐标投影的距离界和 q≤1 验证边界弦界。三叶各带自身标签时，R=xᵢ,k−xⱼ,k>0。这个实例满足所需抽象规则，但未声称它来自某个真实超度量的分层积分。

## 通往一般 GP 的依赖清单

“输入”表示本模块的显式假设或数据。“待证”表示本轮没有对应的 Lean 证明。§5 的末段可独立使用，尚不能从任意给定 X 构造全部输入。

| 底本环节 | 状态与需要补齐的内容 |
|---|---|
| 原题点集 X，第 44–53 行 | 已使用真实平面、有限标签。仍须定义任意 `X : Finset Plane`、2≤X.card，或与之等价的有限类型及单射位置，并处理两种表述的转换。当前 L 无真实位置单射要求。 |
| 欧氏 MST 长 M(X) | 待定义完整图上生成树的边集、连通性、无环性、距离和、最小值存在，证明与递归树计长一致。局部的 `Tree.length` 没有最小化。 |
| S(X) | 待定义 `sInf {r : ℝ \| ∃ Y : Finset Plane, X ⊆ Y ∧ M Y = r}`。证明候选集合非空（Y=X）、下有界（长度非负），使用下确界序性质。无须先假设存在 Steiner 最短树。 |
| λ、阈值层、H，第 68–80、103 行 | 待定义路径瓶颈最小值，证超度量、实际间距下界、各层分划和有限和。通过 MST 跨割换边证明路径瓶颈，数长于 h 的边，积分得 H=M(X)。H 在当前定理里只作共同参数。 |
| p 与规则，第 82–95、105 行 | 输入顶点规则。仍须从各类的 0、½、1 收费推出这些规则，处理固定标签下删坐标的部分放置，证在真正终端处 p_{单标签 i}(xᵢ)=0。它不表示单标签势在所有位置都为零。 |
| 支撑图与弦，第 107–146 行 | 输入三边弦界。待证图的平面性、顶点差界、顶点至边的两种高度情形、开边到开边的滑动归约、重合端点以及 k≤2 的基础情形。 |
| 任意网络到试探树，第 148–171 行 | 待证细分、删环、剪枝、拉直、零杆分解保持所需接点且不增长度，有限树形、各分划与部分放置的紧性，最少 k、依次极值 D/T/A、切分、正杆和避图。 |
| 平行重绘，第 172–202 行 | 待证内点平衡、单行相容及重绘，滑点至多一个，小移后取等边的判别，两次连通性及 E≥2m−3。旧分析引理不能代替这些步骤。 |
| 凸包和面，第 203–222 行 | 待证严格内点、去叶树所处的面及其边界游走、补边计数、桥的双计、Euler 公式应用、排除额外支撑点，导出 w=3、g=0、m=3。再给出仿射基、三边为原图边、树定根与 `Partition`、`Placed` 的转换。 |
| 三角形求和，第 224–229 行 | 在列明的接口下给出 Lean 证明。由此排除所有网络违例还需要上面从假设违例到三角形树的归约。 |
| 网络与下确界的桥 | 一般下界只需对每个有限超集 Y 取一棵实际 MST，使 X 的终端成为合法接点（可为内部点），从全局接点不等式得到 M(Y)≥qM(X)，再取下确界。若另用网络最优值，反向还要把任意有限连通网络转为包含 X 的有限顶点集，合并重合位置并用生成树长度不增证明另一方向。两条桥均待证。 |
| 第 231 行以后 | 本轮未处理满树取等、末杆、最远切口、子集各自的 MST、同一棵 MST 的配对与逆向实现，也未处理偶数点强化。 |

### 旧工程的逻辑边界

`GPProofAudit.active_tree_distribution` 以有限指标、实完备内积空间、各函数及上界在一点的 Fréchet 导数、该点比较和邻域中有指标达到或低于上界为前提，得到活跃梯度的同一有限凸组合。`GPProofAudit.quadratic_secondary_maximum_rules_out_common_slope` 另有实线上的凸性、下包络局部条件及正二次项的次级极大条件，调用前一条排除共同斜率。旧命题本身没有实例化欧氏 MST 或 Steiner 网络。新稿第 4 节的支撑位移、滑动和图边数推论仍需单独形式化。新模块没有导入旧工程。

### 下一步

先固定 `X : Finset Plane`、路径瓶颈和有限阈值和，把 `H=M(X)`、各真实终端的单标签势为零以及 `Rules` 作为同一套定义的三个验收点。随后将第 2 节精确接入 `BoundaryChord`，并给全局接点界到 S 的下确界桥单独写出类型。这些步骤完成后，§3–5 的一般网络归约仍是独立证明义务。

## 构建与复核办法

工具链为 Lean 4.19.0，Git 提交 `6caaee842e9495688c1567e78c0e68dbb96942aa`，Lake 5.0.0-6caaee8。mathlib 定位到 [v4.19.0 的提交](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) `c44e0c8ee63ca166450922a373c7409c5d26b00b`。新旧锁的 9 个包记录完全一致，根项目名分别为 `gp135` 和 `gp_proof_audit`。具体版本与实际检出结果见 `lake-manifest.json` 和 `records/main-versions.log`。

### 在解压目录重建

需要 Linux、Bash、Git、Python 3.9 以上、tar、zstd、curl 和 Lean 工具链。下例复现本轮的 Linux x86_64 官方发行包。若已经能运行固定版本的 lean 和 lake，可从版本核对一步开始。源码和锁文件齐备即可构建，压缩包没有包含依赖仓库、官方工具链或编译产物。

```bash
set -euo pipefail
mkdir -p .tools
curl -fsSL https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst -o .tools/lean.tar.zst
echo '6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe  .tools/lean.tar.zst' | sha256sum -c -
tar --use-compress-program=zstd -xf .tools/lean.tar.zst -C .tools
export PATH="$PWD/.tools/lean-4.19.0-linux/bin:$PATH"
export XDG_CACHE_HOME="$PWD/.tools/cache"
export LEAN_NUM_THREADS=4
export MATHLIB_NO_CACHE_ON_UPDATE=1
lean --githash
lake --version
lake build
bash replay.sh all
```

从交付的锁文件解析依赖时保留原文件。首次取得工具链及源码需要访问上述 Lean 发布页、锁文件列出的 GitHub 官方仓库及其构建依赖。本轮生成新锁时在独立项目中先用 `git ls-remote` 核对标签，再执行以下命令。以下是创建过程，已解压锁定工程无需重新生成锁。

```bash
git clone --branch v4.19.0 --depth 1 https://github.com/leanprover-community/mathlib4.git .lake/packages/mathlib
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get Mathlib.Analysis.InnerProductSpace.PiL2 Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional Mathlib.Tactic.FinCases Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Tactic.NormNum
```

最后一行是可选的缓存尝试，本机实际退出 1。首次 `lake build GP135.Geometry` 从源码完成所需依赖构建。后续明确列入直接导入的 `Mathlib.Algebra.BigOperators.Field` 也在原有传递依赖中。依赖构建记录为 `records/bootstrap/initial.log`。

### 本轮实际命令与日志

为隔离证据，本轮分别运行了以下三个模式。每个模式调用 `audit/check_lock.py`，核对工具链、两个清单、各 Git HEAD、远端地址及受跟踪文件差异。每次运行新建 `runs/` 下的随机子目录。`all` 依次执行三种模式，另比较主构建和干净重建的导入列表与常量依赖表。

```bash
bash replay.sh main
LEAN_NUM_THREADS=2 bash replay.sh clean
LEAN_NUM_THREADS=3 bash replay.sh old
```

- 主构建复用此前已编译的本地模块，执行 `lake build`。干净重建用 mktemp 建立空目录，仅复制源码、配置、锁和审计文件，链接同一份已锁定的 `.lake/packages`，检查不存在 `.lake/build`，随后重新构建整个本地库。依赖库复用，未重复全量下载或编译 mathlib。
- 两次均逐文件运行 `lake env lean --trust=0 -DwarningAsError=true GP135/文件名.lean`，再用相同参数运行 `audit/Check.lean` 与 `audit/Dependencies.lean`。前者检查声明类型并执行 `#print axioms`，后者读取已检查环境，列出传递引用。审计脚本不参与任何定理的证明。
- 旧项目在独立空目录中执行原封不动的 `bash -x replay.sh`，其中有版本断言、`lake build` 和导入后公理检查。再单独检查两份旧证明源、`OldCheck.lean` 和 `OldDependencies.lean`。重放后逐个比较输入文件。
- 每个子步骤的命令、工作目录、UTC 时间和返回值见 `records/*.log`，相应的 `.exit` 提供机器可读退出码。`records/bootstrap/` 保存环境安装与输入核查证据。可从独立下载的两个 Markdown 重算输入摘要，把它们按 `inputs.json` 文件名放在一个空的工作目录，再在该目录运行 `python3 /解压目录/audit/verify_inputs.py`。这一步只为复验输入，不是编译前提。
- `records/gp135-imports.txt` 和 `records/gp1126-imports.txt` 是各工程被审计时的完整导入模块名。`*-constants.tsv` 每行是一个来源模块和常量，每列对应一个列头所标声明。1 表示该声明的传递依赖包含此常量。收集采用 Lean 4.19 的 `Lean.CollectAxioms.collect`，沿已检查常量的类型、值、构造子等访问，保留根声明本身。它反映证明项的引用，战术和编译工具的运行依赖还应结合模块清单与包锁查看。
