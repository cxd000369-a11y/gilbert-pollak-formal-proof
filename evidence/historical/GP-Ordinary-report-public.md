> **历史材料。** 完整形式化报告的公开副本。请按文首说明区分原包和公开工程。
>
> 本公开副本隐去内部链接或文件标识，原文所指路径和状态均属当时的档案。公开版路径见相应目录说明。
>
> 整理前文本的 SHA-256 为 `d0ec937020e43bc5c1a4beec9768710ff2a1f14396657efd55c2a8bc3a3a7d1d`。

# 一般 GP 不等式的完整 Lean 形式化

2026 年 12 月 13 日。**一般下界通过**。对实际二维实欧氏平面中任意至少包含两个不同点的有限集合 X，有 S(X) ≥ (√3 / 2) M(X)。M 是完全图无向生成树的距离和最小值，S 是所有包含 X 的有限超集的 M 值的下确界。

```lean
import GP
#check GP.gilbert_pollak
-- (X : Finset (EuclideanSpace ℝ (Fin 2))) (hX : 2 ≤ X.card) :
-- GP.S X ≥ Real.sqrt 3 / 2 * GP.M X
#print axioms GP.gilbert_pollak
```

## 复核入口

1. 先读 `GP/Problem.lean`。该文件只导入 mathlib，独立写出 `OrdinaryGilbertPollak`。它以 `SimpleGraph.IsTree` 和 `G.edgeFinset` 表示标准无向树及其全部边，同时要求最小值可取，候选非空且下有界。`GP.lean` 第 70 行 `GP.gilbert_pollak_library` 证明此命题。
2. 常规引用用 `GP.lean` 第 28 行 `GP.gilbert_pollak`。第 58 行 `GP.gilbert_pollak_standard` 不在定理类型中使用内部的 M、S 或自定义树谓词。三者均无其它数学假设。`GP.plane_distance` 展开坐标距离。
3. `Guide.html` 是纯离线证明索引。在浏览器中打开解压后的文件，用查找功能定位定理，展开标题可查看公理与直接引用。该文件不使用脚本或网络。完整源码是 `GP.lean`、`GP/`、`GP135.lean` 和 `GP135/`。
4. `docs/PROOF.md` 逐项对照 A 至 H 和纸面各节。`docs/CHANGES.md` 单列版本差别和改证。`docs/AUDIT.md` 说明内核重放、命令与表格口径。`evidence/logs/status.tsv` 记录实际命令、起止时间和退出码。

## 版本与命令

本次运行使用 Linux x86_64，Lean 4.19.0，Lake 5.0.0，mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。全部 9 个依赖固定在 `lake-manifest.json`。只需看证明时，可在有相应 Lean 工具链、Git 和官方依赖的环境从解压目录执行下列命令。

```bash
sha256sum -c SHA256SUMS
lake build
lake env lean --trust=0 -DwarningAsError=true audit/Statement.lean
lake env lean --trust=0 -DwarningAsError=true audit/Guard.lean
```

完整验收使用 Bash、Git、Python 3.10 或更高版本与 Lean。Python 程序只用标准库。运行目录必须可写并允许目录符号链接。首次缺少依赖时 Lake 需要能获取固定的官方仓库或已备好的同版本工作树。可在已配置工具链后运行 `lake exe cache get` 获取 mathlib 官方缓存。保留现有依赖锁。

```bash
export LEAN_NUM_THREADS=3 GP_CHECK_JOBS=3
bash replay.sh all
```

- `build` 模式核对输入、执行 `lake build`、检查工具链、实际工作树、题面与非空性。
- `clean` 模式继续在新的子目录中只连接上游 `.lake/packages`，构建前确认不存在本工程的 `.lake/build` 和本地编译文件。重建、重查题面并比较两份源码与产物摘要。
- `all` 模式继续用干净目录逐文件检查 73 份 Lean 源码，打印 700 条具名源码定理的类型与公理，执行三种内核重放，导出依赖并按直接边独立重算闭包。结果进入新建的 `runs/all.XXXXXXXX`，保留包内历史日志。内存较少时可把两个并行度都设成 1。

若从空间的 Markdown 源码交接恢复，按每项 `path` 写回 `utf8` 的原字节并核对 `byte_size` 与 `sha256`。在空目录中恢复后执行 `bash replay.sh all`。完整历史证据、离线索引和 `SHA256SUMS` 随正式 ZIP 提供。明文交接保留重新生成这些检查所需的全部源码、配置、脚本和冻结输入。

## 验收范围

两次 `lake build` 均退出 0，73 对本地 `.olean` 的 SHA-256 在本次运行中逐项相同。普通主定理、标准图版本和仅用 mathlib 写题面的版本均只依赖 `propext`、`Classical.choice`、`Quot.sound`。三者联合闭包在空环境中重放 27,533 个声明。全部本地逻辑声明及其依赖的空环境重放覆盖 34,149 个声明。详见验收记录。

本次以 Lean 4.19.0 标准内核及明确列出的基础公理为信任基础。附加重放仍使用同一内核。没有依赖未证的势规则、弦界、极值归约、H=M、接点不等式或 Steiner 最短网络存在性。未处理取等分类和偶数点加强。纸面证明中的若干步骤使用了另证，逐项变化见 `docs/CHANGES.md`。这份工程不作外部同行评审、优先权或发表结论。

# 交付文件与复核顺序

建议先看下方独立题面，再查原问题与各证明步骤的对应，最后查看逐条构建记录。核验对象以本表的正式 ZIP 为准。明文交接包含全部源文件、固定输入和复现所需的配置脚本。六个检查点单独保存。下载时若空间自动给文件名添加后缀，可按下表的字节数和摘要识别文件。

| 文件 | 字节 | SHA-256 |
| --- | ---: | --- |
| `GP-Ordinary-Lean-20261213.zip` | 4,559,568 | `43d09ec04fa0655e890c2c0a2474833c9255120eed7d452d98b69dab04e6e428` |
| `GP-Ordinary-source.md` | 825,510 | `dcd3b2553b266b6380e788ea6d78db1c189a4018aeb44422b7379574c876782d` |
| `GP-Ordinary-checkpoints.zip` | 961,618 | `ced69fbbbe6780c0f90c2757e56cd17ef1a8cbf91bf6a6f9649bcb3e00c2bcfb` |


## 独立题面全文

以下取自 `GP/Problem.lean`。其中的 `IsLeast`、集合非空性和下有界性都位于结论中。

```lean
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
## Independent statement

This file imports only mathlib. All objects used in the proposition are
spelled out here, including the length of an unordered edge. The minimum
must be attained for every finite superset, and the set of candidate
lengths for the second infimum must be nonempty and bounded below.
-/
open scoped Classical

def OrdinaryGilbertPollak : Prop :=
  ∀ X : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ X.card →
    let lengths (Y : Finset (EuclideanSpace ℝ (Fin 2))) : Set ℝ :=
      {r | ∃ G : SimpleGraph ↥Y, G.IsTree ∧
        (∑ e ∈ G.edgeFinset, Sym2.lift
          ⟨fun i j : Y => dist i.val j.val, fun _ _ => dist_comm _ _⟩ e) = r}
    let m (Y : Finset (EuclideanSpace ℝ (Fin 2))) := sInf (lengths Y)
    let costs := {r : ℝ | ∃ Y : Finset (EuclideanSpace ℝ (Fin 2)), X ⊆ Y ∧ m Y = r}
    (∀ Y, X ⊆ Y → IsLeast (lengths Y) (m Y)) ∧
    costs.Nonempty ∧ BddBelow costs ∧
    sInf costs ≥ (Real.sqrt 3 / 2) * m X
```


## 正式构建与空环境重放的记录

下列输出来自本次干净重建。每一步的命令、时间、原始输出及退出码可在 ZIP 内检查。

```text
cwd=/workspace/work/full/runs/all.Rbvu49nJ/clean
start=2026-12-13T05:42:31Z
$ lake env lean --trust=0 -DwarningAsError=true -s 131072 --run audit/Replay.lean everything /workspace/work/full/runs/all.Rbvu49nJ/clean-everything.txt 
inspecting 3603 imported modules
replaying 34149 declarations, base imports = 0, trustLevel = 0
allowed axiom propext
allowed axiom Classical.choice
allowed axiom Quot.sound
checked kernel submissions 33130
GP.gilbert_pollak: 26739 dependencies (inclusive), axioms #[propext, Quot.sound, Classical.choice]
GP.gilbert_pollak_standard: 27521 dependencies (inclusive), axioms #[propext, Quot.sound, Classical.choice]
GP.gilbert_pollak_library: 27530 dependencies (inclusive), axioms #[propext, Quot.sound, Classical.choice]
kernel replay complete

end=2026-12-13T05:44:04Z
exit_code=0
```


## 交付副本复测

把本次交付 ZIP 解压到新目录，原始内容无本地构建产物。先核对清单中的 163 个文件和记录的 20 条命令，再仅连接固定的上游依赖并运行 `bash replay.sh build`。构建、版本核对、题面打印、非空性与正性检查均退出 0。与本轮工作目录相比，73 对本地 `.olean` 的 SHA-256 逐项相同。构建后重查交付清单仍全部通过。另将明文交接中的 99 个文件写入另一空目录，每项都与 ZIP 中原字节相同，输入检查退出 0。

离线存档检查脚本的初版只数了最后校验之前的 19 步。交付版同时核对校验本身，共 20 步。该修正只涉及复算脚本和说明，原始记录与证明保持原样。

此次复测的补充日志在页面所附 `GP-Ordinary-audit.md` 末尾。原始全量重放在正式包 `evidence/`，每一项的原始退出码随包保存。本次复测与原始全量重放使用同一套 Lean 与固定上游依赖，未向网络请求新的库版本。历史快照独立保存，不作为主定理的证明前提。


# 一般 GP 的证明路线与 Lean 对照

本次的结论是平面有限点集的一般下界。接续 135 的第 1 至 5 节给出主线，接续 178 按引理展开。本文件采用 178 的编号。两个原始文本分别保存在 `frozen/135.md` 和 `frozen/178.md`，均未改写。实现上的改证及与纸面表述的差别集中列在 `CHANGES.md`。

## 先核对命题

`GP/Problem.lean` 仅导入 mathlib 的欧氏空间与无环图模块。独立命题 `OrdinaryGilbertPollak` 在同一处写明全部量词、每条无向边的权、树长集合、各集的最小值及所有有限超集的下确界。证明是 `GP.lean` 末尾的 `GP.gilbert_pollak_library`。以下是便于直接引用的简写。

```lean
theorem GP.gilbert_pollak (X : Finset (EuclideanSpace ℝ (Fin 2))) (hX : 2 ≤ X.card) :
    GP.S X ≥ (Real.sqrt 3 / 2) * GP.M X
```

- 点是二维实欧氏空间中的真实元素。`Finset` 消除重复，条件 `2 ≤ X.card` 要求至少两个不同点。`GP.plane_distance` 把 `dist` 展开为两个坐标差的平方和的平方根。
- 在独立命题中，`G : SimpleGraph ↥Y` 的顶点恰是 Y 的点。该类型上的所有简单图天然是完全图的子图。`G.IsTree` 要求连通且无环。`G.edgeFinset` 是无向边的有限集。`Sym2.lift` 用 `dist_comm` 证明每条边取哪个方向都给同一个长度。
- `lengths Y` 汇集这些树的全部实数长度。`m Y` 先写作 `sInf (lengths Y)`，并对每个包含 X 的有限 Y 证明 `IsLeast (lengths Y) (m Y)`。取 Y=X 即得到原点集的最小值。标准图与内部树表示之间有整个长度集合的等式。
- `costs` 只要求 `X ⊆ Y`，其中 Y 遍历全部有限平面点集，允许 Y=X。其非空性、下有界性和下确界不等式都是结论。未引入网络的顶点上限、一般位置、树唯一性或最短 Steiner 网络存在性。
- `audit/Guard.lean` 在主工程下游检查字面类型、正性及两点情形。用任意有限超集的树长至少是这两个点的距离、原集单边树达到该距离，得到二点时 M=S=点间距离。原点和第一个坐标单位向量给出 M=S=1 的实例。这些检验没有反向参与 GP 证明。

## 导航与读法

除显式 `GP135.`、`OrdinaryGilbertPollak` 和 mathlib 名称，下文声明均在 `GP` 命名空间。`Trial.` 指 `GP.Trial.`。文件名省略 `GP/` 和 `.lean`。可在 `evidence/index.tsv` 按名称查行号，在 `evidence/logs/clean-axioms.log` 查公开定理类型。私有引理的同文件检查在 `clean-source.log`。`tables/constants.tsv` 每个根定理各有一列，用 1 表示实际在传递闭包内。根本身计入。`tables/routes.tsv` 为每个根到所用本地声明各给一条最短依赖路径。

| 阶段 | 135 与 178 对应 | 主要落点 |
| --- | --- | --- |
| A | 首页定义、1.1 | `M_isLeast`、`Standard.lengths_eq`、`Standard.M_isLeast` |
| B | §1 真实点集、1.1 | `geoUltra_tree_path`、`geoUltra_threshold`、`geoUltra_H_eq_M` |
| C | §1 逐类费用、1.2 | `Ultra.p_singleton`、`Ultra.p_rules`、`Ultra.fees` |
| D | §2、2.1 至 2.4 | `planar`、`chord`、`triangle_chord`、`Trial.Best.many` |
| E | §3、3.1 至 3.5 | `geometric_tree`、`Trial.exists_best`、`Trial.Best.full_balanced`、`Trial.Best.avoid_open` |
| F | §4、4.1 至 4.7 | `Trial.Balanced.compatible`、`Trial.TopD.slope`、`Trial.Ready.constant`、`Trial.Best.motion_balanced` |
| G | §5、5.1 至 5.7 | `Drawing.hull_count`、`Drawing.tight_triangle`、`Trial.Valid.as_tree`、`GP135.Tree.section5_boundary` |
| H | §1 末、5.4 末 | `network`、`terminal_trial`、`finite_superset`、`gilbert_pollak` |

## A　生成树与真实最小值

`MSTTree` 中 `MST.Adj` 接受边的任一方向。`MST.Reach` 是一步一步的可达性。`MSTGraph` 的 `MST.Spanning X E` 要求储存的端点全在 X 内，X 上任意两个顶点相通，且每条储存边被删后其两端不通。`MST.Spanning.simple` 同时排除环和反向复计。`GTree` 从单点开始，每次只把一个新点接到旧树。`GTree.spanning`、`MST.Spanning.rooted` 说明两种表示可互换。`MST.extract`、`MST.orient` 从任意有限连通图取树并将边一一对应到原边集。

`MSTMinimum` 对 X×X 的幂集筛出全部生成树，取它们的真实距离和的有限最小值。譬如 `M_attained` 返回一棵实现者，`M_le` 给出与任意生成树的比较。空集的内部默认值为 0，主定理及其所有超集均非空。`Standard` 中 `graph_edges` 将一次储存的边双射到 mathlib 的无向边集，`graph_length` 保持和，`graph_isTree` 得标准树。反过来 `represent` 先由标准树取出内部树，利用边数相同证明恢复了全部原边。`lengths_eq` 在取极值前就等同两边的候选长度集。

## B　路径瓶颈、阈值并列和独立的 H

1. `MSTPath` 的 `MST.Route E x y V w` 是简单路径。空路的最大权为 0，加边时新起点不在尾路的整个顶点集 V 中，最大权取旧值与新边权的最大值。`MST.simple_of_reach` 用后缀去环。路径最大值属于含 0 的有限权集合，故 `MST.bottleneck` 是可取的最小值。`geoUltra_isLeast` 把顶点限制为 X 上真实点。`geoUltra` 同时证明对角零、异点正、对称和强三角不等式。
2. `MSTExchange` 的 `MST.Spanning.cut` 在删边后跨割换入新边，用连通网络抽树比较长度。`MST.Route.mst_max` 对任意最优树上的每条简单路径给出最大值。`MST.Spanning.threshold` 证明 λ≤h 当且仅当在 `MST.thin E h` 中相通，h≥0。过滤保留所有恰为 h 的边。真实点集版本是 `geoUltra_tree_path` 和 `geoUltra_threshold`。
3. `Ultra.levels` 是全标签距离的有限像并入 0。`Ultra.classes h` 按 λ≤h 形成类，`Ultra.layer h` 为类数减一。`Ultra.gap` 取到下个严格更高临界值的差，最高层取 0。`Ultra.int` 是各层左端值乘高度差的总和，`Ultra.H` 是 `layer` 的这一总和。这些定义不用 M。
4. `MSTCount` 按向树加新叶计数。`geoUltra_count` 给出类数等于树中严格长于 h 的边数加一。`geoUltra_edge` 确认每条树边权均为临界值。`geoUltra_layer` 和 `Ultra.H_eq_sum_of_layer` 交换有限和，以每条边的高度差望远镜求和，得到 `geoUltra_H_eq_M`。多条同长边各付一次。
5. `LayersIntegral` 另证阶梯函数在整个非负半轴上的可积性和积分等式。`Ultra.H_eq_integral` 用非空标签，`Ultra.p_eq_integral` 用所给标签 i。临界区间采用左闭右开，最高层起函数为零。主证明直接使用有限和，不依赖积分记号的解释引理。
6. 对 135 §1 末的额外断言，`TightMST` 的 `tight_iff_mst` 和 `tight_iff_standard` 证明原位置两不同端点的直距等于瓶颈，当且仅当它们的边属于某棵真实 MST。正向在分开这两点的树边中选最长者，先证等长再交换。该结论没有移用到改变坐标后的抽象支撑图。

## C　全标签费用与规则

`Base` 把抽象超度量 `Ultra L`、支撑子集 `s : Finset L`、坐标函数 x 分开。真实标签类型为 `↥X`，真实位置取 `Subtype.val`。`Spaced` 只对 s 中的点检查间距，`Ultra.classes` 始终对 `univ` 取类。

`Fees` 的 `fee C B` 在不交、全含、其余三种情形分别收取 0、1、1/2。`Ultra.charge i B h` 从全类集中删去含 i 的那个类，再把其余费用相加。`Ultra.p` 取该和的阶梯积分的负值。`fee.compl`、`fee.subadd`、`Ultra.charge_compl`、`Ultra.charge_union` 给出类费用与层费用的关系。取负号后，`Ultra.p_rules` 给出空组零、非正、全组 −H、互补相加 −H、不交并超可加。`GP135.Rules.biUnion` 扩到任意有限两两不交族。

`Ultra.p_singleton` 恰为 `u.p i {i} = 0`。这里的点和组使用同一个 i。`Ultra.p_diff` 是两个顶点的势差界。若近端两势不同，`exists_fee_ne` 在合并前找到类费用不同的层，`merged_half` 证明合并后该类一直收半份，`p_sharp` 得到远端的加强估计。`Ultra.fees` 从这些证明构造 `Fees` 所需的每个字段，`Pin.cost_rules` 用同一组非负系数把规则延到边上。主定理只调用这一具体实例。

## D　支撑图与弦界

- **2.1**　`Planar` 中 `Spaced.two_step` 由超度量排除一条紧边经第三点的两段都更短。`noVertex` 排除开边上的支撑点。`nearest_endpoint` 与 `planar` 通过平方距离和四端点比较，说明有共同开段点的两条紧边只有相同或反向的表示。`TightSet.drawing` 得实际平面直线图。
- **2.2**　`ChordVertex` 中 `vertex_chord` 对两端排序，利用 `dist_line_sq` 的平方距离恒等式和 `q_sq`。两下界相等时用顶点差界，近端更小时分近端两势相等或不同，后者调用半份加强估计。乘以 q 后的势差绝对值不超过真实顶点到边上点距离。
- **2.3**　`ChordCore` 中 `chord` 比较任意两个合法 `Pin`。先处理顶点、退化边、重合情形。对两开边点用平面的线性相关性，选取使位移差始终平行原弦的参数直线。沿正反方向同时约束两个参数、两个互补参数和弦向倍数非负。两头各取首次有量为零的位置，归入端点或重合情形。两头行程反向加权得到原点估计。同边与平行无须一般位置假设。`pin_cost_unique`、`graphPot_pin` 给出图上插值唯一性。`graphPot` 在图外的默认值未用作图内弦界。
- **2.4**　`Trim` 中 `Trial.Valid.one_R` 对一组给出 R=0。`two_R` 对两组利用互补，把 R 化为同一组在两点的势差。`few` 用连通网络长度下界与弦界排除至多两组的违例。故 `Trial.Best.many` 给 k≥3。

## E　比较域、极值与树的结构

### 从几何网络到任意试探

`rodUnion F a b` 是按任意有限指标集 F 取并的欧氏闭线段。`Geometric.samples` 选取每杆两端、落在杆上的指定点以及每对相交杆的一个公共点。`segment_tree` 在每根杆内按到一端的距离递归连点，距离沿同一杆相加。`constant_color` 用有限闭覆盖的连通性给出合并后的抽象连通性。`geometric_tree` 再抽取生成树。重复杆按指标计费，合并重复小段至多降低总长。交叉、重叠、零杆和杆内标记都可以出现。

`Attach` 的 `mark_tree` 先给抽象树编号，再为每枚标记补一片同位置的零杆叶。重复位置仍可保有不同组。`Contact` 的 `geometric_contact` 因而对任意这样的几何连通网络给出命题 P。主证明应用于超集 MST 时有现成的抽象树，直接用 `terminal_trial`。`GeometricInf` 的 `GTree.realize` 在反方向实现实际网络。`S_eq_geometric_inf` 对一切非空 X 证明 S 等于这些几何网络长度的下确界，两个方向都不要求下确界取到。

### 极值的比较对象

`Trial.Valid` 只规定有限边的端点、抽象连通、非空标记集、全标签的非空组分划、支撑间距、接点参数合法和位置吻合。允许任意有限多节点。`Trial.D` 是 qR−T，`Trial.A` 对每个接点取 λ²t(1−t) 求和。选定的极值性质由 `Trial.exists_best` 从任一违例推出，最后由 `Trial.Best.impossible` 反驳。

1. `reduce_rods` 固定坐标函数，在仍含标记且长度不增的连通网络中选最少节点，再抽树。`collapse_small` 通过三角不等式消掉无标记低度点。`Irreducible.bound` 以度数和控制节点数。`Trial.Valid.reduce` 对任意记录保 k、R、A 且 T 不增，并给出至多 2k 个节点。
2. `Rename` 与 `Center` 在 D≥0 时证明 T≤qH。平移一枚标记到原点，所有节点在半径 qH 内，必要支撑端点在半径 qH+最大层高内。选边的参数在闭区间 [0,1]，到达端点时两个指定端点暂时都在记录中。分组和费用不变。
3. `Scheme` 在固定 k 后用有限形状编码离散数据。`Scheme.compact_box` 处理坐标和参数的乘积，`closedValid` 核对有效性条件是闭的。`compact_scores` 对紧像取有限并。`compact_winner` 在每一级闭极值集上依次取 D 最大、T 最小、A 最小，最后再取节点数最小。
4. `Trial.compete` 回到所有同 k 记录。正违例若超出 2k，压缩保住费用和 A，极大值持平时总长也相同。D≤0 的记录严格低于正的最大 D。`Trial.exists_best` 用自然数良序选择最少可违例组数。`Trial.Best.tree` 抽树，`Trial.Best.trim` 把端点改记为顶点并删去多余支撑坐标。两次都重证极值。没有丢弃原标签。

### 分割、正杆和平衡

`CutGraph`、`CutBranches` 分割删一杆后的两侧和每个节点的各枝。`Cut.split_total`、`fan_marks`、`fan_total` 分别处理切口长度、标记和总杆长。`Trial.Valid.piece` 为一片的远端标签并 U 在切口补入全标签中的补组。`Trial.piece_R` 用互补算出正好消去一次 H 的费用。`Trial.Valid.payable_biUnion`、`payable_two` 处理式 (6) 的不等式和两堆无原组时的等式。`Trial.Best.piece_bound` 明确要求补组非空且补后标记数仍小于 k，才用最少 k。

`Trial.Best.marks_inj` 排除两标记同位。无标记节点若与另一节点同位，`collapse_coincident` 得长度不增且节点更少的合法网络，违反极值选择。`Irreducible.injOn` 给出树节点互异，故杆长全正。`Trial.Best.no_branch_contact` 排除分枝处遇图。`leaves` 把标记定位在叶上。`Fork` 中 `Trial.Valid.add_node` 对任意两臂插入新节点，重证合法性。`Trial.Best.pair_min` 给两臂局部比较。`star` 用精确范数估计得到三臂平衡、没有第四臂和每个非零线性泛函沿某邻杆严格上升。`Trial.Best.full_balanced` 计得 k−2 个内点。

`Trial.Best.avoid_inner` 和 `avoid_between` 分别处理内点与内杆。末杆遇图时，`Trial.Valid.retarget` 移动一枚标记而维持合法性。`retarget_R` 用弦界控制费用损失，`retarget_T` 计算严格缩短。D 提高与最大值冲突，D 持平与 T 最小冲突。由 `Trial.Best.avoid_open` 排除全部开杆遇图。


## F　平行重绘与两次连通性

记支撑点数为 m，标记数为 k，抽象树内点数为 j。这里用 E 表示支撑图的无向紧边数。它与试探树的杆数 2j+1 是不同的量。`tight_exists` 从每一对不同的紧标签中只取一个方向，得到 `TightSet`。

1. **4.1，式 (7)**　`MotionBalance` 的 `Trial.Balanced.fixed` 用两条不同方向的静止邻杆迫使内点静止。`Motion.peel` 排除有限树中每点都有两个仍未消去邻点的非空残集。`Balanced.flux` 把逐杆横向速度差按端点加总，内点项由平衡相消。`Balanced.image` 用秩与维数把内点矩阵的像识别为一个非零线性泛函的核。`Balanced.compatible` 证明给定叶速度能平行重绘，当且仅当叶端的这一行总和为零。
2. **4.2**　原记录两向小移使 D 的中点等式成立。最大 D 强迫两端持平，然后最小 T 同样强迫两端持平。若仍有纯滑动，A 的两向和会严格减小。`Trial.Best.no_slide` 逐项证明所有滑速为零。结合固定叶的平凡核得 `Best.locked`。含 j 个内点及 s 片滑叶的纯速度空间维数为 2j+s，杆约束空间维数为 2j+1。`Locked.count` 得 s≤1。
3. **4.3，式 (8)**　只动滑叶，`Trial.TopD.stationary` 由双向试探和距离平方恒等式推出末杆单位向量在底边上的投影等于 q 乘势的方向斜率。`TopD.slope` 通过顶点差界给出平行投影绝对值至多 q，正交投影绝对值至少 1/2。`TopD.locked` 用 (7)(8) 在只有 D 极大且至多一滑的情形重建平凡核。`Rank` 中 `Trial.Locked.complete_unique` 和 `unique_slide` 另证有滑叶时给定支撑速度存在唯一的解和滑速。主证明用相同矩阵的单射性和秩界。
4. **4.4**　`Motion.Tangent.small` 证明旧紧边长度平方增加 t²‖Wᵢ−Wⱼ‖²，非边在小时间内仍严格松弛。`Motion.Survives` 明确记录新边恰为旧紧边中 t=0 或端点同速者。`Trial.Valid.small` 核对接点、分划及闭参数。`Motion.Parallel.small` 保持每杆正且同向。`Trial.TopD.mid` 对正负小移应用同一个最大值。`Trial.Ready.small` 得到新记录的 `Ready`、紧边存活条件及 D 持平。
5. **4.5 至 4.6**　`Ready` 只有有效性、正杆满树、必要支撑、标记位置单射、D 极大和纯速度核平凡。`Locked.acted` 用同向关系和固定底边把新核拉回旧核。没有继承 T、A、节点数的最小性或避图。`Ready.neighbor` 用孤点可随唯一标记向内缩短排除孤点。`same_rate_neighbor` 在小移后找相邻点，再用存活条件拉回同速邻点。第一次连通性 `Ready.connected` 假设存在紧边上常值的非恒定二着色，对两色各给一个独立旋转系数。底边固定行数与滑动变量抵消，秩不足以消去两个系数，但同速邻点又使每个系数为零，矛盾。
6. **4.7，式 (11)**　`Ready.constant` 对任意允许的速度，在非零小移后的记录上再调用 `connected`。新边只能连接原来同速的点，因此全部支撑点同速。`Ready.edge_lower` 分两种情况。无滑叶时固定一点消去平移，并计入一条相容条件。有滑叶时固定底边两端，同时去掉底边那一行，滑速与相容条件一起计入秩。`Locked.rank` 不假设约束行相互独立。`TopD.edge_lemma` 与 `Best.motion_balanced` 得到 `2 * r.s.card ≤ e.card + 3` 和 `Linked r.s e`。

## G　公共面、凸包和三角形

### 5.1 至 5.3　由同一棵树得到公共面

`InteriorBody` 把所有内点和所有开杆并成集合 C。`Trial.body_connected` 通过给杆着色、沿邻接传递证明其连通，每个叶在闭包内。`Trial.body_inside` 对每个非零线性泛函取最大值，三臂的严格上升迫使最大值出现在叶。每片叶是支撑端点的凸组合，所以内点和开杆严格低于支撑最大值。`Hull.InsideAll` 正是这组严格不等式，推出支撑点张成平面。`Trial.interior` 在原极值记录上使用避图及必要支撑，给出 C 的连通性、避图、所有支撑点的可见性和严格内部性。

`WindPlane`、`WindStep`、`Wind` 选择没有竖边的斜坐标系，对每个实循环流取射线穿越加权和。过顶点横坐标时，逐边修正项在无散度条件下相消。`Wind.Chart.tag_const` 证明该读数族连同一个局部不变的集合成员位在图外局部常值。非空连通的 C 因而具有同一读数。`jump` 证明横过开边时，所测循环流在该边上的值能从两侧读数差恢复。

`FacesLocal` 的 `Wind.Chart.adjacent_all` 沿整条开边固定两侧读数。`side_of_closure`、`carrier_end` 把滑叶靠近的那一侧延到两端。`common_face` 得到全体顶点都邻接同一读数。该证明只需局部常值与跨边跳跃，无需读数和拓扑连通分量一一对应。

每条无向边的两个侧分别计数。`FacesVertex` 用小圆盘删去一条射线后的连通性处理桥和割点。若某顶点仅有一条关联边可能带指定读数，`both_sides` 证明这条边两侧都带它。`two_at` 给每个邻接顶点至少两个边侧端点。`FacesCount` 的 `degree_of_closure` 交换边侧与端点求和，每个边侧有两端，因此公共读数至少计 m 次。`active_significant` 保证两侧不同的边，其两种读数都各至少出现三次。桥的两侧即使相同也分别计入总数。


### 5.4　先数边界点和缺边

`FacesRank` 只保留出现至少三次的读数，记其数为 N。选定一个基准顶点及一种基准读数。对 E 个边权，取其余 m−1 个点的散度和其余 N−1 种读数相对基准的加权穿越和之差。这个线性映射是单射。确实，若这些量为零，总散度为零给出基准点处散度也为零。现在边权是循环流，每边两侧的加权和相同，跨边跳跃迫使每条边权为零。`Wind.Chart.measurements_injective`、`euler_lower` 得 E+2≤m+N。结合边侧计数给出 `Drawing.face_bound` 的 E+3≤2m。

`Hull.region` 定义为真实凸包。`Hull.wall` 包括任一非零线性泛函取最大值的全部支撑标签，因而包括平直边上的中间点。`Hull.missing` 以无序对计相邻边界标签之间缺失的边。若有缺边，`Hull.Side.insert_drawing` 证明只添这一条仍是简单平面直线图，C 仍避图并看到全部顶点。应用一次 `face_bound` 会给出 E+4≤2m，与支撑图边数下界矛盾。`Hull.saturated_of_count` 排除缺边。

在此基础上 `Hull.boundary_on_drawing`、`region_locally_constant` 证明凸包边界全在图上。内外二值在图外局部不变。`Hull.wall_visible` 与 `Wind.Chart.outer_tag` 使所有 w 个边界顶点都邻接同一外部读数，且它与 C 的读数不同。`Drawing.two_face_bound` 给出 E+w≤2m。用 w≥3 和边数下界得到 `Drawing.hull_count` 的结论

```lean
(wall s x).card = 3 ∧ (missing s E x).card = 0 ∧ Saturated s E x
```

这一步没有得出 m=3，也未对任何试补线段赋势。

### 5.5　再排除内部支撑点

`Hull.Saturated.wall_complete` 通过第三个重心坐标的线性部分支持另两个顶点，证明任意两边界点之间均有原图边。`Hull.eq_wall_of_complete` 取全体支撑点中相距最远的一对。由 `farthest_wall` 两端都在边界，所以该对是一条原紧边。任一支撑点到这两个端点的距离至少一个不小于直径，否则违反两步路限制。因此它也实现最远距离，也在边界。支撑点集等于边界支撑点集。

`Hull.triangle_of_wall` 与 `Drawing.tight_triangle` 输出 m=3、实仿射基 `b`、三点枚举及其覆盖性，并证明各对顶点间距等于原超度量。这里 m 是删去多余坐标后的支撑数，原终端数与叶数仍不受三的限制。

### 5.6 至 5.7　从实际试探树到上一轮接口

`Hull.inside_triangle` 将严格内部性化为非负重心坐标，`Hull.onSide_of_valid` 把各接点变为真实边上的点，含顶点和退化表示。`Trial.Valid.as_tree` 选一内点作根，删来杆后递归构造子树，以有限双射编号非空孩子。返回 `GP135.Tree.Partition`、`Placed`、总长等式和任意叶费用的求和等式。该等式允许用 `graphPot_pin` 对回原标记。`GP135.Tree.exactly_once` 另证每个标签在叶上出现恰一次。

`triangle_chord` 把前面的 `chord` 专门应用于真实紧三角形，得到 `GP135.BoundaryChord`。`graphPot_edge` 把实际图上势识别为同系数插值。`GP135.extend_rules` 对所有组共用一套非负重心坐标，`GP135.interior_chord` 取与位移平行的边界弦，将边界界传到内部。`GP135.Tree.edge_balance` 和 `node_balance` 一次按有向杆、一次按分叉求和。每杆余量为杆长除以 q 减去其下方标签并的势增量，每处分叉余量为并组势减各子组势之和。根处全组势等于 −H。

`GP135.Tree.section5` 证明杆余量和与点余量和分别非负。`GP135.Tree.section5_boundary` 给出 T/q−R=Σδ+ΣΔ、总余量非负和 qR≤T。`triangle_contact` 实际调用该定理。`Trial.Valid.triangle` 把结论译回试探的 R 和 T。`Trial.Best.impossible` 用它与 D>0 矛盾。于是 `network` 由反证法排除任何有效记录的违例。

## H　回到任意有限超集

`M_attained` 对给定非空 X 的任一有限超集 Y 取到 Y 自己的 MST。`terminal_trial` 对这棵树重新编号，标记仅为 X 中的终端，支撑取全标签，位置取真实坐标，每个标记携带自己的单元素组。未标记的辅助点仍保留为树节点。长度是 M(Y)，贡献是 R=H。`finite_superset` 把 `network (geoUltra X).fees` 用到该记录，重写 `geoUltra_H_eq_M`，得到 qM(X)≤M(Y)。

`candidates_nonempty` 取 Y=X。`candidates_bddBelow` 用所有距离非负给出零下界。`le_S` 从对每个候选的下界得到对下确界的下界，完成 `gilbert_pollak`。其中只需候选非空。反向比较一次候选与下确界时，`S_le` 用到有下界性。独立的 `gilbert_pollak_library` 在结论中同时给出两项性质。

## 依赖边界

`Fees`、`Trial.Best`、`Trial.Ready`、`Drawing` 等结构用于组织中间步骤。真实费用由 `Ultra.fees` 构造。极值由 `Trial.exists_best` 构造。平面性、速度约束和三角形由局部引理逐层推出。主声明没有这些参数。旧版 2026 年 11 月 26 日两个分析引理没有被导入。上一轮的 `GP135.Witness` 是条件接口的见证，独立于本次主证明。本次不对 135 第 6、7 节的取等分类或偶数点加强作形式化结论。

# 版本核对与改证记录

## 输入

| 文件 | 字节 | SHA-256 |
| --- | ---: | --- |
| `frozen/135.md` | 28,415 | `07142040b2576914690eb324716cbcd1669e984d7a3389c6abc1b227af84974d` |
| `frozen/178.md` | 35,843 | `2a42b6075973d283487a9fa0217bce65e79d077d2c0d017298fae0cdfd736cc2` |
| `frozen/prior.md` | 144,559 | `277c6b9942f87c56d3d679bba76d7b74b7654f13bd875016b7681efee9f1a952` |

研究档案中的两个版本 保持各自原字节。上轮工程 的交接文件含 76 条文件记录。`audit/check_lock.py` 校验三份输入、76 条记录各自的 UTF-8 字节数和摘要，还对比两轮 `lean-toolchain`、`lake-manifest.json`、`GP135.lean` 和 `GP135/` 的四份源码。原项目名 `gp135` 和依赖记录保留，Lake 增加库 `GP` 并把两库列为默认构建目标。

## 135 与 178 的关系

两版对一般下界使用同一个量词范围、系数、M 和 S 定义、按全标签分层的势、任意分组接点不等式及反例归约思路。没有为一般 GP 更改常数、削减点集范围或追加前提。以下列出本次实际使用的展开。

| 135 冻结稿 | 178 展开稿 | 本次处理 |
| --- | --- | --- |
| §1 中真实点集与分层 | 1.1、1.2 细分最优树与类费用 | 保留原始紧边可进入某棵 MST 的双向刻画。另证实积分与阶梯和对应 |
| §2 的弦界及非零取等提示 | 2.1 至 2.4 只需普通界 | 用同一平方恒等式与参数直线。未把弦界的取等几何作为结论 |
| §3 中全体试探与三层选择 | 3.1 至 3.5 展开零杆、闭参数、分割后组数和末杆持平 | 逐次验证合法性与比较域，改变极值前的树形处理 |
| §4 的一行相容与两次连通 | 4.1 至 4.7 明确新记录可继承的条件及式 (7)、(8)、(11) | 以精确线性映射和平方估计完成，重建新图后重新调用连通性 |
| §5 从公共面到真实三角形 | 5.1 至 5.5 分出边侧重数、式 (13) 和排除内部点 | 以循环流秩界重证计数，先得 w=3、g=0，再得 m=3 |
| §5 沿树的不等式链 | 5.6、5.7 共同延拓与非负余量恒等式 | 沿用上一轮逐边与逐点余量证明，补齐全部调用前提 |
| §6、§7 及有关加强 | 178 的普通下界不含这些分类 | 按本次范围排除 |

## 实质改证

下列改变是 Lean 中采用的证明路线。结论和原问题假设不变。未发现必须新增数学假设才能继续的障碍。对这些替代证明的内核核验不能充当纸面每个原句的逐字核验。

### 1　先压缩一般试探，再证明极值树三价

原稿先把任意网络三价化，可能引入人为的零杆。Lean 对任意有限连通标记图操作。先在同一编号和坐标函数下压缩冗余节点并抽树，用度数和取得 2k 上界，足以把极值放到有限多种离散形状上。标记可在内点，同位标记可以保留。对几何交点或重叠只需每对相交杆的一个公共点，加上端点和落在杆上的指定点。这保证连通且总长不增。

三层 D、T、A 选择结束后，Lean 在仍持平者中再取节点数最少。它是有限编码中可取的自然数目标。与超出 2k 个节点的原始试探比较时，最后一项自动占优。重合标记由最少组数排除。其余重合节点由收缩和最后一项排除。对剩下的任意两臂另造合法网络，得到恰三价与平衡。这样免去枚举各类极大零杆分量的出口。这个离散选择不限制试探，也没有作为主定理的前提。

编码使用全域函数，未用坐标可以任意补齐。紧性以 mathlib 的紧空间乘积定理证明。只需平移后的有界代表进入紧集，因此紧集允许其它合法记录。`Trial.compete` 明确回到任意节点数的原域。辅助点数的 2k 上界从未用来限制定义 S 的候选。

### 2　平衡、滑速和持平

平方距离估计替代局部缩短的导数计算。对单独滑叶也直接使用任意充分小的正负位移推出投影等式。相容条件通过内点矩阵的像与加权泛函的核相等来证明。无滑与一滑都在秩界中统一计数，另有唯一滑速的存在唯一性定理。移动后的树只重证 `Ready` 中的六项性质。它可以失去紧边。

探索检查点中曾有一个额外的树节点平方距离目标。最终工程已完全移除该目标。固定叶时速度为零由三臂平衡和有限树归纳推出。选取极值时保留的是 D、T、A 及其后用于删除冗余节点的离散选择。

### 3　公共面与真实边

为覆盖桥、割点和直边上的中间点，Lean 直接记录每个边侧的局部穿越读数，顶点的相邻侧按重数计。对循环流用跨边跳跃证明测量映射单射，得到所需的 E+2≤m+N。N 是达到指定边侧数的读数种数。证明无需把 N 等同于拓扑面数，也无需引用平面图 Euler 等式。凸包边界处用 mathlib 的支撑分离与有限极值证明。

不一次加入所有缺边。若任一相邻段缺失，试添它便违反第一条面计数上界，故根本无缺边。再用内外两个不同读数得到边界点数。最后取全支撑直径，藉两步路限制证明每点皆在边界，代替 178 中严格内部点的正重心坐标估计。实际插值只对原始紧边使用。

### 4　两种网络桥接

主链可直接把每个有限超集的 MST 当成连通试探，保留全部实际距离。独立的几何论证还将连通线段并与超集树在下确界意义下双向比较。因此任一形式都不依赖一个实现 S 的最短网络。

## 工程审计的修正

额外重放器的早期实现遇到跨模块私有名称的索引冲突。最终实现用全限定名和 Lean 4.19.0 内核的 `addDeclCore`，重新提交逻辑声明，核对类型、定义值、证明、构造器和递归器。首次导出完整依赖图时，解释器在长循环中达到栈限，最终每 128 个声明分一批写出。独立命题自动生成的三个证明常量也保留在记录中，分别证明距离对称和数字 3、2 的数值实例条件。以上修改均发生在审计或接口核对阶段。验收以包内本次成功运行的命令、日志和退出码为准。

# 内核验收与依赖表读法

## 验收对象

主链为 `GP.gilbert_pollak`。另外两条对外定理用数学库的无向图核对题意。以下数据取自 2026 年 12 月 13 日的实际构建。闭包计入根自身，含类型和证明体中使用的中间定义与库声明。不同根之间有大量交集，不能把各行加总。

| 声明 | 传递闭包 | 其中本地 | 作用 |
| --- | ---: | ---: | --- |
| `GP.gilbert_pollak` | 26,739 | 1,110 | 原题的 M、S 表述 |
| `GP.gilbert_pollak_standard` | 27,521 | 1,139 | mathlib 标准图表述 |
| `GP.gilbert_pollak_library` | 27,530 | 1,148 | 仅依赖 mathlib 定义的独立题面，含可取性和有界性结论 |
| `OrdinaryGilbertPollak` | 15,080 | 4 | 题面及三个随题面自动产生的证明常量 |
| `GP.geometric_contact` | 26,658 | 1,034 | 任意有限连通线段并的接点不等式 |
| `GP.S_eq_geometric_inf` | 16,216 | 98 | 两种下确界相等 |
| `GP.Ultra.H_eq_integral` | 29,583 | 42 | 总费用阶梯和与实积分 |
| `GP.Ultra.p_eq_integral` | 29,588 | 44 | 顶点势阶梯和与实积分 |
| `GP.Standard.M_isLeast` | 17,136 | 83 | 实际无向树最小值 |
| `GP.geoUltra_H_eq_M` | 15,613 | 150 | 路径瓶颈总费用 |
| `GP.tight_iff_standard` | 17,195 | 135 | 原位置的紧边入树刻画 |
| `GP.network` | 26,545 | 951 | 所有有效标记试探的接点不等式 |
| `GP135.Tree.section5_boundary` | 16,432 | 79 | 实际调用的有根树余量接口 |

上面每个根的公理集合都恰为 `propext`、`Classical.choice`、`Quot.sound`。三者分别是命题外延、经典选择和商类型的相容性公理。实际签名见 `evidence/crosscheck/foundations.log`。所有 700 条源码具名定理均经 `#print axioms`。686 条使用这三项，14 条只使用 `propext` 与 `Quot.sound`。逐项以 `evidence/tables/axioms.tsv` 和原日志为准。

## 构建的复现边界

- `lean-toolchain` 固定为 `leanprover/lean4:v4.19.0`。实测 Lean Git 修订为 `6caaee842e9495688c1567e78c0e68dbb96942aa`。mathlib 修订为 `c44e0c8ee63ca166450922a373c7409c5d26b00b`。主目录和新目录分别核对了九个工作树的 Git 源、HEAD 和未修改状态。
- 先在已开发的隔离目录构建，再由 `audit/stage.py` 新建一个不带项目编译产物的目录，只复用 `.lake/packages`。第二次 `lake build` 从本地 73 个源模块重建。未重编整套上游库。`clean-before.log`、`clean-stage.log` 与 `clean-build.log` 给出新目录状态及实际构建。`clean-compare.log` 表明源、配置、锁和 73 对本地 `.olean` 的字节摘要相同。此项是本轮测量，切换操作系统或工具链不承诺相同二进制。
- `lake env python3 audit/source_check.py` 对每份源码执行 `lean -j1 --trust=0 -DwarningAsError=true`，再在九个定义私有引理的文件尾仅内存追加 `#check`、`#print axioms`，经 `--stdin` 单独复查。日志中的 `_private._stdin.0` 是该诊断副本的模块名。脚本按原模块名与闭包中真实私有常量另行核对。公开定理由 `audit/Check.lean` 逐个检查，生成器检查源码目录和清单一致。
- `audit/Statement.lean` 打印主声明、相关定义及实际调用证明。`audit/Guard.lean` 核对量词与非空性。`tools/Foundations.lean` 单列上游定义，含 `IsTree` 的连通与无环字段。所有审计脚本和试验都位于证明的下游。
- `evidence/logs/status.tsv` 列出 `bash replay.sh all` 的逐步命令、UTC 起止和退出码。每步有原始 `.log`、`.exit`。`evidence/driver.log` 与 `driver.exit` 是总脚本输出及退出码。重跑时随机目录名按本机环境生成。

## 三种重放

`audit/Replay.lean` 只导入 Lean。它加载已构建模块以取得声明数据，再把待重放的声明提交到另一个内核环境。所有模式都检查信任级为 0，目标声明在初始环境中不存在。重放调用 Lean 4.19 的 `Lean.Kernel.Environment.addDeclCore`，按依赖次序提交定义和证明。相互归纳声明整组提交，构造器和递归器由内核产生，故提交次数小于重建的声明数。

| 模式 | 起始环境 | 重建声明数 | 内核提交次数 |
| --- | --- | ---: | ---: |
| `project` | 仅上游 3,530 个模块 | 1,465 | 1,412 |
| `closure` | 空环境 | 27,533 | 26,656 |
| `everything` | 空环境 | 34,149 | 33,130 |

`closure` 取三条对外定理的联合闭包。`everything` 从所有本地逻辑声明出发，连同未进入主链的支线和库依赖一起核对。两个空环境模式都断言初始模块表与声明表为空。重放后逐项检查类型和值相同，构造器与递归器还检查内核生成的元数据。最终三条定理的证明项逐项比较，再遍历重建环境检查传递公理。

编译器生成的 323 项非逻辑代码条目在 `compiler.tsv` 单列，包括执行期特化和递归实现。审计检验没有其中任何一项进入逻辑闭包。空环境模式对发现的任何不安全或部分定义直接报错。审计器本身的 `partial def verifyName` 仅负责遍历依赖，未由证明导入，也不提交为公理。没有 `sorryAx`、额外未证公理、原生判定公理或外部数值证书。此过程复用标准 Lean 内核，不构成另一套独立内核的验证。

## 复算依赖关系

在 `evidence/` 查阅以下文件。

- `index.tsv` 列出每个具名定理的文件、行、可见性和名称。
- `tables/modules.txt` 和 `tables/imports.tsv` 列出导入集合与直接模块边。共有 3,603 个模块，其中本地 73 个。
- `tables/constants.tsv` 列出全部 34,149 项的来源模块、名称、种类、本地标记和上表 13 根的传递成员列。本地 1,465 项含自动生成的定义、定理和归纳相关声明，口径大于 700 条具名源码定理。
- `tables/direct.tsv` 的 718,079 条有向边为“声明 → 所用常量”。规则与 `Lean.CollectAxioms` 一致。定义、定理使用类型和值，归纳类型包含构造器，构造器与递归器使用其类型。公理与商原语按该遍历的终点处理。完整内核重放额外核对相互归纳块。
- `tables/routes.tsv` 从每个根向每个可达本地声明选取一条最短路径，覆盖全部 13 个根。`tables/axioms.tsv` 给出逐条源码定理的传递公理与主链归属。
- `clean-project.txt`、`clean-closure.txt`、`clean-everything.txt` 是三次重放真正核对的常量清单。
- `audit/verify.py` 仅从直接边重算全部根的可达集，与 Lean 收集的各列和三份重放清单逐项比较。再从三个公理沿反向边遍历，与每条定理的 `#print axioms` 对照。另查 42 条关键调用确实出现在主证明。两次构建的原始依赖表由 `tools/crosscheck.sh` 分别导出并作字节比较。

## 补充复查命令

在完成 `bash replay.sh all` 后，取实际输出的运行目录替换下面的 `RUN`。不需联网运行这些本地复查。

```bash
lake env lean --trust=0 -DwarningAsError=true tools/Foundations.lean
bash tools/crosscheck.sh export runs/original-graph
bash tools/crosscheck.sh compare runs/original-graph "$RUN/tables"
python3 tools/guide.py "$RUN" runs/Guide.html
```

命令和输出保存在交付包的 `evidence/crosscheck/` 目录。页面另附能由 `read_page_reference` 直接读取的源码交接。请以正式包内清单识别文件，勿把阶段快照或上一轮的条件定理误当本次验收入口。

## 仅复算存档

解压正式 ZIP 后可在项目根目录运行 `python3 -B tools/recheck.py`。这只需 Python 标准库和临时目录的写权限。脚本检验全部清单摘要、20 条命令的日志与退出码及四项交叉检查，然后在临时副本中重算传递依赖、公理表、路径与离线索引。驱动器在最后一步返回后才把该步退出码写入状态表，所以脚本先单独核对这个记录，再在副本中复原该步骤开始时的输入。原始日志保持不动。需要重新检查 Lean 证明时使用 `bash replay.sh all`。

# 过程检查点

前一轮的 GP135 和 11 月 26 日交接保持原样。以下是本次隔离工程中的六个保存点。各检查点的源码、锁、原有摘要及阶段构建输出保存在独立历史包。阶段日志仅说明当时所做的检查。验收以正式工程中的 evidence 及其清单为准。

| 保存点 | 已达成 | 当时的问题与接续 |
| --- | --- | --- |
| 01 ABCD | 真实 MST、路径阈值、H=M、费用、图上弦界和三角形条件结论 | 尚缺极值取得、避图、运动、面计数和一般结论 |
| 02 trials hull | 连通网络试探、压缩、紧性编码、切口、面计数、凸包和积分的分模块构建 | 接续全域极值比较、运动与整题串接 |
| 03 first general | 首次构建一般 GP 对外定理，已检查类型与公理 | 继续核对原稿 (7)(8)、标准图接口及独立重放 |
| 04 balanced | 主链改用三臂平衡、速度相容与滑叶投影方程 | 后续去除探索时用过的额外平方距离目标，保留 D、T、A 后最少节点 |
| 05 standard geometric | 标准树长度集等价、独立题面、一般几何接点和几何网络下确界双向比较 | 补原始紧边入树的双向刻画，再统一审计 |
| 06 final sources | 加入紧边等价刻画，73 个本地模块，700 条具名定理 | 对该版执行新目录重建、全量重放、逐项公理和直接图复算 |

01、02 的源码位于各自目录内的 source.zip。03 至 06 保留相应目录树。06 的固定输入与最终版共用。工程包中有当时的核验日志及源文件哈希。检查点回顾只用于追溯改证过程。
