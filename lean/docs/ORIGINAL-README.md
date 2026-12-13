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
