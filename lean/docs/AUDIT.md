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
