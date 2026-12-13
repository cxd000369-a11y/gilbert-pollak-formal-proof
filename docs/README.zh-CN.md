# Gilbert–Pollak 普通不等式

[英文论文，22 页](../paper/manuscript.pdf) · [中文审阅稿 178，17 页](../paper/history/GP-178.pdf) · [中文证明路线](../lean/docs/PROOF.md) · [逐节对照](proof-map.md) · [原始核验记录](../evidence/README.md)

**本项目在数学探索、推导、写作、Lean 形式化和内部审查中大量使用了 AI，尚未获得外部数学同行评审。** 公开版本用于独立检查和讨论。

## 证明的命题

设 $X$ 是实欧氏平面中至少含两个不同点的有限集。$M(X)$ 是顶点集恰为 $X$ 的最小生成树长度，每条无向边按欧氏距离计费一次。对所有包含 $X$ 的有限点集 $Z$ 取下确界，得到 $S(X)$。本项目证明

$$
 S(X)\ge \frac{\sqrt 3}{2}M(X).
$$

辅助点个数没有统一上限。取下确界时不预设存在最短 Steiner 树。论文第 2 节和 [Lean 的线段网络等价定理](../lean/GP/GeometricInf.lean#L96) 还处理终端位于线段内部、交叉、重叠和退化线段等情形。这里的网络长度按所给线段的索引求和。

第一版的结论仅限普通下界。加强命题、取等构型分类以及新的唯一性研究均不在本次发布范围。

## 建议从三个问题开始

1. **Lean 证明的是同一个问题吗？** 先读 [仅导入 mathlib 的题面](../lean/GP/Problem.lean#L14)，看平面、顶点、无向边长、最小值的达到和有限超集的量词。再读 [主定理](../lean/GP.lean#L28)、[标准图论形式](../lean/GP.lean#L58) 和 [独立题面的证明](../lean/GP.lean#L70)。[额外检查](../lean/tools/PaperStatement.lean) 把所有有限超集上所有树的费用，与逐个超集先取最小值再取下确界作了比较。
2. **推导在哪些地方需要特别留意？** 势函数保留全部原始标签。平行重绘后允许紧边消失，所以必须对位移后的构型再用连通性。平面计数按边侧重数处理桥。最后得到三个支撑点，并没有把原始终端数限定为三。可对照 [中英文稿的改写记录](changes.md)、[历史改证说明](../lean/docs/CHANGES.md) 和 [可检索的声明表](proof-map.tsv)。
3. **哪些结论确实被主定理使用？** 下载 [中文离线索引](../lean/Guide.html) 后用浏览器本地打开。展开定理可看公理、直接调用和依赖路径。主证明使用有限阈值和，积分恒等式和部分等价表述可以另外核查。形式化的平面计数采用环流与射线测量，英文稿第 11 节专门说明这条路线。

## 复现

从 [GitHub 版本记录](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/releases/tag/v1.0.0) 核实源码提交号。请在版本说明正文中下载 10 个文件，链接固定到同一仓库的独立下载提交。页面底部的 Assets 栏提供 GitHub 自动生成的源码包。[下载对照表](release-assets.md) 列出每个文件的用途以及整批获取命令。完整包包含两个摘要清单。在新解压的项目根目录先做离线检查。

```bash
sha256sum --check --quiet evidence/SHA256SUMS
python3 -B scripts/check_tree.py
python3 -B scripts/check_map.py
cd lean
sha256sum --check --quiet SHA256SUMS
python3 -B tools/recheck.py
python3 -B tools/trace.py --list GP.Trial.Ready.connected
```

其中 `tools/recheck.py` 复算已保存的数据。要重新执行内核，先安装 Lean 4.19.0 和配套 Lake 5.0.0，在上述 `lean/` 目录继续执行以下命令。单独下载 Lean 工程的读者可直接在其项目根目录开始。

```bash
set -euo pipefail
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=3 GP_CHECK_JOBS=3
python3 -B tools/fetch_pins.py
lake build
mkdir -p runs
driver=$(mktemp runs/driver.XXXXXXXX)
bash replay.sh all | tee "$driver"
run=$(sed -n '1s/^Run directory: //p' "$driver")
test -n "$run"
bash tools/after_run.sh "$run"
```

首次运行需要联网取得九个锁定依赖。不要执行 `lake update`。下载助手只用于新的空依赖目录。若已让 Lake 自行取得依赖，可略过助手。完整流程请读 [复现说明](reproduction.md)。全程保留新的运行目录。检查 20 项退出码、定理类型、公理和空环境重放，最后比较两次构建导出的逻辑数据。

- [本次公开版日志](../lean/evidence/logs/status.tsv)、[本次原工程日志](../evidence/kernel-replay/handoff/logs/status.tsv) 和 [历史日志](../evidence/historical/lean/logs/status.tsv) 分别保存。
- 73 个证明模块中有 674 条公开和 26 条私有具名源码定理。主定理的依赖闭包含自身共 26,739 条声明。三个结果定理的闭包并集为 27,533 条，全部局部逻辑声明连同依赖为 34,149 条。后两项分别从空环境重放。
- [项目核验结论](verification-status.md) 依赖 Lean 内核、基础公理和运行环境。形式命题与数学原意是否一致，仍应由审阅者检查。

## 论文复编

安装 XeLaTeX 及相应字体后，在 `paper/` 目录运行 `python3 -B build.py --compare` 可单独校验英文稿。加上 xeCJK 和 Noto 中日韩字体后，运行 `python3 -B verify.py` 可重编两份 PDF 并复算 178 历史示例。两条命令均在临时目录操作，详见 [编译说明](../paper/README.md)。本次 [两版复编](../evidence/build-logs/pair-build.log) 都逐字节相同。

## 参与审查与引用

[两轮审查](../audits/README.md) 出自同一会话，核心归约在另一会话审查。审查前的快照与加入 178 对照后的记录属于同一轮核心审查。发现问题可从 [公开 Issue 表单](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/issues/new/choose) 选择数学错误、反例、证明依赖、环境复现或文献反馈。建议写明版本、页码、引理名或 Lean 声明，隐去令牌和私有路径。

项目发起人提出目标、作出项目决策并授权发布。请按 [贡献说明](contributions.md) 引用标题、版本、仓库和提交号。暂未选定统一再使用许可，详见 [来源与许可](rights.md)。本仓库未声明 Zenodo DOI 已生成。[归档说明](archiving.md) 列出还需确认的事项。
