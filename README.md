# The Gilbert–Pollak inequality for even terminal sets

**v2.0.0** · [Release and verification data](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/releases/tag/v2.0.0) · [45-page article, Chinese](paper/even/GP-199.pdf) · [English mathematical guide](docs/even/statement.md) · [Lean problem](lean/GPEven/Problem.lean) · [Reproduce](lean/audit199/README.md) · [Ordinary result v1.0.0](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/tree/v1.0.0)

For an even number of distinct points in the Euclidean plane, write $M$ for the minimum spanning tree length, $\rho$ for the minimum spacing and $S$ for the infimum of the minimum spanning tree lengths over **all finite supersets**. A constrained optimization on the bottleneck merge tree gives $B_*$. The result is

$$
4S^2\ \ge\ 4B_*^2+\rho^2\ \ge\ 3M^2+\rho^2.
$$

The first equality characterizes an alternating two-row chain whose suffix may be translated once in a prescribed direction. The second holds exactly when the merge tree has no binary node, with a separate convention for two points. Both equalities hold exactly for the untranslated chain, up to similarity. At first equality there is one optimal network image for six or more terminals. The [four-point exceptions](lean/GPEven/Multiplicity.lean) distinguish a cut with a singleton side from a two-plus-two split. Two points give a single segment.

The proof also handles **arbitrary positive ultrametric lower bounds** on the pair distances for even cardinality at least four. It proves compactness and uniqueness of the optimal prices, attainment by a geometric network, the equality classification and sharpness at each fixed even size. See [the formulas and quantifiers](docs/even/statement.md).

## What to inspect

| Question | Files |
| --- | --- |
| What does Lean prove? | [A, E, optimization and sharpness](lean/GPEven/Problem.lean) · [P](lean/GPEven/ContactProblem.lean) · [Type checks](lean/audit199/Guard.lean) |
| Where are the proofs? | [Main](lean/GPEven/Main.lean) · [Bounds alone](lean/GPEven/Bounds.lean) · [Arbitrary networks](lean/GPEven/EveryNetwork.lean) · [Coordinates and counts](lean/GPEven/Models.lean) |
| How do the proofs relate to the paper? | [Lemmas 1–39 and additional statements](docs/even/proof-map.md) · [Internal mathematical review](audits/even/README.md) · [Related work](docs/even/context.md) |
| What changed from the review draft? | [Frozen 4.0](paper/even/frozen) · [Exact changes](paper/even/edits.py) · [Editable 4.1](paper/even/GP-199.tex) · [PDF build](paper/even/BUILD.md) |
| How can I verify the data? | [55 theorem roots](lean/audit199/roots.txt) · [Build and kernel checks](lean/audit199/README.md) · [Offline comparison](scripts/check_even_bundle.py) |

For a Lean build on Linux with Lean 4.19.0 and Git, use a fresh checkout of **v2.0.0**. This compiles the proof. For the full independent checks use [the verification procedure](lean/audit199/README.md) in another fresh checkout.

```bash
cd lean
export MATHLIB_NO_CACHE_ON_UPDATE=1 LEAN_NUM_THREADS=3
python3 -B tools/fetch_pins.py
lake build
lake env lean --trust=0 -DwarningAsError=true audit199/Targets.lean
```

The release evidence records an empty-environment Lean kernel replay at trust level zero and an independent Nanoda check of the export from the same commit. An additional [expression readback](lean/audit199/Readback.lean) compares all exported types, proof bodies and recursor rules with Lean. The only axioms reported for the targets are `propext`, `Classical.choice` and `Quot.sound`. The additional Lean4Lean test is **NOT_PASSED**. Its standard-library probe fails at `Nat.gcd` before importing any project code. The full Lean4Lean pass is **NOT_RUN**.

## 中文入口

[《逐层距离与偶数点的最短连接》修订稿 4.1](paper/even/GP-199.pdf) · [Markdown](paper/even/GP-199.md) · [可编辑 TeX 与排版说明](paper/even/BUILD.md) · [依赖表](paper/even/DEPENDENCIES.md) · [论文与 Lean 对照](docs/even/proof-map.md) · [独立审查与复算](audits/even/README.md)

本版覆盖任意正超度量下限的定理 A、真实偶数终端的定理 E、两处及同时取等的充要条件、平移坐标与实际瓶颈、最优计费的存在唯一性、最短网络的存在与几何图像计数，以及锋利性。计费约束遍历所有严格祖孙对，等高异支按标签集区分。计数固定终端坐标，忽略无用细分和零长杆。四点全单位或有单点类时为两棵，其余取等情形为一棵。

独立审查发现，命题 P 必须明列全标签数至少四，坐标支撑仍可仅含一至三点。修订稿还明确引理 3 允许零角。冻结底本、修订脚本、反例和复核记录均保留。标准内核与 Nanoda 的实际输入、日志和哈希见[本版发布页](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/releases/tag/v2.0.0)。附加检查器 Lean4Lean 的标准库探针未通过，未跳过失败常量。

## Editions, contribution and rights

The [ordinary release](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/releases/tag/v1.0.0) remains available at [its original revision](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/tree/8f3a60e1f8593230953048a79756d80ef225b814). Its article, guides, manifests, checks and review records refer to that edition. To replay them, check out `v1.0.0`. The new edition keeps all 73 earlier Lean proof modules and adds `GPEven` to the Lake build. Its sources, review and evidence are indexed above.

The project initiator supplied the goals, made project decisions and authorized publication. AI systems contributed extensively to exploration, proof development, writing, formalization and review. The independent mathematical review was performed in a separate internal AI session. **External mathematical peer review has not been obtained.** No claim of priority or community acceptance is made.

No repository-wide reuse license has been selected. The [font notices](docs/notices/README.md) and the upstream notices accompanying the exported declarations apply to their respective components. For citation use the project title, exact source revision and release URL. See [CITATION.cff](CITATION.cff) and [CHANGELOG.md](CHANGELOG.md).
