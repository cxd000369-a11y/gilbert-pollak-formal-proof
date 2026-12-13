# 一般 GP 的构建和内核记录

2026 年 12 月 13 日。对应 `GP-Ordinary-Lean-20261213.zip`，SHA-256 为 `43d09ec04fa0655e890c2c0a2474833c9255120eed7d452d98b69dab04e6e428`。本文件便于在空间中直接读取。各段保留原始输出，文件之间加标题和 Markdown 围栏。精确的原文件字节、全部声明清单、依赖边、分析脚本和逐项摘要在正式包内。

先读整批运行状态、三个内核重放与依赖复算。各个 `.log` 结尾的 `exit_code` 与同名 `.exit` 逐一核对。第 2 部分提供题面定义和公理检查，第 3 部分提供全部具名定理的核查记录。最后是交付副本解压后的复测，复测沿用同一工具链。

## 1　全量验收与直接依赖复算

### `driver-command.txt`

```text
export LEAN_NUM_THREADS=3 GP_CHECK_JOBS=3
bash replay.sh all >log/delivery-all.log 2>&1
c=$?
echo "$c" >log/delivery-all.exit
```

### `driver.log`

```text
Run directory: /workspace/work/full/runs/all.Rbvu49nJ
2026-12-13T05:29:55Z  inputs  started
2026-12-13T05:29:55Z  inputs  exit_code=0
2026-12-13T05:29:55Z  index  started
2026-12-13T05:29:55Z  index  exit_code=0
2026-12-13T05:29:55Z  main-build  started
2026-12-13T05:29:56Z  main-build  exit_code=0
2026-12-13T05:29:56Z  main-lock  started
2026-12-13T05:29:58Z  main-lock  exit_code=0
2026-12-13T05:29:58Z  main-statement  started
2026-12-13T05:30:06Z  main-statement  exit_code=0
2026-12-13T05:30:06Z  main-guard  started
2026-12-13T05:30:15Z  main-guard  exit_code=0
2026-12-13T05:30:15Z  clean-stage  started
2026-12-13T05:30:15Z  clean-stage  exit_code=0
2026-12-13T05:30:15Z  clean-before  started
2026-12-13T05:30:15Z  clean-before  exit_code=0
2026-12-13T05:30:15Z  clean-build  started
2026-12-13T05:32:32Z  clean-build  exit_code=0
2026-12-13T05:32:32Z  clean-lock  started
2026-12-13T05:32:33Z  clean-lock  exit_code=0
2026-12-13T05:32:33Z  clean-statement  started
2026-12-13T05:32:41Z  clean-statement  exit_code=0
2026-12-13T05:32:41Z  clean-guard  started
2026-12-13T05:32:49Z  clean-guard  exit_code=0
2026-12-13T05:32:49Z  clean-compare  started
2026-12-13T05:32:49Z  clean-compare  exit_code=0
2026-12-13T05:32:49Z  clean-source  started
2026-12-13T05:35:01Z  clean-source  exit_code=0
2026-12-13T05:35:01Z  clean-axioms  started
2026-12-13T05:40:46Z  clean-axioms  exit_code=0
2026-12-13T05:40:46Z  clean-project  started
2026-12-13T05:41:21Z  clean-project  exit_code=0
2026-12-13T05:41:21Z  clean-closure  started
2026-12-13T05:42:31Z  clean-closure  exit_code=0
2026-12-13T05:42:31Z  clean-everything  started
2026-12-13T05:44:04Z  clean-everything  exit_code=0
2026-12-13T05:44:04Z  clean-deps  started
2026-12-13T05:45:19Z  clean-deps  exit_code=0
2026-12-13T05:45:19Z  verify  started
2026-12-13T05:45:22Z  verify  exit_code=0
OK all
```

### `driver.exit`

```text
0
```

### `logs/status.tsv`

```text
step	exit	start_utc	end_utc	command
inputs	0	2026-12-13T05:29:55Z	2026-12-13T05:29:55Z	python3 audit/check_lock.py --inputs 
index	0	2026-12-13T05:29:55Z	2026-12-13T05:29:55Z	python3 audit/make_checks.py --index /workspace/work/full/runs/all.Rbvu49nJ/index.tsv 
main-build	0	2026-12-13T05:29:55Z	2026-12-13T05:29:56Z	lake build 
main-lock	0	2026-12-13T05:29:56Z	2026-12-13T05:29:58Z	python3 audit/check_lock.py 
main-statement	0	2026-12-13T05:29:58Z	2026-12-13T05:30:06Z	lake env lean --trust=0 -DwarningAsError=true audit/Statement.lean 
main-guard	0	2026-12-13T05:30:06Z	2026-12-13T05:30:15Z	lake env lean --trust=0 -DwarningAsError=true audit/Guard.lean 
clean-stage	0	2026-12-13T05:30:15Z	2026-12-13T05:30:15Z	python3 audit/stage.py stage /workspace/work/full/runs/all.Rbvu49nJ/clean 
clean-before	0	2026-12-13T05:30:15Z	2026-12-13T05:30:15Z	ls -la .lake 
clean-build	0	2026-12-13T05:30:15Z	2026-12-13T05:32:32Z	lake build 
clean-lock	0	2026-12-13T05:32:32Z	2026-12-13T05:32:33Z	python3 audit/check_lock.py 
clean-statement	0	2026-12-13T05:32:33Z	2026-12-13T05:32:41Z	lake env lean --trust=0 -DwarningAsError=true audit/Statement.lean 
clean-guard	0	2026-12-13T05:32:41Z	2026-12-13T05:32:49Z	lake env lean --trust=0 -DwarningAsError=true audit/Guard.lean 
clean-compare	0	2026-12-13T05:32:49Z	2026-12-13T05:32:49Z	python3 audit/stage.py compare /workspace/work/full/runs/all.Rbvu49nJ/clean 
clean-source	0	2026-12-13T05:32:49Z	2026-12-13T05:35:01Z	lake env python3 audit/source_check.py 
clean-axioms	0	2026-12-13T05:35:01Z	2026-12-13T05:40:46Z	lake env lean --trust=0 -DwarningAsError=true audit/Check.lean 
clean-project	0	2026-12-13T05:40:46Z	2026-12-13T05:41:21Z	lake env lean --trust=0 -DwarningAsError=true -s 131072 --run audit/Replay.lean project /workspace/work/full/runs/all.Rbvu49nJ/clean-project.txt 
clean-closure	0	2026-12-13T05:41:21Z	2026-12-13T05:42:31Z	lake env lean --trust=0 -DwarningAsError=true -s 131072 --run audit/Replay.lean closure /workspace/work/full/runs/all.Rbvu49nJ/clean-closure.txt 
clean-everything	0	2026-12-13T05:42:31Z	2026-12-13T05:44:04Z	lake env lean --trust=0 -DwarningAsError=true -s 131072 --run audit/Replay.lean everything /workspace/work/full/runs/all.Rbvu49nJ/clean-everything.txt 
clean-deps	0	2026-12-13T05:44:04Z	2026-12-13T05:45:19Z	lake env lean --trust=0 -DwarningAsError=true -s 131072 --run audit/Dependencies.lean /workspace/work/full/runs/all.Rbvu49nJ/tables 
verify	0	2026-12-13T05:45:19Z	2026-12-13T05:45:22Z	python3 audit/verify.py /workspace/work/full/runs/all.Rbvu49nJ 
```

### `logs/verify.log`

```text
cwd=/workspace/work/full/runs/all.Rbvu49nJ/clean
start=2026-12-13T05:45:19Z
$ python3 audit/verify.py /workspace/work/full/runs/all.Rbvu49nJ 
Modules 3603 Local modules 73 Problem imports ['Init', 'Mathlib.Analysis.InnerProductSpace.PiL2', 'Mathlib.Combinatorics.SimpleGraph.Acyclic']
Logical union 34149 local 1465 direct edges 718079 compiler-only 323
GP.gilbert_pollak closure 26739 local 1110 axioms ['Classical.choice', 'Quot.sound', 'propext']
GP.gilbert_pollak_standard closure 27521 local 1139 axioms ['Classical.choice', 'Quot.sound', 'propext']
GP.gilbert_pollak_library closure 27530 local 1148 axioms ['Classical.choice', 'Quot.sound', 'propext']
OrdinaryGilbertPollak closure 15080 local 4 axioms ['Classical.choice', 'Quot.sound', 'propext']
GP.geometric_contact closure 26658 local 1034 axioms ['Classical.choice', 'Quot.sound', 'propext']
GP.S_eq_geometric_inf closure 16216 local 98 axioms ['Classical.choice', 'Quot.sound', 'propext']
GP.Ultra.H_eq_integral closure 29583 local 42 axioms ['Classical.choice', 'Quot.sound', 'propext']
GP.Ultra.p_eq_integral closure 29588 local 44 axioms ['Classical.choice', 'Quot.sound', 'propext']
GP.Standard.M_isLeast closure 17136 local 83 axioms ['Classical.choice', 'Quot.sound', 'propext']
GP.geoUltra_H_eq_M closure 15613 local 150 axioms ['Classical.choice', 'Quot.sound', 'propext']
GP.tight_iff_standard closure 17195 local 135 axioms ['Classical.choice', 'Quot.sound', 'propext']
GP.network closure 26545 local 951 axioms ['Classical.choice', 'Quot.sound', 'propext']
GP135.Tree.section5_boundary closure 16432 local 79 axioms ['Classical.choice', 'Quot.sound', 'propext']
Required calls in main closure: 42
All source theorems 700 public 674 private 26
686 Classical.choice, Quot.sound, propext
14 Quot.sound, propext
All checks passed: raw edge traversal, closure replays, definitions, theorem coverage, allowed axioms.

end=2026-12-13T05:45:22Z
exit_code=0
```

### `logs/clean-closure.log`

```text
cwd=/workspace/work/full/runs/all.Rbvu49nJ/clean
start=2026-12-13T05:41:21Z
$ lake env lean --trust=0 -DwarningAsError=true -s 131072 --run audit/Replay.lean closure /workspace/work/full/runs/all.Rbvu49nJ/clean-closure.txt 
inspecting 3603 imported modules
replaying 27533 declarations, base imports = 0, trustLevel = 0
allowed axiom propext
allowed axiom Classical.choice
allowed axiom Quot.sound
checked kernel submissions 26656
GP.gilbert_pollak: 26739 dependencies (inclusive), axioms #[propext, Quot.sound, Classical.choice]
GP.gilbert_pollak_standard: 27521 dependencies (inclusive), axioms #[propext, Quot.sound, Classical.choice]
GP.gilbert_pollak_library: 27530 dependencies (inclusive), axioms #[propext, Quot.sound, Classical.choice]
kernel replay complete

end=2026-12-13T05:42:31Z
exit_code=0
```

### `logs/clean-everything.log`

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

### `logs/clean-deps.log`

```text
cwd=/workspace/work/full/runs/all.Rbvu49nJ/clean
start=2026-12-13T05:44:04Z
$ lake env lean --trust=0 -DwarningAsError=true -s 131072 --run audit/Dependencies.lean /workspace/work/full/runs/all.Rbvu49nJ/tables 
GP.gilbert_pollak	26739	#[propext, Quot.sound, Classical.choice]
GP.gilbert_pollak_standard	27521	#[propext, Quot.sound, Classical.choice]
GP.gilbert_pollak_library	27530	#[propext, Quot.sound, Classical.choice]
mathlib-only statement component OrdinaryGilbertPollak._proof_3
mathlib-only statement component OrdinaryGilbertPollak
mathlib-only statement component OrdinaryGilbertPollak._proof_1
mathlib-only statement component OrdinaryGilbertPollak._proof_2
OrdinaryGilbertPollak	15080	#[propext, Quot.sound, Classical.choice]
GP.geometric_contact	26658	#[propext, Quot.sound, Classical.choice]
GP.S_eq_geometric_inf	16216	#[propext, Quot.sound, Classical.choice]
GP.Ultra.H_eq_integral	29583	#[propext, Quot.sound, Classical.choice]
GP.Ultra.p_eq_integral	29588	#[propext, Quot.sound, Classical.choice]
GP.Standard.M_isLeast	17136	#[propext, Quot.sound, Classical.choice]
GP.geoUltra_H_eq_M	15613	#[propext, Quot.sound, Classical.choice]
GP.tight_iff_standard	17195	#[propext, Quot.sound, Classical.choice]
GP.network	26545	#[propext, Quot.sound, Classical.choice]
GP135.Tree.section5_boundary	16432	#[propext, Quot.sound, Classical.choice]
modules=3603, local modules=73, local logical=1465
main local=1110, union=34149, direct edges=718079
compiler entries outside logical closure=323, axioms=#[propext, Quot.sound, Classical.choice]

end=2026-12-13T05:45:19Z
exit_code=0
```

### `logs/clean-project.log`

```text
cwd=/workspace/work/full/runs/all.Rbvu49nJ/clean
start=2026-12-13T05:40:46Z
$ lake env lean --trust=0 -DwarningAsError=true -s 131072 --run audit/Replay.lean project /workspace/work/full/runs/all.Rbvu49nJ/clean-project.txt 
inspecting 3603 imported modules
nonlogical compiler entry excluded: GP135.interp._cstage1
nonlogical compiler entry excluded: GP135.interp._cstage2
nonlogical compiler entry excluded: GP135.Tree.labels._rarg._closed_1._cstage2
nonlogical compiler entry excluded: GP135.Tree.gain._cstage2
nonlogical compiler entry excluded: Multiset.sum._at.GP135.Tree.leafSum._spec_2
nonlogical compiler entry excluded: GP135.Tree.gain._rarg._cstage2
nonlogical compiler entry excluded: Finset.sum._at.GP135.Tree.edgeSum._spec_1
nonlogical compiler entry excluded: GP135.Tree.nodeSum._cstage1
nonlogical compiler entry excluded: GP135.Tree.edgeSum._rarg._lambda_1._cstage2
nonlogical compiler entry excluded: Finset.biUnion._at.GP135.Tree.labels._spec_1
nonlogical compiler entry excluded: GP135.Tree.leafSum._unsafe_rec
nonlogical compiler entry excluded: Finset.biUnion._at.GP135.Tree.labels._spec_1._cstage2
nonlogical compiler entry excluded: Finset.sum._at.GP135.Tree.edgeSum._spec_1._cstage2
nonlogical compiler entry excluded: GP135.Tree.labels._cstage1
nonlogical compiler entry excluded: GP135.Tree.R._cstage2
nonlogical compiler entry excluded: GP135.Tree.point._cstage2
nonlogical compiler entry excluded: Multiset.sum._at.GP135.Tree.leafSum._spec_2._cstage2
nonlogical compiler entry excluded: GP135.Tree.Separated._unsafe_rec
nonlogical compiler entry excluded: Finset.biUnion._at.GP135.Tree.Delta._spec_1._rarg._cstage2
nonlogical compiler entry excluded: GP135.Tree.leafSum._cstage2
nonlogical compiler entry excluded: GP135.Tree.occurrences._cstage1
nonlogical compiler entry excluded: GP135.Tree.nodeSum._rarg._lambda_1._cstage2
nonlogical compiler entry excluded: Finset.sum._at.GP135.Tree.leafSum._spec_1._cstage2
nonlogical compiler entry excluded: Finset.sum._at.GP135.Tree.nodeSum._spec_1._cstage2
nonlogical compiler entry excluded: Finset.biUnion._at.GP135.Tree.Delta._spec_1
nonlogical compiler entry excluded: GP135.Tree.edgeSum._cstage2
nonlogical compiler entry excluded: Finset.sum._at.GP135.Tree.Delta._spec_2._cstage2
nonlogical compiler entry excluded: GP135.Tree.Delta._rarg._lambda_1._cstage2
nonlogical compiler entry excluded: _private.GP135.Tree.0.GP135.Tree.point.match_1.splitter._cstage2
nonlogical compiler entry excluded: GP135.Tree.occurrences._rarg._cstage2
nonlogical compiler entry excluded: GP135.Tree.Delta._cstage2
nonlogical compiler entry excluded: Finset.biUnion._at.GP135.Tree.Delta._spec_1._cstage2
nonlogical compiler entry excluded: GP135.Tree.Delta._rarg._lambda_2._cstage2
nonlogical compiler entry excluded: GP135.Tree.point._rarg._cstage2
nonlogical compiler entry excluded: Finset.sum._at.GP135.Tree.edgeSum._spec_1._rarg._cstage2
nonlogical compiler entry excluded: GP135.Tree.R._rarg._cstage2
nonlogical compiler entry excluded: GP135.Tree.labels._unsafe_rec
nonlogical compiler entry excluded: _private.GP135.Tree.0.GP135.Tree.point.match_1.splitter._rarg._cstage2
nonlogical compiler entry excluded: GP135.Tree.Delta._rarg._cstage2
nonlogical compiler entry excluded: GP135.Tree.labels._cstage2
nonlogical compiler entry excluded: GP135.Tree.point._cstage1
nonlogical compiler entry excluded: GP135.Tree.R._cstage1
nonlogical compiler entry excluded: Multiset.sum._at.GP135.Tree.leafSum._spec_2._closed_1._cstage2
nonlogical compiler entry excluded: GP135.Tree.labels._rarg._cstage2
nonlogical compiler entry excluded: Finset.sum._at.GP135.Tree.leafSum._spec_1._rarg._cstage2
nonlogical compiler entry excluded: GP135.Tree.occurrences._cstage2
nonlogical compiler entry excluded: Finset.sum._at.GP135.Tree.Delta._spec_2._rarg._cstage2
nonlogical compiler entry excluded: GP135.Tree.point.match_1._cstage1
nonlogical compiler entry excluded: GP135.Tree.edgeSum._rarg._cstage2
nonlogical compiler entry excluded: GP135.Tree.gain._cstage1
nonlogical compiler entry excluded: Finset.sum._at.GP135.Tree.occurrences._spec_1._rarg._closed_1._cstage2
nonlogical compiler entry excluded: GP135.Tree.edgeSum._unsafe_rec
nonlogical compiler entry excluded: Finset.sum._at.GP135.Tree.occurrences._spec_1._rarg._cstage2
nonlogical compiler entry excluded: Finset.biUnion._at.GP135.Tree.labels._spec_1._rarg._cstage2
nonlogical compiler entry excluded: GP135.Tree.nodeSum._cstage2
nonlogical compiler entry excluded: _private.GP135.Tree.0.GP135.Tree.point.match_1.splitter._cstage1
nonlogical compiler entry excluded: Finset.sum._at.GP135.Tree.Delta._spec_2
nonlogical compiler entry excluded: GP135.Tree.nodeSum._rarg._cstage2
nonlogical compiler entry excluded: GP135.Tree.Delta._cstage1
nonlogical compiler entry excluded: GP135.Tree.leafSum._rarg._cstage2
nonlogical compiler entry excluded: GP135.Tree.labels._rarg._lambda_1._cstage2
nonlogical compiler entry excluded: GP135.Tree.nodeSum._unsafe_rec
nonlogical compiler entry excluded: GP135.Tree.length._unsafe_rec
nonlogical compiler entry excluded: Finset.sum._at.GP135.Tree.nodeSum._spec_1._rarg._cstage2
nonlogical compiler entry excluded: GP135.Tree.leafSum._cstage1
nonlogical compiler entry excluded: Finset.sum._at.GP135.Tree.occurrences._spec_1
nonlogical compiler entry excluded: GP135.Tree.occurrences._rarg._lambda_1._cstage2
nonlogical compiler entry excluded: GP135.Tree.Placed._unsafe_rec
nonlogical compiler entry excluded: GP135.Tree.occurrences._unsafe_rec
nonlogical compiler entry excluded: Finset.sum._at.GP135.Tree.occurrences._spec_1._cstage2
nonlogical compiler entry excluded: GP135.Tree.leafSum._rarg._lambda_1._cstage2
nonlogical compiler entry excluded: Finset.sum._at.GP135.Tree.nodeSum._spec_1
nonlogical compiler entry excluded: Finset.sum._at.GP135.Tree.leafSum._spec_1
nonlogical compiler entry excluded: GP135.Tree.edgeSum._cstage1
nonlogical compiler entry excluded: GP.Pin.vertex._cstage2
nonlogical compiler entry excluded: GP.Pin.cost._cstage2
nonlogical compiler entry excluded: GP.Pin.vertex._rarg._cstage2
nonlogical compiler entry excluded: GP.Pin.cost._cstage1
nonlogical compiler entry excluded: GP.Pin.vertex._cstage1
nonlogical compiler entry excluded: GP.Pin.cost._rarg._cstage2
nonlogical compiler entry excluded: Multiset.sub._at.GP.Trial.I._spec_1
nonlogical compiler entry excluded: List.diff._at.GP.Trial.I._spec_2._cstage2
nonlogical compiler entry excluded: GP.Trial.A._cstage1
nonlogical compiler entry excluded: List.filterTR.loop._at.GP.neighbors._spec_3._cstage2
nonlogical compiler entry excluded: Finset.filter._at.GP.neighbors._spec_5._rarg._cstage2
nonlogical compiler entry excluded: Finset.filter._at.GP.neighbors._spec_1._rarg._cstage2
nonlogical compiler entry excluded: Array.foldrMUnsafe.fold._at.GP.Trial.I._spec_4
nonlogical compiler entry excluded: GP.neighbors._cstage1
nonlogical compiler entry excluded: Array.foldrMUnsafe.fold._at.GP.Trial.I._spec_4._cstage2
nonlogical compiler entry excluded: GP.Trial.A._rarg._lambda_1._cstage2
nonlogical compiler entry excluded: Finset.sum._at.GP.Trial.R._spec_1
nonlogical compiler entry excluded: Finset.sum._at.GP.Trial.R._spec_1._closed_1._cstage2
nonlogical compiler entry excluded: Finset.sum._at.GP.Trial.R._spec_1._cstage2
nonlogical compiler entry excluded: GP.Trial.I._rarg._cstage2
nonlogical compiler entry excluded: Finset.image._at.GP.neighbors._spec_4._cstage2
nonlogical compiler entry excluded: Finset.image._at.GP.neighbors._spec_4._rarg._cstage2
nonlogical compiler entry excluded: GP.Trial.R._cstage2
nonlogical compiler entry excluded: List.filterTR.loop._at.GP.neighbors._spec_3
nonlogical compiler entry excluded: List.filterTR.loop._at.GP.neighbors._spec_7._cstage2
nonlogical compiler entry excluded: Finset.image._at.GP.neighbors._spec_8._cstage2
nonlogical compiler entry excluded: GP.Trial.k._rarg._cstage2
nonlogical compiler entry excluded: GP.neighbors._rarg._cstage2
nonlogical compiler entry excluded: GP.Trial.I._cstage2
nonlogical compiler entry excluded: GP.Trial.k._cstage1
nonlogical compiler entry excluded: Finset.filter._at.GP.neighbors._spec_5
nonlogical compiler entry excluded: Finset.filter._at.GP.neighbors._spec_1
nonlogical compiler entry excluded: GP.neighbors._cstage2
nonlogical compiler entry excluded: GP.neighbors._rarg._closed_1._cstage2
nonlogical compiler entry excluded: List.filterTR.loop._at.GP.neighbors._spec_7
nonlogical compiler entry excluded: Finset.image._at.GP.neighbors._spec_8
nonlogical compiler entry excluded: GP.neighbors._rarg._closed_2._cstage2
nonlogical compiler entry excluded: GP.neighbors._rarg._lambda_2._cstage2
nonlogical compiler entry excluded: Multiset.filter._at.GP.neighbors._spec_2
nonlogical compiler entry excluded: GP.Trial.R._rarg._cstage2
nonlogical compiler entry excluded: List.eraseTR.go._at.GP.Trial.I._spec_3
nonlogical compiler entry excluded: Multiset.filter._at.GP.neighbors._spec_2._cstage2
nonlogical compiler entry excluded: List.filterTR.loop._at.GP.neighbors._spec_7._rarg._cstage2
nonlogical compiler entry excluded: GP.Trial.A._cstage2
nonlogical compiler entry excluded: Finset.image._at.GP.neighbors._spec_8._rarg._cstage2
nonlogical compiler entry excluded: List.diff._at.GP.Trial.I._spec_2
nonlogical compiler entry excluded: Multiset.filter._at.GP.neighbors._spec_6
nonlogical compiler entry excluded: GP.neighbors._rarg._lambda_1._cstage2
nonlogical compiler entry excluded: Finset.filter._at.GP.neighbors._spec_5._cstage2
nonlogical compiler entry excluded: Finset.filter._at.GP.neighbors._spec_1._cstage2
nonlogical compiler entry excluded: GP.Trial.k._cstage2
nonlogical compiler entry excluded: GP.Trial.I._cstage1
nonlogical compiler entry excluded: Multiset.sub._at.GP.Trial.I._spec_1._cstage2
nonlogical compiler entry excluded: Multiset.filter._at.GP.neighbors._spec_6._rarg._cstage2
nonlogical compiler entry excluded: Finset.image._at.GP.neighbors._spec_4
nonlogical compiler entry excluded: GP.Trial.R._cstage1
nonlogical compiler entry excluded: List.filterTR.loop._at.GP.neighbors._spec_3._rarg._cstage2
nonlogical compiler entry excluded: Multiset.filter._at.GP.neighbors._spec_2._rarg._cstage2
nonlogical compiler entry excluded: List.diff._at.GP.Trial.I._spec_2._closed_1._cstage2
nonlogical compiler entry excluded: GP.Trial.A._rarg._cstage2
nonlogical compiler entry excluded: List.eraseTR.go._at.GP.Trial.I._spec_3._cstage2
nonlogical compiler entry excluded: GP.Trial.R._rarg._lambda_1._cstage2
nonlogical compiler entry excluded: Multiset.filter._at.GP.neighbors._spec_6._cstage2
nonlogical compiler entry excluded: Array.foldrMUnsafe.fold._at.GP.remap._spec_8._rarg._cstage2
nonlogical compiler entry excluded: GP.remap._cstage1
nonlogical compiler entry excluded: Finset.filter._at.GP.rest._spec_1
nonlogical compiler entry excluded: GP.crush._cstage2
nonlogical compiler entry excluded: Finset.image._at.GP.remap._spec_1
nonlogical compiler entry excluded: List.filterTR.loop._at.GP.rest._spec_3._rarg._closed_1._cstage2
nonlogical compiler entry excluded: List.dedup._at.GP.remap._spec_4
nonlogical compiler entry excluded: Array.foldrMUnsafe.fold._at.GP.remap._spec_7._cstage2
nonlogical compiler entry excluded: List.dedup._at.GP.remap._spec_4._cstage2
nonlogical compiler entry excluded: List.foldrTR._at.GP.remap._spec_6
nonlogical compiler entry excluded: Finset.image._at.GP.remap._spec_1._cstage2
nonlogical compiler entry excluded: GP.otherEnd._rarg._cstage2
nonlogical compiler entry excluded: GP.rest._cstage1
nonlogical compiler entry excluded: Finset.filter._at.GP.rest._spec_1._cstage2
nonlogical compiler entry excluded: List.pwFilter._at.GP.remap._spec_5
nonlogical compiler entry excluded: Multiset.filter._at.GP.rest._spec_2._cstage2
nonlogical compiler entry excluded: Multiset.toFinset._at.GP.remap._spec_2._cstage2
nonlogical compiler entry excluded: Multiset.dedup._at.GP.remap._spec_3._cstage2
nonlogical compiler entry excluded: Array.foldrMUnsafe.fold._at.GP.remap._spec_7._rarg._lambda_1._cstage2
nonlogical compiler entry excluded: List.filterTR.loop._at.GP.rest._spec_3._rarg._cstage2
nonlogical compiler entry excluded: GP.remap._cstage2
nonlogical compiler entry excluded: GP.crush._cstage1
nonlogical compiler entry excluded: Finset.filter._at.GP.rest._spec_1._rarg._cstage2
nonlogical compiler entry excluded: List.foldrTR._at.GP.remap._spec_6._cstage2
nonlogical compiler entry excluded: GP.otherEnd._cstage1
nonlogical compiler entry excluded: Array.foldrMUnsafe.fold._at.GP.remap._spec_7
nonlogical compiler entry excluded: GP.remap._rarg._cstage2
nonlogical compiler entry excluded: List.pwFilter._at.GP.remap._spec_5._cstage2
nonlogical compiler entry excluded: GP.rest._cstage2
nonlogical compiler entry excluded: Multiset.dedup._at.GP.remap._spec_3
nonlogical compiler entry excluded: Multiset.toFinset._at.GP.remap._spec_2
nonlogical compiler entry excluded: List.pwFilter._at.GP.remap._spec_5._rarg._cstage2
nonlogical compiler entry excluded: GP.rest._rarg._cstage2
nonlogical compiler entry excluded: List.filterTR.loop._at.GP.rest._spec_3._cstage2
nonlogical compiler entry excluded: Multiset.filter._at.GP.rest._spec_2._rarg._cstage2
nonlogical compiler entry excluded: Multiset.dedup._at.GP.remap._spec_3._rarg._cstage2
nonlogical compiler entry excluded: Multiset.toFinset._at.GP.remap._spec_2._rarg._cstage2
nonlogical compiler entry excluded: GP.remap._rarg._lambda_1._cstage2
nonlogical compiler entry excluded: List.dedup._at.GP.remap._spec_4._rarg._cstage2
nonlogical compiler entry excluded: Finset.image._at.GP.remap._spec_1._rarg._cstage2
nonlogical compiler entry excluded: GP.otherEnd._cstage2
nonlogical compiler entry excluded: Array.foldrMUnsafe.fold._at.GP.remap._spec_7._rarg._cstage2
nonlogical compiler entry excluded: Array.foldrMUnsafe.fold._at.GP.remap._spec_8
nonlogical compiler entry excluded: GP.crush._rarg._cstage2
nonlogical compiler entry excluded: Array.foldrMUnsafe.fold._at.GP.remap._spec_8._cstage2
nonlogical compiler entry excluded: List.filterTR.loop._at.GP.rest._spec_3._rarg._closed_2._cstage2
nonlogical compiler entry excluded: Multiset.filter._at.GP.rest._spec_2
nonlogical compiler entry excluded: List.foldrTR._at.GP.remap._spec_6._rarg._cstage2
nonlogical compiler entry excluded: List.filterTR.loop._at.GP.rest._spec_3
nonlogical compiler entry excluded: Finset.sum._at.GP.MST.length._spec_1
nonlogical compiler entry excluded: Finset.sum._at.GP.MST.length._spec_1._cstage2
nonlogical compiler entry excluded: GP.MST.weight._cstage1
nonlogical compiler entry excluded: GP.MST.length._cstage2
nonlogical compiler entry excluded: GP.MST.weight._rarg._cstage2
nonlogical compiler entry excluded: GP.MST.weight._cstage2
nonlogical compiler entry excluded: GP.MST.length._rarg._cstage2
nonlogical compiler entry excluded: GP.MST.length._cstage1
nonlogical compiler entry excluded: Finset.sum._at.GP.MST.length._spec_1._rarg._cstage2
nonlogical compiler entry excluded: Finset.sum._at.GP.MST.length._spec_1._rarg._closed_1._cstage2
nonlogical compiler entry excluded: GP.Scheme.make._elambda_4._cstage1
nonlogical compiler entry excluded: GP.Scheme.make._cstage1
nonlogical compiler entry excluded: GP.Scheme.left._cstage1
nonlogical compiler entry excluded: GP.Scheme.make._elambda_3._cstage1
nonlogical compiler entry excluded: GP.Scheme.right._rarg._cstage2
nonlogical compiler entry excluded: GP.Scheme.make._elambda_1._cstage2
nonlogical compiler entry excluded: GP.Scheme.right._cstage1
nonlogical compiler entry excluded: GP.Scheme.make._elambda_2._cstage2
nonlogical compiler entry excluded: GP.Scheme.make._elambda_4
nonlogical compiler entry excluded: GP.Scheme.make._elambda_4._cstage2
nonlogical compiler entry excluded: GP.Scheme.make._elambda_4._rarg._cstage2
nonlogical compiler entry excluded: GP.Scheme.make._elambda_2._rarg._cstage2
nonlogical compiler entry excluded: GP.Scheme.right._cstage2
nonlogical compiler entry excluded: GP.Scheme.make._cstage2
nonlogical compiler entry excluded: GP.Scheme.make._elambda_2
nonlogical compiler entry excluded: GP.Scheme.make._rarg._cstage2
nonlogical compiler entry excluded: GP.Scheme.make._elambda_3
nonlogical compiler entry excluded: GP.Scheme.left._cstage2
nonlogical compiler entry excluded: GP.Scheme.make._elambda_3._cstage2
nonlogical compiler entry excluded: GP.Scheme.make._elambda_1._cstage1
nonlogical compiler entry excluded: GP.Scheme.make._elambda_1
nonlogical compiler entry excluded: GP.Scheme.make._elambda_3._rarg._cstage2
nonlogical compiler entry excluded: GP.Scheme.left._rarg._cstage2
nonlogical compiler entry excluded: GP.Scheme.make._elambda_2._cstage1
nonlogical compiler entry excluded: GP.Pin.rev._cstage1
nonlogical compiler entry excluded: GP.Pin.rev._rarg._cstage2
nonlogical compiler entry excluded: GP.Pin.rev._cstage2
nonlogical compiler entry excluded: GP.Trial.usedEnds._rarg._lambda_1._cstage2
nonlogical compiler entry excluded: GP.Trial.Valid.scheme._elambda_2._cstage1
nonlogical compiler entry excluded: GP.Trial.Valid.scheme._elambda_1._cstage1
nonlogical compiler entry excluded: GP.Trial.usedEnds._rarg._lambda_2._cstage2
nonlogical compiler entry excluded: Finset.image._at.GP.Trial.usedEnds._spec_2._rarg._cstage2
nonlogical compiler entry excluded: GP.Trial.usedEnds._cstage2
nonlogical compiler entry excluded: GP.Trial.Valid.scheme._cstage2
nonlogical compiler entry excluded: Finset.image._at.GP.Trial.usedEnds._spec_1
nonlogical compiler entry excluded: GP.Trial.Valid.scheme._elambda_1
nonlogical compiler entry excluded: GP.Trial.Valid.scheme._elambda_2
nonlogical compiler entry excluded: Finset.image._at.GP.Trial.usedEnds._spec_2
nonlogical compiler entry excluded: GP.Trial.Valid.scheme._elambda_2._cstage2
nonlogical compiler entry excluded: Finset.image._at.GP.Trial.usedEnds._spec_2._cstage2
nonlogical compiler entry excluded: Finset.image._at.GP.Trial.usedEnds._spec_1._cstage2
nonlogical compiler entry excluded: GP.Trial.Valid.scheme._elambda_1._cstage2
nonlogical compiler entry excluded: Finset.image._at.GP.Trial.usedEnds._spec_1._rarg._cstage2
nonlogical compiler entry excluded: GP.Trial.Valid.scheme._elambda_1._rarg._cstage2
nonlogical compiler entry excluded: GP.Trial.Valid.scheme._rarg._cstage2
nonlogical compiler entry excluded: GP.Trial.usedEnds._rarg._cstage2
nonlogical compiler entry excluded: GP.Trial.usedEnds._cstage1
nonlogical compiler entry excluded: GP.Trial.Valid.scheme._cstage1
nonlogical compiler entry excluded: GP.Trial.Valid.scheme._elambda_2._rarg._cstage2
nonlogical compiler entry excluded: _private.GP.ChordCore.0.GP.shifted._rarg._cstage2
nonlogical compiler entry excluded: _private.GP.ChordCore.0.GP.shifted._cstage1
nonlogical compiler entry excluded: _private.GP.ChordCore.0.GP.shifted._cstage2
nonlogical compiler entry excluded: GP.Cut.rod._closed_1._cstage2
nonlogical compiler entry excluded: GP.Cut.rod._closed_2._cstage2
nonlogical compiler entry excluded: GP.Cut.rod._cstage2
nonlogical compiler entry excluded: GP.Cut.rod._cstage1
nonlogical compiler entry excluded: GP.Trial.charge._cstage1
nonlogical compiler entry excluded: GP.Trial.payable._cstage2
nonlogical compiler entry excluded: GP.Trial.charge._rarg._cstage2
nonlogical compiler entry excluded: GP.Trial.charge._cstage2
nonlogical compiler entry excluded: GP.Trial.payable._rarg._cstage2
nonlogical compiler entry excluded: GP.Trial.payable._cstage1
nonlogical compiler entry excluded: Finset.erase._at.GP.Fork.keep._spec_1
nonlogical compiler entry excluded: List.elem._at.GP.Fork.rods._spec_2
nonlogical compiler entry excluded: Array.foldrMUnsafe.fold._at.GP.Fork.keep._spec_4._cstage2
nonlogical compiler entry excluded: Multiset.ndinsert._at.GP.Fork.rods._spec_1._cstage2
nonlogical compiler entry excluded: GP.Fork.keep._cstage1
nonlogical compiler entry excluded: GP.Fork.rods._cstage1
nonlogical compiler entry excluded: Multiset.erase._at.GP.Fork.keep._spec_2._closed_1._cstage2
nonlogical compiler entry excluded: Finset.erase._at.GP.Fork.keep._spec_1._cstage2
nonlogical compiler entry excluded: List.elem._at.GP.Fork.rods._spec_2._cstage2
nonlogical compiler entry excluded: List.eraseTR.go._at.GP.Fork.keep._spec_3
nonlogical compiler entry excluded: List.eraseTR.go._at.GP.Fork.keep._spec_3._cstage2
nonlogical compiler entry excluded: GP.Fork.keep._cstage2
nonlogical compiler entry excluded: GP.Fork.rods._cstage2
nonlogical compiler entry excluded: List.eraseTR.go._at.GP.Fork.keep._spec_3._closed_1._cstage2
nonlogical compiler entry excluded: Array.foldrMUnsafe.fold._at.GP.Fork.keep._spec_4
nonlogical compiler entry excluded: Multiset.erase._at.GP.Fork.keep._spec_2
nonlogical compiler entry excluded: Multiset.erase._at.GP.Fork.keep._spec_2._cstage2
nonlogical compiler entry excluded: Multiset.ndinsert._at.GP.Fork.rods._spec_1
nonlogical compiler entry excluded: GP.Motion.cross._cstage2
nonlogical compiler entry excluded: GP.Motion.spin._cstage1
nonlogical compiler entry excluded: GP.Motion.spin._closed_1._cstage2
nonlogical compiler entry excluded: GP.Motion.spin._closed_2._cstage2
nonlogical compiler entry excluded: GP.Motion.spin._cstage2
nonlogical compiler entry excluded: GP.Motion.cross._cstage1
nonlogical compiler entry excluded: GP.Pin.slide._cstage1
nonlogical compiler entry excluded: GP.Pin.slide._cstage2
nonlogical compiler entry excluded: GP.Pin.slide._rarg._cstage2
nonlogical compiler entry excluded: GP.Motion.evalPlane._cstage2
nonlogical compiler entry excluded: GP.Motion.evalPlane._rarg._cstage2
nonlogical compiler entry excluded: GP.Motion.evalPlane._cstage1
nonlogical compiler entry excluded: GP.Motion.across._cstage1
nonlogical compiler entry excluded: GP.Motion.across._cstage2
nonlogical compiler entry excluded: GP.Trial.baseCost._cstage1
nonlogical compiler entry excluded: GP.Trial.unitAt._cstage1
nonlogical compiler entry excluded: GP.Trial.moveAt._cstage2
nonlogical compiler entry excluded: GP.Trial.baseCost._cstage2
nonlogical compiler entry excluded: GP.Trial.baseCost._rarg._cstage2
nonlogical compiler entry excluded: GP.Trial.moveAt._cstage1
nonlogical compiler entry excluded: GP.Trial.unitAt._cstage2
nonlogical compiler entry excluded: GP.Wind.outer._cstage1
nonlogical compiler entry excluded: GP.Wind.outer._elambda_1._cstage1
nonlogical compiler entry excluded: GP.Wind.outer._rarg._cstage2
nonlogical compiler entry excluded: GP.Wind.outer._cstage2
nonlogical compiler entry excluded: GP.Wind.outer._elambda_1
nonlogical compiler entry excluded: GP.Wind.outer._elambda_1._cstage2
nonlogical compiler entry excluded: GP.Standard.forget._rarg._cstage2
nonlogical compiler entry excluded: GP.Standard.graph._cstage1
nonlogical compiler entry excluded: GP.Standard.forget._cstage2
nonlogical compiler entry excluded: GP.Standard.graph._cstage2
nonlogical compiler entry excluded: GP.Standard.forget._cstage1
nonlogical compiler entry excluded: GP135.Witness.test._cstage1
nonlogical compiler entry excluded: GP135.Witness.test._closed_1._cstage2
nonlogical compiler entry excluded: abs._at.GP135.Witness.K._spec_2._rarg._cstage2
nonlogical compiler entry excluded: abs._at.GP135.Witness.K._spec_1
nonlogical compiler entry excluded: abs._at.GP135.Witness.K._spec_3._rarg._cstage2
nonlogical compiler entry excluded: GP135.Witness.K._cstage2
nonlogical compiler entry excluded: abs._at.GP135.Witness.K._spec_3._cstage2
nonlogical compiler entry excluded: GP135.Witness.test._cstage2
nonlogical compiler entry excluded: abs._at.GP135.Witness.K._spec_2
nonlogical compiler entry excluded: abs._at.GP135.Witness.K._spec_2._cstage2
nonlogical compiler entry excluded: abs._at.GP135.Witness.K._spec_1._cstage2
nonlogical compiler entry excluded: abs._at.GP135.Witness.K._spec_1._rarg._cstage2
nonlogical compiler entry excluded: abs._at.GP135.Witness.K._spec_3
nonlogical compiler entry excluded: GP135.Witness.test._closed_2._cstage2
nonlogical compiler entry excluded: GP135.Witness.K._cstage1
selected 73 local modules
replaying 1465 declarations, base imports = 3530, trustLevel = 0
checked kernel submissions 1412
GP.gilbert_pollak: 26739 dependencies (inclusive), axioms #[propext, Quot.sound, Classical.choice]
GP.gilbert_pollak_standard: 27521 dependencies (inclusive), axioms #[propext, Quot.sound, Classical.choice]
GP.gilbert_pollak_library: 27530 dependencies (inclusive), axioms #[propext, Quot.sound, Classical.choice]
kernel replay complete

end=2026-12-13T05:41:21Z
exit_code=0
```

## 2　输入、依赖、干净重建及题意

### `logs/inputs.log`

```text
cwd=/workspace/work/full
start=2026-12-13T05:29:55Z
$ python3 audit/check_lock.py --inputs 
135 28415 07142040b2576914690eb324716cbcd1669e984d7a3389c6abc1b227af84974d
178 35843 2a42b6075973d283487a9fa0217bce65e79d077d2c0d017298fae0cdfd736cc2
prior 144559 277c6b9942f87c56d3d679bba76d7b74b7654f13bd875016b7681efee9f1a952
All 76 prior payloads checked, reused verbatim: lean-toolchain, lake-manifest.json, GP135.lean, GP135/Geometry.lean, GP135/Rules.lean, GP135/Tree.lean, GP135/Witness.lean
55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea lean-toolchain
a34ffe4769c70c16ef8e6baac5e85cdf839d07395e71d2c5cebe039083da1cfe lakefile.toml
af2c0fd99eb39179aeb1302055b5af8f21dfd3e2828a61af01a9e09b38695a82 lake-manifest.json
358564158a411557bc9906dd5dee4f09d5d7d401a2946f92212737f69c51f0cd GP/Attach.lean
e0b207434675dacae3f304d8c0e979d51b8d50f1c6fb84d9bebf1697621b241f GP/Avoid.lean
10336224566c283b0705b3fb5caf66ffceebf655faee18f91f8c6643d4150416 GP/Base.lean
6f64f0b4b25194852a2d65b8aec5d9c1e0fd2aeaaeab58388f8c85464fcaba0f GP/Center.lean
1e44509d80e63a09af19de73885a35fcb3061a3aee118a3d5a9a1ac75e600830 GP/Chord.lean
b3d367aae6a000b9194703281af386eb7a1e1d3f367ade47f9122cff2776c91a GP/ChordCore.lean
81e1841cc01e4c82b22826402346aad5812ea1a791af4f0701083286299d1bff GP/ChordVertex.lean
e7a9f3906575fc49c5c52feef84d89b7b97310b23efae89cbbeff9e88c76eabc GP/Contact.lean
bfbc5edc10b0f985455956d6a18977524ed78746e91e20b7b53780286fc9edcb GP/Cut.lean
d36f0eba7a70ebfdc8935e0ce25cca8d3f7b3b1d3405f503adf0ce5f311ac1db GP/CutBranches.lean
9bc7cca9c87a9238a8ce79461e5741ca0ac36f18b0bf07186b939c39c3081c1b GP/CutFees.lean
e92ae1b7dcda3c73a517af204bebac9901a012a9b2001621bd19cd8af27b88b9 GP/CutGraph.lean
6dc0e66d42104e9f953e8e8a950d64571eb4405791185c04565121f99c15a470 GP/CutTree.lean
72ff2d7a3cad30af01cd3fd23a1bdf95c56bfcd4737274f381e3a5bdd83a4753 GP/Faces.lean
3767532999b7069a98c4cbd803512dc87bd0f1398107de708bd32e87e7a8426d GP/FacesBase.lean
c9a50a2c2358cc600a2b59ce1d2118b4c5a6d9bcd25acd92b1fb7c0d9b4d1fdf GP/FacesCount.lean
6565a744de469f42eaedc06169090592883c2297bf713706e3404a9c21cceeec GP/FacesLocal.lean
7b894c9b93e3fbe37026fa494248977c22741071b490d7e388e01bcee7fd6027 GP/FacesRank.lean
f127b2377524b808f2de5085af84e4b048c7cd3ad0ee6f1013f33e2f62d26932 GP/FacesVertex.lean
a0cb9ac886b24a7c113757e1a60e913a6ff126dda5b63d995953e6091ca7fd5f GP/Fees.lean
887f3039bc378473c1cd01e4917f243d2aad9d0c45dbadeb96f8877a41917093 GP/Fork.lean
6d081062f8a4cef8b80214d32460db8039e76b2089382e46c04d72a9b5a0930e GP/Geometric.lean
34aaabb1a46da2656fb31e470707d2aa93347f86dc618296759a8c07dbd4495a GP/GeometricInf.lean
7800a62f2a4088c023e1a34d1569572894290d047272ba07ed7403330d6b8f0a GP/Hull.lean
c90b9cf08285ee498d6f182cdb35bc223275368fecee00e46bd5b5d928572dbe GP/HullBoundary.lean
1448d7e602bf9e04cd9039d3dea6921e14e9eec9775b22be62ee73b8af619861 GP/HullPlaced.lean
b3cce67003bca52be254879bb6ae2408d59d2f2f5cf5a660543a20b70402f367 GP/HullPlane.lean
d2956147ce6c12c64d62a9b4fee7319d60958808b96e731a5d2d2134439590d9 GP/HullReduction.lean
71111a6bcdef524b5d8e68b8fc82dc4a663ca9e6352192eec753f6f947b9cde2 GP/HullSide.lean
5ae2df9dd02f3f913de743f09d29a876b4488530ccab477c298a229b7a38cb06 GP/HullTriangle.lean
73ee8ef5e048867e3883a419c4d63cefde4371048e351679d0857b7914bcb45e GP/Interior.lean
819c8796f4127fcb95a6cb1ea0376d7b7a2291a0487411992ca19f4361b2fb5f GP/InteriorBody.lean
0f6fc73c3a3c4449701f6424518798ad76069dead1eceec8acc24900fd2bbe0b GP/InteriorGraph.lean
7af55bbbe302001d7aee20d688e0e5086b35cd4717d88c309f3b12b3fbbed8d3 GP/Layers.lean
ef951a8f507bbaa61984fafd6f5a9e009383903080894be17039e6d62a9b6e78 GP/LayersIntegral.lean
7cc244e923c2fe336007e9e8e9f655f702c65c11761eb7565663c15b6bcd1d37 GP/MST.lean
d4129cd870123b985f986e4002669182d225413f0e694f891847b5e1186daa27 GP/MSTCount.lean
8473177769a76d30c3b084a9041c85c457b8b42ff6a25c775ecebfb0ced609a0 GP/MSTExchange.lean
fabb4e96d48c0e3ffc22d7f70335deb1a120c5f96f1a6ee61e4965dde71e08cb GP/MSTGraph.lean
b1afe5c960683227c642152d42e9842bb67f1444661395d8f468a14c4d3ec949 GP/MSTMinimum.lean
e8f84e232111f0470398f30768fc743a8092bd329e0b5865fdc023c8b15cd6cc GP/MSTPath.lean
9e6e3892a8a0ca3249655b32001d2982365a219404b0e0de545f59d85729ec48 GP/MSTTree.lean
5990d47d07f35ba64967515bf9c28910ab51ee25979282b5f5ac20aae381cbfe GP/Motion.lean
c6817470718658d113e696590a3c3f8af63483a80721df1b44218e3597c35a39 GP/MotionBalance.lean
28687abcdc7d4e636066ae7b416a0af840cfea9a3cc47595c1c2b1b88a693526 GP/MotionBasic.lean
3be0aa2bbb8f7198aba92857693ad83796e9830799b580a784955b7b13855135 GP/MotionReady.lean
c977f77f4cf65357ad1cbe27cdfd020518a694056d7bccb2c2bbd027e7f92158 GP/MotionSlope.lean
5e5c3efcfa9fdbaa035f8d5c7e2caa60ffd9e23cee1934e54b35476350529200 GP/MotionTrial.lean
9ca0f3e84a71cdb02a98016b58cb89f5be9bcae53b1dbe52cb32f76ed09b2374 GP/Network.lean
69bd27579b26c4d9819dc5208b170612b5ee9132823d8fb0a1b80daa5aa3b01b GP/Planar.lean
7759b6d6cc03f37bf5b3fa93657a68504a8f6b354a4b65eae3b889e93a6f8796 GP/Problem.lean
0bd3fae925859b98324dc4922f33168b7f02d728741c4c7d7092e05fac6cde1c GP/Rank.lean
3d05746050b29e1985c2fe35df90bbe07c7042e0548d41cc1068d19c80d67b9e GP/Real.lean
9d5b1b35392ffed53d7011bb252332dc17bf4a22cb75f359da4e3cdd274c65af GP/Reduce.lean
75299d3daf2dcaef12e48cd79070262e1273b285e43794d147b5c7613316b7e5 GP/Rename.lean
3f54409e454bacdebe76f7176f3d1cafaab3b6076aa76873380fad8645ec5441 GP/Rod.lean
ae7883b20a705c820e893c0deca995146866aaae908dc45f6b52b41d7611f42e GP/Scheme.lean
fffa191fd97bc01a7be69a9f2cd3708c899aaebbb5f0fe9c1cfa3414d22acb96 GP/Select.lean
7d7a3d1bbc19aca123079bb3836bd0abe0d758b7308f12c31f3b54b798ebfad9 GP/Standard.lean
f49a552e1d32e3e0ae2a5e0bb456e4adacef6229b20724d62d606e6a2601e4cd GP/Star.lean
51e4a51a30cfcdb60e9a22c7b8bd1c305d1bf222a934d0541cd422697b7d5fc1 GP/Surgery.lean
2db790b8b2e3559cb364c920245278ea4a804859126c1088efa9ca0840d87a7c GP/TightMST.lean
30be1a122605af5c77708ad9b8d05753ff0b80818042f899a00cead03822ec17 GP/Trial.lean
bcab94ef5880b56b1122e79fc2bbc95584cc369eb4e5eb50c3303d432119ef96 GP/Trim.lean
07ea4160e81ec79e2551fa40ddbb1fb7544ba984a9c3f15f4800afbc4161bc32 GP/Wind.lean
eed415fe77ee6ec6954b7f4892f6ec715c640b8dd151042a8d54c38b31fca402 GP/WindPlane.lean
d73667ab137b46a0213ce9ac840e047bf9e6fe498c79ab9fcfb50459f69a96f8 GP/WindStep.lean
cdc09cd4d53ff26e4f50902b92e08fe72334a840f13c1cc0848b0534c0809697 GP.lean
4b5bc39032093bc7c740a6f07cb70dd361a85a8f1bb0e10c70ca85b5cee7375c GP135/Geometry.lean
d8b495d22f91c20ff064518ae706ebbc9768a8cc724c1391e2cfa2c8ac9ab207 GP135/Rules.lean
69420af9cf0024fb91542a450c0dd27a549d929d7a744402ade436a98c1631fe GP135/Tree.lean
17d9aadd13f32cd46a270875c71831ae3d6d3f62569c2d91d9e278a9d54d0229 GP135/Witness.lean
11747086193874a25cda772fedb3dca7af650200da56de559cf337c643189e93 GP135.lean
Proof sources: 73 Source scan OK

end=2026-12-13T05:29:55Z
exit_code=0
```

### `logs/main-build.log`

```text
cwd=/workspace/work/full
start=2026-12-13T05:29:55Z
$ lake build 
Build completed successfully.

end=2026-12-13T05:29:56Z
exit_code=0
```

### `logs/clean-stage.log`

```text
cwd=/workspace/work/full
start=2026-12-13T05:30:15Z
$ python3 audit/stage.py stage /workspace/work/full/runs/all.Rbvu49nJ/clean 
Original /workspace/work/full 
Comparison /workspace/work/full/runs/all.Rbvu49nJ/clean
Pinned packages /workspace/work/GP135/.lake/packages
358564158a411557bc9906dd5dee4f09d5d7d401a2946f92212737f69c51f0cd GP/Attach.lean
e0b207434675dacae3f304d8c0e979d51b8d50f1c6fb84d9bebf1697621b241f GP/Avoid.lean
10336224566c283b0705b3fb5caf66ffceebf655faee18f91f8c6643d4150416 GP/Base.lean
6f64f0b4b25194852a2d65b8aec5d9c1e0fd2aeaaeab58388f8c85464fcaba0f GP/Center.lean
1e44509d80e63a09af19de73885a35fcb3061a3aee118a3d5a9a1ac75e600830 GP/Chord.lean
b3d367aae6a000b9194703281af386eb7a1e1d3f367ade47f9122cff2776c91a GP/ChordCore.lean
81e1841cc01e4c82b22826402346aad5812ea1a791af4f0701083286299d1bff GP/ChordVertex.lean
e7a9f3906575fc49c5c52feef84d89b7b97310b23efae89cbbeff9e88c76eabc GP/Contact.lean
bfbc5edc10b0f985455956d6a18977524ed78746e91e20b7b53780286fc9edcb GP/Cut.lean
d36f0eba7a70ebfdc8935e0ce25cca8d3f7b3b1d3405f503adf0ce5f311ac1db GP/CutBranches.lean
9bc7cca9c87a9238a8ce79461e5741ca0ac36f18b0bf07186b939c39c3081c1b GP/CutFees.lean
e92ae1b7dcda3c73a517af204bebac9901a012a9b2001621bd19cd8af27b88b9 GP/CutGraph.lean
6dc0e66d42104e9f953e8e8a950d64571eb4405791185c04565121f99c15a470 GP/CutTree.lean
72ff2d7a3cad30af01cd3fd23a1bdf95c56bfcd4737274f381e3a5bdd83a4753 GP/Faces.lean
3767532999b7069a98c4cbd803512dc87bd0f1398107de708bd32e87e7a8426d GP/FacesBase.lean
c9a50a2c2358cc600a2b59ce1d2118b4c5a6d9bcd25acd92b1fb7c0d9b4d1fdf GP/FacesCount.lean
6565a744de469f42eaedc06169090592883c2297bf713706e3404a9c21cceeec GP/FacesLocal.lean
7b894c9b93e3fbe37026fa494248977c22741071b490d7e388e01bcee7fd6027 GP/FacesRank.lean
f127b2377524b808f2de5085af84e4b048c7cd3ad0ee6f1013f33e2f62d26932 GP/FacesVertex.lean
a0cb9ac886b24a7c113757e1a60e913a6ff126dda5b63d995953e6091ca7fd5f GP/Fees.lean
887f3039bc378473c1cd01e4917f243d2aad9d0c45dbadeb96f8877a41917093 GP/Fork.lean
6d081062f8a4cef8b80214d32460db8039e76b2089382e46c04d72a9b5a0930e GP/Geometric.lean
34aaabb1a46da2656fb31e470707d2aa93347f86dc618296759a8c07dbd4495a GP/GeometricInf.lean
7800a62f2a4088c023e1a34d1569572894290d047272ba07ed7403330d6b8f0a GP/Hull.lean
c90b9cf08285ee498d6f182cdb35bc223275368fecee00e46bd5b5d928572dbe GP/HullBoundary.lean
1448d7e602bf9e04cd9039d3dea6921e14e9eec9775b22be62ee73b8af619861 GP/HullPlaced.lean
b3cce67003bca52be254879bb6ae2408d59d2f2f5cf5a660543a20b70402f367 GP/HullPlane.lean
d2956147ce6c12c64d62a9b4fee7319d60958808b96e731a5d2d2134439590d9 GP/HullReduction.lean
71111a6bcdef524b5d8e68b8fc82dc4a663ca9e6352192eec753f6f947b9cde2 GP/HullSide.lean
5ae2df9dd02f3f913de743f09d29a876b4488530ccab477c298a229b7a38cb06 GP/HullTriangle.lean
73ee8ef5e048867e3883a419c4d63cefde4371048e351679d0857b7914bcb45e GP/Interior.lean
819c8796f4127fcb95a6cb1ea0376d7b7a2291a0487411992ca19f4361b2fb5f GP/InteriorBody.lean
0f6fc73c3a3c4449701f6424518798ad76069dead1eceec8acc24900fd2bbe0b GP/InteriorGraph.lean
7af55bbbe302001d7aee20d688e0e5086b35cd4717d88c309f3b12b3fbbed8d3 GP/Layers.lean
ef951a8f507bbaa61984fafd6f5a9e009383903080894be17039e6d62a9b6e78 GP/LayersIntegral.lean
7cc244e923c2fe336007e9e8e9f655f702c65c11761eb7565663c15b6bcd1d37 GP/MST.lean
d4129cd870123b985f986e4002669182d225413f0e694f891847b5e1186daa27 GP/MSTCount.lean
8473177769a76d30c3b084a9041c85c457b8b42ff6a25c775ecebfb0ced609a0 GP/MSTExchange.lean
fabb4e96d48c0e3ffc22d7f70335deb1a120c5f96f1a6ee61e4965dde71e08cb GP/MSTGraph.lean
b1afe5c960683227c642152d42e9842bb67f1444661395d8f468a14c4d3ec949 GP/MSTMinimum.lean
e8f84e232111f0470398f30768fc743a8092bd329e0b5865fdc023c8b15cd6cc GP/MSTPath.lean
9e6e3892a8a0ca3249655b32001d2982365a219404b0e0de545f59d85729ec48 GP/MSTTree.lean
5990d47d07f35ba64967515bf9c28910ab51ee25979282b5f5ac20aae381cbfe GP/Motion.lean
c6817470718658d113e696590a3c3f8af63483a80721df1b44218e3597c35a39 GP/MotionBalance.lean
28687abcdc7d4e636066ae7b416a0af840cfea9a3cc47595c1c2b1b88a693526 GP/MotionBasic.lean
3be0aa2bbb8f7198aba92857693ad83796e9830799b580a784955b7b13855135 GP/MotionReady.lean
c977f77f4cf65357ad1cbe27cdfd020518a694056d7bccb2c2bbd027e7f92158 GP/MotionSlope.lean
5e5c3efcfa9fdbaa035f8d5c7e2caa60ffd9e23cee1934e54b35476350529200 GP/MotionTrial.lean
9ca0f3e84a71cdb02a98016b58cb89f5be9bcae53b1dbe52cb32f76ed09b2374 GP/Network.lean
69bd27579b26c4d9819dc5208b170612b5ee9132823d8fb0a1b80daa5aa3b01b GP/Planar.lean
7759b6d6cc03f37bf5b3fa93657a68504a8f6b354a4b65eae3b889e93a6f8796 GP/Problem.lean
0bd3fae925859b98324dc4922f33168b7f02d728741c4c7d7092e05fac6cde1c GP/Rank.lean
3d05746050b29e1985c2fe35df90bbe07c7042e0548d41cc1068d19c80d67b9e GP/Real.lean
9d5b1b35392ffed53d7011bb252332dc17bf4a22cb75f359da4e3cdd274c65af GP/Reduce.lean
75299d3daf2dcaef12e48cd79070262e1273b285e43794d147b5c7613316b7e5 GP/Rename.lean
3f54409e454bacdebe76f7176f3d1cafaab3b6076aa76873380fad8645ec5441 GP/Rod.lean
ae7883b20a705c820e893c0deca995146866aaae908dc45f6b52b41d7611f42e GP/Scheme.lean
fffa191fd97bc01a7be69a9f2cd3708c899aaebbb5f0fe9c1cfa3414d22acb96 GP/Select.lean
7d7a3d1bbc19aca123079bb3836bd0abe0d758b7308f12c31f3b54b798ebfad9 GP/Standard.lean
f49a552e1d32e3e0ae2a5e0bb456e4adacef6229b20724d62d606e6a2601e4cd GP/Star.lean
51e4a51a30cfcdb60e9a22c7b8bd1c305d1bf222a934d0541cd422697b7d5fc1 GP/Surgery.lean
2db790b8b2e3559cb364c920245278ea4a804859126c1088efa9ca0840d87a7c GP/TightMST.lean
30be1a122605af5c77708ad9b8d05753ff0b80818042f899a00cead03822ec17 GP/Trial.lean
bcab94ef5880b56b1122e79fc2bbc95584cc369eb4e5eb50c3303d432119ef96 GP/Trim.lean
07ea4160e81ec79e2551fa40ddbb1fb7544ba984a9c3f15f4800afbc4161bc32 GP/Wind.lean
eed415fe77ee6ec6954b7f4892f6ec715c640b8dd151042a8d54c38b31fca402 GP/WindPlane.lean
d73667ab137b46a0213ce9ac840e047bf9e6fe498c79ab9fcfb50459f69a96f8 GP/WindStep.lean
cdc09cd4d53ff26e4f50902b92e08fe72334a840f13c1cc0848b0534c0809697 GP.lean
4b5bc39032093bc7c740a6f07cb70dd361a85a8f1bb0e10c70ca85b5cee7375c GP135/Geometry.lean
d8b495d22f91c20ff064518ae706ebbc9768a8cc724c1391e2cfa2c8ac9ab207 GP135/Rules.lean
69420af9cf0024fb91542a450c0dd27a549d929d7a744402ade436a98c1631fe GP135/Tree.lean
17d9aadd13f32cd46a270875c71831ae3d6d3f62569c2d91d9e278a9d54d0229 GP135/Witness.lean
11747086193874a25cda772fedb3dca7af650200da56de559cf337c643189e93 GP135.lean
55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea lean-toolchain
af2c0fd99eb39179aeb1302055b5af8f21dfd3e2828a61af01a9e09b38695a82 lake-manifest.json
a34ffe4769c70c16ef8e6baac5e85cdf839d07395e71d2c5cebe039083da1cfe lakefile.toml
c2668ad88f781f2d532ca7105d14faa00e28632109cae04ad4117f73d951d54e replay.sh
17d5fdad21726d8af437cd02dc9e981e60c23b169dbc5d3ffaf106c370101a6a audit/check_lock.py
ecf3b4127e4c4feb72e36e2888dead1161ed4e7316131a2222c7e30fa6cdfb34 audit/make_checks.py
71639066266703b98e1a86ade4525449c34a60102be495f81db2677807602a2e audit/source_check.py
7d861b5ce0c2fefab5cb739e325afbd5876fcb5c8519df965b1ba6c59d55cfaf audit/stage.py
3d8d31586fd0fb9aaa6fddf9e0f2e3c3476a09fd6f7f25c96618d8ed731b28ec audit/verify.py
9312c60cfb18555189e8536429cce65bf005d470ab0be8bf47ff425e223e4502 audit/Check.lean
2ca9fbf40ac29e61f6919a0b2661d43bdd801217319049886b42704e58a21799 audit/Dependencies.lean
ca6566d117fd91c5b3cfda83165397f0190738ba457ceefa2d9b2139d57ab774 audit/Guard.lean
385e93de0034cbe5752df1c54e2ec69ea1aef8d93fd02810302ddd2536e691ea audit/Replay.lean
7e7303ab9865fe1d593afc7dc5cbfed0f4f0c8f41630592c3eb79aaea7675a66 audit/Statement.lean
07142040b2576914690eb324716cbcd1669e984d7a3389c6abc1b227af84974d frozen/135.md
2a42b6075973d283487a9fa0217bce65e79d077d2c0d017298fae0cdfd736cc2 frozen/178.md
277c6b9942f87c56d3d679bba76d7b74b7654f13bd875016b7681efee9f1a952 frozen/prior.md
No local .lake/build or project .olean. Ready to rebuild.

end=2026-12-13T05:30:15Z
exit_code=0
```

### `logs/clean-before.log`

```text
cwd=/workspace/work/full/runs/all.Rbvu49nJ/clean
start=2026-12-13T05:30:15Z
$ ls -la .lake 
total 8
drwx------ 2 agent agent 4096 Dec 13 13:30 .
drwx------ 7 agent agent 4096 Dec 13 13:30 ..
lrwxrwxrwx 1 agent agent   36 Dec 13 13:30 packages -> /workspace/work/GP135/.lake/packages

end=2026-12-13T05:30:15Z
exit_code=0
```

### `logs/clean-build.log`

```text
cwd=/workspace/work/full/runs/all.Rbvu49nJ/clean
start=2026-12-13T05:30:15Z
$ lake build 
✔ [2270/2344] Built GP.Problem
✔ [2271/2344] Built GP135.Geometry
✔ [2272/2344] Built GP135.Rules
✔ [2273/2344] Built GP135.Tree
✔ [2274/2344] Built GP.Base
✔ [2275/2344] Built GP135.Witness
✔ [2276/2344] Built GP.FacesBase
✔ [2277/2344] Built GP.Layers
✔ [2278/2344] Built GP.Star
✔ [2279/2344] Built GP.Planar
✔ [2280/2344] Built GP.MSTTree
✔ [2281/2344] Built GP.Trial
✔ [2282/2344] Built GP135
✔ [2284/2344] Built GP.Fees
✔ [2285/2344] Built GP.WindPlane
✔ [2286/2344] Built GP.ChordVertex
✔ [2287/2344] Built GP.MSTGraph
✔ [2288/2344] Built GP.InteriorGraph
✔ [2289/2344] Built GP.HullPlane
✔ [2290/2344] Built GP.MotionBasic
✔ [2291/2344] Built GP.LayersIntegral
✔ [2292/2344] Built GP.WindStep
✔ [2293/2344] Built GP.Rod
✔ [2294/2344] Built GP.CutGraph
✔ [2295/2344] Built GP.ChordCore
✔ [2296/2344] Built GP.MSTMinimum
✔ [2297/2344] Built GP.MotionTrial
✔ [2298/2344] Built GP.HullSide
✔ [2299/2344] Built GP.Wind
✔ [2300/2344] Built GP.Geometric
✔ [2301/2344] Built GP.InteriorBody
✔ [2302/2344] Built GP.Surgery
✔ [2303/2344] Built GP.CutBranches
✔ [2304/2344] Built GP.Chord
✔ [2305/2344] Built GP.Standard
✔ [2306/2344] Built GP.MSTPath
✔ [2307/2344] Built GP.MotionReady
✔ [2308/2344] Built GP.HullBoundary
✔ [2309/2344] Built GP.FacesLocal
✔ [2310/2344] Built GP.GeometricInf
✔ [2311/2344] Built GP.Interior
✔ [2312/2344] Built GP.Reduce
✔ [2313/2344] Built GP.Rename
✔ [2314/2344] Built GP.CutFees
✔ [2315/2344] Built GP.MSTExchange
✔ [2316/2344] Built GP.HullTriangle
✔ [2317/2344] Built GP.HullPlaced
✔ [2318/2344] Built GP.Rank
✔ [2319/2344] Built GP.Trim
✔ [2320/2344] Built GP.Fork
✔ [2321/2344] Built GP.FacesVertex
✔ [2322/2344] Built GP.Attach
✔ [2323/2344] Built GP.CutTree
✔ [2324/2344] Built GP.Scheme
✔ [2325/2344] Built GP.MSTCount
✔ [2326/2344] Built GP.Cut
✔ [2327/2344] Built GP.Motion
✔ [2328/2344] Built GP.Center
✔ [2329/2344] Built GP.FacesCount
✔ [2330/2344] Built GP.MST
✔ [2331/2344] Built GP.Avoid
✔ [2332/2344] Built GP.Select
✔ [2333/2344] Built GP.MotionBalance
✔ [2334/2344] Built GP.FacesRank
✔ [2335/2344] Built GP.Real
✔ [2336/2344] Built GP.TightMST
✔ [2337/2344] Built GP.MotionSlope
✔ [2338/2344] Built GP.Faces
✔ [2339/2344] Built GP.HullReduction
✔ [2340/2344] Built GP.Hull
✔ [2341/2344] Built GP.Network
✔ [2342/2344] Built GP.Contact
✔ [2343/2344] Built GP
Build completed successfully.

end=2026-12-13T05:32:32Z
exit_code=0
```

### `logs/clean-lock.log`

```text
cwd=/workspace/work/full/runs/all.Rbvu49nJ/clean
start=2026-12-13T05:32:32Z
$ python3 audit/check_lock.py 
135 28415 07142040b2576914690eb324716cbcd1669e984d7a3389c6abc1b227af84974d
178 35843 2a42b6075973d283487a9fa0217bce65e79d077d2c0d017298fae0cdfd736cc2
prior 144559 277c6b9942f87c56d3d679bba76d7b74b7654f13bd875016b7681efee9f1a952
All 76 prior payloads checked, reused verbatim: lean-toolchain, lake-manifest.json, GP135.lean, GP135/Geometry.lean, GP135/Rules.lean, GP135/Tree.lean, GP135/Witness.lean
55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea lean-toolchain
a34ffe4769c70c16ef8e6baac5e85cdf839d07395e71d2c5cebe039083da1cfe lakefile.toml
af2c0fd99eb39179aeb1302055b5af8f21dfd3e2828a61af01a9e09b38695a82 lake-manifest.json
358564158a411557bc9906dd5dee4f09d5d7d401a2946f92212737f69c51f0cd GP/Attach.lean
e0b207434675dacae3f304d8c0e979d51b8d50f1c6fb84d9bebf1697621b241f GP/Avoid.lean
10336224566c283b0705b3fb5caf66ffceebf655faee18f91f8c6643d4150416 GP/Base.lean
6f64f0b4b25194852a2d65b8aec5d9c1e0fd2aeaaeab58388f8c85464fcaba0f GP/Center.lean
1e44509d80e63a09af19de73885a35fcb3061a3aee118a3d5a9a1ac75e600830 GP/Chord.lean
b3d367aae6a000b9194703281af386eb7a1e1d3f367ade47f9122cff2776c91a GP/ChordCore.lean
81e1841cc01e4c82b22826402346aad5812ea1a791af4f0701083286299d1bff GP/ChordVertex.lean
e7a9f3906575fc49c5c52feef84d89b7b97310b23efae89cbbeff9e88c76eabc GP/Contact.lean
bfbc5edc10b0f985455956d6a18977524ed78746e91e20b7b53780286fc9edcb GP/Cut.lean
d36f0eba7a70ebfdc8935e0ce25cca8d3f7b3b1d3405f503adf0ce5f311ac1db GP/CutBranches.lean
9bc7cca9c87a9238a8ce79461e5741ca0ac36f18b0bf07186b939c39c3081c1b GP/CutFees.lean
e92ae1b7dcda3c73a517af204bebac9901a012a9b2001621bd19cd8af27b88b9 GP/CutGraph.lean
6dc0e66d42104e9f953e8e8a950d64571eb4405791185c04565121f99c15a470 GP/CutTree.lean
72ff2d7a3cad30af01cd3fd23a1bdf95c56bfcd4737274f381e3a5bdd83a4753 GP/Faces.lean
3767532999b7069a98c4cbd803512dc87bd0f1398107de708bd32e87e7a8426d GP/FacesBase.lean
c9a50a2c2358cc600a2b59ce1d2118b4c5a6d9bcd25acd92b1fb7c0d9b4d1fdf GP/FacesCount.lean
6565a744de469f42eaedc06169090592883c2297bf713706e3404a9c21cceeec GP/FacesLocal.lean
7b894c9b93e3fbe37026fa494248977c22741071b490d7e388e01bcee7fd6027 GP/FacesRank.lean
f127b2377524b808f2de5085af84e4b048c7cd3ad0ee6f1013f33e2f62d26932 GP/FacesVertex.lean
a0cb9ac886b24a7c113757e1a60e913a6ff126dda5b63d995953e6091ca7fd5f GP/Fees.lean
887f3039bc378473c1cd01e4917f243d2aad9d0c45dbadeb96f8877a41917093 GP/Fork.lean
6d081062f8a4cef8b80214d32460db8039e76b2089382e46c04d72a9b5a0930e GP/Geometric.lean
34aaabb1a46da2656fb31e470707d2aa93347f86dc618296759a8c07dbd4495a GP/GeometricInf.lean
7800a62f2a4088c023e1a34d1569572894290d047272ba07ed7403330d6b8f0a GP/Hull.lean
c90b9cf08285ee498d6f182cdb35bc223275368fecee00e46bd5b5d928572dbe GP/HullBoundary.lean
1448d7e602bf9e04cd9039d3dea6921e14e9eec9775b22be62ee73b8af619861 GP/HullPlaced.lean
b3cce67003bca52be254879bb6ae2408d59d2f2f5cf5a660543a20b70402f367 GP/HullPlane.lean
d2956147ce6c12c64d62a9b4fee7319d60958808b96e731a5d2d2134439590d9 GP/HullReduction.lean
71111a6bcdef524b5d8e68b8fc82dc4a663ca9e6352192eec753f6f947b9cde2 GP/HullSide.lean
5ae2df9dd02f3f913de743f09d29a876b4488530ccab477c298a229b7a38cb06 GP/HullTriangle.lean
73ee8ef5e048867e3883a419c4d63cefde4371048e351679d0857b7914bcb45e GP/Interior.lean
819c8796f4127fcb95a6cb1ea0376d7b7a2291a0487411992ca19f4361b2fb5f GP/InteriorBody.lean
0f6fc73c3a3c4449701f6424518798ad76069dead1eceec8acc24900fd2bbe0b GP/InteriorGraph.lean
7af55bbbe302001d7aee20d688e0e5086b35cd4717d88c309f3b12b3fbbed8d3 GP/Layers.lean
ef951a8f507bbaa61984fafd6f5a9e009383903080894be17039e6d62a9b6e78 GP/LayersIntegral.lean
7cc244e923c2fe336007e9e8e9f655f702c65c11761eb7565663c15b6bcd1d37 GP/MST.lean
d4129cd870123b985f986e4002669182d225413f0e694f891847b5e1186daa27 GP/MSTCount.lean
8473177769a76d30c3b084a9041c85c457b8b42ff6a25c775ecebfb0ced609a0 GP/MSTExchange.lean
fabb4e96d48c0e3ffc22d7f70335deb1a120c5f96f1a6ee61e4965dde71e08cb GP/MSTGraph.lean
b1afe5c960683227c642152d42e9842bb67f1444661395d8f468a14c4d3ec949 GP/MSTMinimum.lean
e8f84e232111f0470398f30768fc743a8092bd329e0b5865fdc023c8b15cd6cc GP/MSTPath.lean
9e6e3892a8a0ca3249655b32001d2982365a219404b0e0de545f59d85729ec48 GP/MSTTree.lean
5990d47d07f35ba64967515bf9c28910ab51ee25979282b5f5ac20aae381cbfe GP/Motion.lean
c6817470718658d113e696590a3c3f8af63483a80721df1b44218e3597c35a39 GP/MotionBalance.lean
28687abcdc7d4e636066ae7b416a0af840cfea9a3cc47595c1c2b1b88a693526 GP/MotionBasic.lean
3be0aa2bbb8f7198aba92857693ad83796e9830799b580a784955b7b13855135 GP/MotionReady.lean
c977f77f4cf65357ad1cbe27cdfd020518a694056d7bccb2c2bbd027e7f92158 GP/MotionSlope.lean
5e5c3efcfa9fdbaa035f8d5c7e2caa60ffd9e23cee1934e54b35476350529200 GP/MotionTrial.lean
9ca0f3e84a71cdb02a98016b58cb89f5be9bcae53b1dbe52cb32f76ed09b2374 GP/Network.lean
69bd27579b26c4d9819dc5208b170612b5ee9132823d8fb0a1b80daa5aa3b01b GP/Planar.lean
7759b6d6cc03f37bf5b3fa93657a68504a8f6b354a4b65eae3b889e93a6f8796 GP/Problem.lean
0bd3fae925859b98324dc4922f33168b7f02d728741c4c7d7092e05fac6cde1c GP/Rank.lean
3d05746050b29e1985c2fe35df90bbe07c7042e0548d41cc1068d19c80d67b9e GP/Real.lean
9d5b1b35392ffed53d7011bb252332dc17bf4a22cb75f359da4e3cdd274c65af GP/Reduce.lean
75299d3daf2dcaef12e48cd79070262e1273b285e43794d147b5c7613316b7e5 GP/Rename.lean
3f54409e454bacdebe76f7176f3d1cafaab3b6076aa76873380fad8645ec5441 GP/Rod.lean
ae7883b20a705c820e893c0deca995146866aaae908dc45f6b52b41d7611f42e GP/Scheme.lean
fffa191fd97bc01a7be69a9f2cd3708c899aaebbb5f0fe9c1cfa3414d22acb96 GP/Select.lean
7d7a3d1bbc19aca123079bb3836bd0abe0d758b7308f12c31f3b54b798ebfad9 GP/Standard.lean
f49a552e1d32e3e0ae2a5e0bb456e4adacef6229b20724d62d606e6a2601e4cd GP/Star.lean
51e4a51a30cfcdb60e9a22c7b8bd1c305d1bf222a934d0541cd422697b7d5fc1 GP/Surgery.lean
2db790b8b2e3559cb364c920245278ea4a804859126c1088efa9ca0840d87a7c GP/TightMST.lean
30be1a122605af5c77708ad9b8d05753ff0b80818042f899a00cead03822ec17 GP/Trial.lean
bcab94ef5880b56b1122e79fc2bbc95584cc369eb4e5eb50c3303d432119ef96 GP/Trim.lean
07ea4160e81ec79e2551fa40ddbb1fb7544ba984a9c3f15f4800afbc4161bc32 GP/Wind.lean
eed415fe77ee6ec6954b7f4892f6ec715c640b8dd151042a8d54c38b31fca402 GP/WindPlane.lean
d73667ab137b46a0213ce9ac840e047bf9e6fe498c79ab9fcfb50459f69a96f8 GP/WindStep.lean
cdc09cd4d53ff26e4f50902b92e08fe72334a840f13c1cc0848b0534c0809697 GP.lean
4b5bc39032093bc7c740a6f07cb70dd361a85a8f1bb0e10c70ca85b5cee7375c GP135/Geometry.lean
d8b495d22f91c20ff064518ae706ebbc9768a8cc724c1391e2cfa2c8ac9ab207 GP135/Rules.lean
69420af9cf0024fb91542a450c0dd27a549d929d7a744402ade436a98c1631fe GP135/Tree.lean
17d9aadd13f32cd46a270875c71831ae3d6d3f62569c2d91d9e278a9d54d0229 GP135/Witness.lean
11747086193874a25cda772fedb3dca7af650200da56de559cf337c643189e93 GP135.lean
Proof sources: 73 Source scan OK
Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)
Lake version 5.0.0-6caaee8 (Lean version 4.19.0)
Lean 6caaee842e9495688c1567e78c0e68dbb96942aa
Python 3.12.14 (main, Aug 25 2026, 14:00:49) [Clang 22.1.3 ]
mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b https://github.com/leanprover-community/mathlib4.git worktree = ''
mathlib manifest 5c6421b650bc87a2427a892a39e5522dc44543ca4ac1bd6e9f08d536c044a752
plausible 77e08eddc486491d7b9e470926b3dbe50319451a https://github.com/leanprover-community/plausible worktree = ''
LeanSearchClient 25078369972d295301f5a1e53c3e5850cf6d9d4c https://github.com/leanprover-community/LeanSearchClient worktree = ''
importGraph e6a9f0f5ee3ccf7443a0070f92b62f8db12ae82b https://github.com/leanprover-community/import-graph worktree = ''
proofwidgets c4919189477c3221e6a204008998b0d724f49904 https://github.com/leanprover-community/ProofWidgets4 worktree = ''
aesop 5d50b08dedd7d69b3d9b3176e0d58a23af228884 https://github.com/leanprover-community/aesop worktree = ''
Qq fa4f7f15d97591a9cf3aa7724ba371c7fc6dda02 https://github.com/leanprover-community/quote4 worktree = ''
batteries f5d04a9c4973d401c8c92500711518f7c656f034 https://github.com/leanprover-community/batteries worktree = ''
Cli 02dbd02bc00ec4916e99b04b2245b30200e200d0 https://github.com/leanprover/lean4-cli worktree = ''
Pinned Lean revision, 9 Git revisions and working trees OK

end=2026-12-13T05:32:33Z
exit_code=0
```

### `logs/clean-compare.log`

```text
cwd=/workspace/work/full
start=2026-12-13T05:32:49Z
$ python3 audit/stage.py compare /workspace/work/full/runs/all.Rbvu49nJ/clean 
Original /workspace/work/full 
Comparison /workspace/work/full/runs/all.Rbvu49nJ/clean
Pinned packages /workspace/work/GP135/.lake/packages
358564158a411557bc9906dd5dee4f09d5d7d401a2946f92212737f69c51f0cd GP/Attach.lean
e0b207434675dacae3f304d8c0e979d51b8d50f1c6fb84d9bebf1697621b241f GP/Avoid.lean
10336224566c283b0705b3fb5caf66ffceebf655faee18f91f8c6643d4150416 GP/Base.lean
6f64f0b4b25194852a2d65b8aec5d9c1e0fd2aeaaeab58388f8c85464fcaba0f GP/Center.lean
1e44509d80e63a09af19de73885a35fcb3061a3aee118a3d5a9a1ac75e600830 GP/Chord.lean
b3d367aae6a000b9194703281af386eb7a1e1d3f367ade47f9122cff2776c91a GP/ChordCore.lean
81e1841cc01e4c82b22826402346aad5812ea1a791af4f0701083286299d1bff GP/ChordVertex.lean
e7a9f3906575fc49c5c52feef84d89b7b97310b23efae89cbbeff9e88c76eabc GP/Contact.lean
bfbc5edc10b0f985455956d6a18977524ed78746e91e20b7b53780286fc9edcb GP/Cut.lean
d36f0eba7a70ebfdc8935e0ce25cca8d3f7b3b1d3405f503adf0ce5f311ac1db GP/CutBranches.lean
9bc7cca9c87a9238a8ce79461e5741ca0ac36f18b0bf07186b939c39c3081c1b GP/CutFees.lean
e92ae1b7dcda3c73a517af204bebac9901a012a9b2001621bd19cd8af27b88b9 GP/CutGraph.lean
6dc0e66d42104e9f953e8e8a950d64571eb4405791185c04565121f99c15a470 GP/CutTree.lean
72ff2d7a3cad30af01cd3fd23a1bdf95c56bfcd4737274f381e3a5bdd83a4753 GP/Faces.lean
3767532999b7069a98c4cbd803512dc87bd0f1398107de708bd32e87e7a8426d GP/FacesBase.lean
c9a50a2c2358cc600a2b59ce1d2118b4c5a6d9bcd25acd92b1fb7c0d9b4d1fdf GP/FacesCount.lean
6565a744de469f42eaedc06169090592883c2297bf713706e3404a9c21cceeec GP/FacesLocal.lean
7b894c9b93e3fbe37026fa494248977c22741071b490d7e388e01bcee7fd6027 GP/FacesRank.lean
f127b2377524b808f2de5085af84e4b048c7cd3ad0ee6f1013f33e2f62d26932 GP/FacesVertex.lean
a0cb9ac886b24a7c113757e1a60e913a6ff126dda5b63d995953e6091ca7fd5f GP/Fees.lean
887f3039bc378473c1cd01e4917f243d2aad9d0c45dbadeb96f8877a41917093 GP/Fork.lean
6d081062f8a4cef8b80214d32460db8039e76b2089382e46c04d72a9b5a0930e GP/Geometric.lean
34aaabb1a46da2656fb31e470707d2aa93347f86dc618296759a8c07dbd4495a GP/GeometricInf.lean
7800a62f2a4088c023e1a34d1569572894290d047272ba07ed7403330d6b8f0a GP/Hull.lean
c90b9cf08285ee498d6f182cdb35bc223275368fecee00e46bd5b5d928572dbe GP/HullBoundary.lean
1448d7e602bf9e04cd9039d3dea6921e14e9eec9775b22be62ee73b8af619861 GP/HullPlaced.lean
b3cce67003bca52be254879bb6ae2408d59d2f2f5cf5a660543a20b70402f367 GP/HullPlane.lean
d2956147ce6c12c64d62a9b4fee7319d60958808b96e731a5d2d2134439590d9 GP/HullReduction.lean
71111a6bcdef524b5d8e68b8fc82dc4a663ca9e6352192eec753f6f947b9cde2 GP/HullSide.lean
5ae2df9dd02f3f913de743f09d29a876b4488530ccab477c298a229b7a38cb06 GP/HullTriangle.lean
73ee8ef5e048867e3883a419c4d63cefde4371048e351679d0857b7914bcb45e GP/Interior.lean
819c8796f4127fcb95a6cb1ea0376d7b7a2291a0487411992ca19f4361b2fb5f GP/InteriorBody.lean
0f6fc73c3a3c4449701f6424518798ad76069dead1eceec8acc24900fd2bbe0b GP/InteriorGraph.lean
7af55bbbe302001d7aee20d688e0e5086b35cd4717d88c309f3b12b3fbbed8d3 GP/Layers.lean
ef951a8f507bbaa61984fafd6f5a9e009383903080894be17039e6d62a9b6e78 GP/LayersIntegral.lean
7cc244e923c2fe336007e9e8e9f655f702c65c11761eb7565663c15b6bcd1d37 GP/MST.lean
d4129cd870123b985f986e4002669182d225413f0e694f891847b5e1186daa27 GP/MSTCount.lean
8473177769a76d30c3b084a9041c85c457b8b42ff6a25c775ecebfb0ced609a0 GP/MSTExchange.lean
fabb4e96d48c0e3ffc22d7f70335deb1a120c5f96f1a6ee61e4965dde71e08cb GP/MSTGraph.lean
b1afe5c960683227c642152d42e9842bb67f1444661395d8f468a14c4d3ec949 GP/MSTMinimum.lean
e8f84e232111f0470398f30768fc743a8092bd329e0b5865fdc023c8b15cd6cc GP/MSTPath.lean
9e6e3892a8a0ca3249655b32001d2982365a219404b0e0de545f59d85729ec48 GP/MSTTree.lean
5990d47d07f35ba64967515bf9c28910ab51ee25979282b5f5ac20aae381cbfe GP/Motion.lean
c6817470718658d113e696590a3c3f8af63483a80721df1b44218e3597c35a39 GP/MotionBalance.lean
28687abcdc7d4e636066ae7b416a0af840cfea9a3cc47595c1c2b1b88a693526 GP/MotionBasic.lean
3be0aa2bbb8f7198aba92857693ad83796e9830799b580a784955b7b13855135 GP/MotionReady.lean
c977f77f4cf65357ad1cbe27cdfd020518a694056d7bccb2c2bbd027e7f92158 GP/MotionSlope.lean
5e5c3efcfa9fdbaa035f8d5c7e2caa60ffd9e23cee1934e54b35476350529200 GP/MotionTrial.lean
9ca0f3e84a71cdb02a98016b58cb89f5be9bcae53b1dbe52cb32f76ed09b2374 GP/Network.lean
69bd27579b26c4d9819dc5208b170612b5ee9132823d8fb0a1b80daa5aa3b01b GP/Planar.lean
7759b6d6cc03f37bf5b3fa93657a68504a8f6b354a4b65eae3b889e93a6f8796 GP/Problem.lean
0bd3fae925859b98324dc4922f33168b7f02d728741c4c7d7092e05fac6cde1c GP/Rank.lean
3d05746050b29e1985c2fe35df90bbe07c7042e0548d41cc1068d19c80d67b9e GP/Real.lean
9d5b1b35392ffed53d7011bb252332dc17bf4a22cb75f359da4e3cdd274c65af GP/Reduce.lean
75299d3daf2dcaef12e48cd79070262e1273b285e43794d147b5c7613316b7e5 GP/Rename.lean
3f54409e454bacdebe76f7176f3d1cafaab3b6076aa76873380fad8645ec5441 GP/Rod.lean
ae7883b20a705c820e893c0deca995146866aaae908dc45f6b52b41d7611f42e GP/Scheme.lean
fffa191fd97bc01a7be69a9f2cd3708c899aaebbb5f0fe9c1cfa3414d22acb96 GP/Select.lean
7d7a3d1bbc19aca123079bb3836bd0abe0d758b7308f12c31f3b54b798ebfad9 GP/Standard.lean
f49a552e1d32e3e0ae2a5e0bb456e4adacef6229b20724d62d606e6a2601e4cd GP/Star.lean
51e4a51a30cfcdb60e9a22c7b8bd1c305d1bf222a934d0541cd422697b7d5fc1 GP/Surgery.lean
2db790b8b2e3559cb364c920245278ea4a804859126c1088efa9ca0840d87a7c GP/TightMST.lean
30be1a122605af5c77708ad9b8d05753ff0b80818042f899a00cead03822ec17 GP/Trial.lean
bcab94ef5880b56b1122e79fc2bbc95584cc369eb4e5eb50c3303d432119ef96 GP/Trim.lean
07ea4160e81ec79e2551fa40ddbb1fb7544ba984a9c3f15f4800afbc4161bc32 GP/Wind.lean
eed415fe77ee6ec6954b7f4892f6ec715c640b8dd151042a8d54c38b31fca402 GP/WindPlane.lean
d73667ab137b46a0213ce9ac840e047bf9e6fe498c79ab9fcfb50459f69a96f8 GP/WindStep.lean
cdc09cd4d53ff26e4f50902b92e08fe72334a840f13c1cc0848b0534c0809697 GP.lean
4b5bc39032093bc7c740a6f07cb70dd361a85a8f1bb0e10c70ca85b5cee7375c GP135/Geometry.lean
d8b495d22f91c20ff064518ae706ebbc9768a8cc724c1391e2cfa2c8ac9ab207 GP135/Rules.lean
69420af9cf0024fb91542a450c0dd27a549d929d7a744402ade436a98c1631fe GP135/Tree.lean
17d9aadd13f32cd46a270875c71831ae3d6d3f62569c2d91d9e278a9d54d0229 GP135/Witness.lean
11747086193874a25cda772fedb3dca7af650200da56de559cf337c643189e93 GP135.lean
55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea lean-toolchain
af2c0fd99eb39179aeb1302055b5af8f21dfd3e2828a61af01a9e09b38695a82 lake-manifest.json
a34ffe4769c70c16ef8e6baac5e85cdf839d07395e71d2c5cebe039083da1cfe lakefile.toml
c2668ad88f781f2d532ca7105d14faa00e28632109cae04ad4117f73d951d54e replay.sh
17d5fdad21726d8af437cd02dc9e981e60c23b169dbc5d3ffaf106c370101a6a audit/check_lock.py
ecf3b4127e4c4feb72e36e2888dead1161ed4e7316131a2222c7e30fa6cdfb34 audit/make_checks.py
71639066266703b98e1a86ade4525449c34a60102be495f81db2677807602a2e audit/source_check.py
7d861b5ce0c2fefab5cb739e325afbd5876fcb5c8519df965b1ba6c59d55cfaf audit/stage.py
3d8d31586fd0fb9aaa6fddf9e0f2e3c3476a09fd6f7f25c96618d8ed731b28ec audit/verify.py
9312c60cfb18555189e8536429cce65bf005d470ab0be8bf47ff425e223e4502 audit/Check.lean
2ca9fbf40ac29e61f6919a0b2661d43bdd801217319049886b42704e58a21799 audit/Dependencies.lean
ca6566d117fd91c5b3cfda83165397f0190738ba457ceefa2d9b2139d57ab774 audit/Guard.lean
385e93de0034cbe5752df1c54e2ec69ea1aef8d93fd02810302ddd2536e691ea audit/Replay.lean
7e7303ab9865fe1d593afc7dc5cbfed0f4f0c8f41630592c3eb79aaea7675a66 audit/Statement.lean
07142040b2576914690eb324716cbcd1669e984d7a3389c6abc1b227af84974d frozen/135.md
2a42b6075973d283487a9fa0217bce65e79d077d2c0d017298fae0cdfd736cc2 frozen/178.md
277c6b9942f87c56d3d679bba76d7b74b7654f13bd875016b7681efee9f1a952 frozen/prior.md
db2559204c1804fd1056b69edc2157980e60a99452f04ea748ebe4a521624783 db2559204c1804fd1056b69edc2157980e60a99452f04ea748ebe4a521624783 .lake/build/lib/lean/GP/Attach.olean
d10d34625f3d108d7d2052a26eba7014f3eef35ed690eaa73010a96b1b35b487 d10d34625f3d108d7d2052a26eba7014f3eef35ed690eaa73010a96b1b35b487 .lake/build/lib/lean/GP/Avoid.olean
34141bf97fc3129bcb19a7b2bad464557bfc83d94e111a159352c465546c6629 34141bf97fc3129bcb19a7b2bad464557bfc83d94e111a159352c465546c6629 .lake/build/lib/lean/GP/Base.olean
131955c7de78cf1eca1e8ba68ff4fbb0f2a8138bca62063dfd6eb83d542fa61d 131955c7de78cf1eca1e8ba68ff4fbb0f2a8138bca62063dfd6eb83d542fa61d .lake/build/lib/lean/GP/Center.olean
12987d9ec6d5541d6420c21debeab28d8067ca8329998c4ff192d7aae7a179f2 12987d9ec6d5541d6420c21debeab28d8067ca8329998c4ff192d7aae7a179f2 .lake/build/lib/lean/GP/Chord.olean
5eed079518e32e889e497a404992ca0bd4d0ff9d65edf765648b14d7103356b7 5eed079518e32e889e497a404992ca0bd4d0ff9d65edf765648b14d7103356b7 .lake/build/lib/lean/GP/ChordCore.olean
e01fa61f6c98b3e7ec6011231a613b94e7154e54a042c33e8e342244ce13a3c7 e01fa61f6c98b3e7ec6011231a613b94e7154e54a042c33e8e342244ce13a3c7 .lake/build/lib/lean/GP/ChordVertex.olean
e54138cc9149ce9b4c062eb1bbc88694eb41c18428fdf6d78a1a9ce6b3e0ca2b e54138cc9149ce9b4c062eb1bbc88694eb41c18428fdf6d78a1a9ce6b3e0ca2b .lake/build/lib/lean/GP/Contact.olean
34e9ce650dad403094b02e6747439365f4e61028f6123564f716ec836b3c6054 34e9ce650dad403094b02e6747439365f4e61028f6123564f716ec836b3c6054 .lake/build/lib/lean/GP/Cut.olean
e7232d361874081bd87b24d7532720d718dcaf776585b072e5e53881dd9a4ff8 e7232d361874081bd87b24d7532720d718dcaf776585b072e5e53881dd9a4ff8 .lake/build/lib/lean/GP/CutBranches.olean
811c8cb885f213673faebbd1fd4860aff99059847c2b573f95bf9ae333cc85b6 811c8cb885f213673faebbd1fd4860aff99059847c2b573f95bf9ae333cc85b6 .lake/build/lib/lean/GP/CutFees.olean
6bc6f809844423fc5f241e49a07779e4230138a87fcd7869c74d3da0f25eeffd 6bc6f809844423fc5f241e49a07779e4230138a87fcd7869c74d3da0f25eeffd .lake/build/lib/lean/GP/CutGraph.olean
d91bebbab2993c7c7dc991d920054c735b09fd94b4f52a492f40dc85d0d6e37a d91bebbab2993c7c7dc991d920054c735b09fd94b4f52a492f40dc85d0d6e37a .lake/build/lib/lean/GP/CutTree.olean
5f6fe22fb205527273ab0a05ec7accfe04d9faca73b8d0ba661e523ed41a424e 5f6fe22fb205527273ab0a05ec7accfe04d9faca73b8d0ba661e523ed41a424e .lake/build/lib/lean/GP/Faces.olean
e237e9d5a2b8a04a31ed618086c87114cabacdeb84bff77d0176f1bd455d102c e237e9d5a2b8a04a31ed618086c87114cabacdeb84bff77d0176f1bd455d102c .lake/build/lib/lean/GP/FacesBase.olean
0fd021978e3eacecf9169c6fc6ac16ef39ac36f6edbe9fd5bcaab8b2cc0aca6f 0fd021978e3eacecf9169c6fc6ac16ef39ac36f6edbe9fd5bcaab8b2cc0aca6f .lake/build/lib/lean/GP/FacesCount.olean
76bb5a176721a318c4a9ee696adb66be57893b1ee90518c0ef24ebc687df6ac2 76bb5a176721a318c4a9ee696adb66be57893b1ee90518c0ef24ebc687df6ac2 .lake/build/lib/lean/GP/FacesLocal.olean
3d6def9a4a5cea8e384fbf5924b1f41c9261056d92a4a0e876df569d5b906862 3d6def9a4a5cea8e384fbf5924b1f41c9261056d92a4a0e876df569d5b906862 .lake/build/lib/lean/GP/FacesRank.olean
44e08684e7509b36e05e0e46c6ee685582690020ddb619a8477a173552fd9b35 44e08684e7509b36e05e0e46c6ee685582690020ddb619a8477a173552fd9b35 .lake/build/lib/lean/GP/FacesVertex.olean
487c746ddbc711f0debf186fff50fa39c77d5d1f5efd59887bd0c47570d0722b 487c746ddbc711f0debf186fff50fa39c77d5d1f5efd59887bd0c47570d0722b .lake/build/lib/lean/GP/Fees.olean
96b8aa62ed3f72bfcd31c1650e953c7398d9603c499b56258e2e103b7c54b38b 96b8aa62ed3f72bfcd31c1650e953c7398d9603c499b56258e2e103b7c54b38b .lake/build/lib/lean/GP/Fork.olean
7f863b0a92c6eaff3238e6e24b655bd32a308fd1d89369c0dc0473632e47c3c7 7f863b0a92c6eaff3238e6e24b655bd32a308fd1d89369c0dc0473632e47c3c7 .lake/build/lib/lean/GP/Geometric.olean
415a47cfd9e9c571d5a3f907eea7858846a7937206a63a030d2741cc6e08d6e2 415a47cfd9e9c571d5a3f907eea7858846a7937206a63a030d2741cc6e08d6e2 .lake/build/lib/lean/GP/GeometricInf.olean
78249b2016749ef6ec31dc37a5b5ec8a72cedc3a6e30e9f47642a10e181e15c0 78249b2016749ef6ec31dc37a5b5ec8a72cedc3a6e30e9f47642a10e181e15c0 .lake/build/lib/lean/GP/Hull.olean
fd70183a6c67ad9e45f26f7f40ce3c1c9f1d84bd47a17e129b9ce263295cd9c6 fd70183a6c67ad9e45f26f7f40ce3c1c9f1d84bd47a17e129b9ce263295cd9c6 .lake/build/lib/lean/GP/HullBoundary.olean
4eb95387ce95b973a646cec24a62cde3d832b4577b69b16f49ff9b00d7b77651 4eb95387ce95b973a646cec24a62cde3d832b4577b69b16f49ff9b00d7b77651 .lake/build/lib/lean/GP/HullPlaced.olean
e1ffaaf449cf889121b9a2f45c13c17886541ac3179274be28b49fe5a56978d7 e1ffaaf449cf889121b9a2f45c13c17886541ac3179274be28b49fe5a56978d7 .lake/build/lib/lean/GP/HullPlane.olean
87b3b835e7a7d7f4bcde45448fadd96c55efb3d4a25099dda1298e5b18761874 87b3b835e7a7d7f4bcde45448fadd96c55efb3d4a25099dda1298e5b18761874 .lake/build/lib/lean/GP/HullReduction.olean
88b180e5c0069d44c8dee853424b8240cb2bb5174c2c9f30fb0423fe6f9645b6 88b180e5c0069d44c8dee853424b8240cb2bb5174c2c9f30fb0423fe6f9645b6 .lake/build/lib/lean/GP/HullSide.olean
3cfa241fcfc5fcb1105bab44590471900aa1fb3ffbca8190615736adb3264d87 3cfa241fcfc5fcb1105bab44590471900aa1fb3ffbca8190615736adb3264d87 .lake/build/lib/lean/GP/HullTriangle.olean
7f16f442eb366815a0ad92e639d811e7891b98e911c16c8da7213640858e0f6d 7f16f442eb366815a0ad92e639d811e7891b98e911c16c8da7213640858e0f6d .lake/build/lib/lean/GP/Interior.olean
203067692099f37b35fd3ee80725be4129bfc38d33eb0f5e1d7e03725a06aaea 203067692099f37b35fd3ee80725be4129bfc38d33eb0f5e1d7e03725a06aaea .lake/build/lib/lean/GP/InteriorBody.olean
47068b255617d6f1f5e962efb583a84b67310d3d62c66399fe932e993a4916e7 47068b255617d6f1f5e962efb583a84b67310d3d62c66399fe932e993a4916e7 .lake/build/lib/lean/GP/InteriorGraph.olean
1d7f294570f7fa97559c4345212c1ca9fe92b4b4b3c05c3b079fb9dedf383ed3 1d7f294570f7fa97559c4345212c1ca9fe92b4b4b3c05c3b079fb9dedf383ed3 .lake/build/lib/lean/GP/Layers.olean
31a0c3c16857ef2785e5848e3fdcb4ec7a33cfb405d275b5a65fdb4de5a5012d 31a0c3c16857ef2785e5848e3fdcb4ec7a33cfb405d275b5a65fdb4de5a5012d .lake/build/lib/lean/GP/LayersIntegral.olean
0bf359620e5c50acc655bb2e8e1511494964f72763c6b1861d16a932e416d78a 0bf359620e5c50acc655bb2e8e1511494964f72763c6b1861d16a932e416d78a .lake/build/lib/lean/GP/MST.olean
57b83ac4051f759e2e1acc6922fb341c348e9b1e1f544d26a8eb282abb0f98ae 57b83ac4051f759e2e1acc6922fb341c348e9b1e1f544d26a8eb282abb0f98ae .lake/build/lib/lean/GP/MSTCount.olean
344c3109d4f7e3abf226d90d44ee34ca1c0fe6fce2500d037affd81d2672e1bb 344c3109d4f7e3abf226d90d44ee34ca1c0fe6fce2500d037affd81d2672e1bb .lake/build/lib/lean/GP/MSTExchange.olean
137f2f4a7ce3ff25bea4dc891dd23b2c0d5abec573f5051aed495bc4985c57c7 137f2f4a7ce3ff25bea4dc891dd23b2c0d5abec573f5051aed495bc4985c57c7 .lake/build/lib/lean/GP/MSTGraph.olean
1d4d4de55f4e32c93bd01656a9de0b4c9dcd9af6c34d7053e096d867b7e75116 1d4d4de55f4e32c93bd01656a9de0b4c9dcd9af6c34d7053e096d867b7e75116 .lake/build/lib/lean/GP/MSTMinimum.olean
2fa88f569dbec71fbe03d926ce10e93f08ce9ed7811665e27880ced38ec1fe2a 2fa88f569dbec71fbe03d926ce10e93f08ce9ed7811665e27880ced38ec1fe2a .lake/build/lib/lean/GP/MSTPath.olean
60179e308859940d552c896e63ca06f813cf33e2d8fbd810de3d6107ea635ef6 60179e308859940d552c896e63ca06f813cf33e2d8fbd810de3d6107ea635ef6 .lake/build/lib/lean/GP/MSTTree.olean
3c5c1716c2039a0993218a702093185beb70ecab959c10cd9f80a1f2904c7db6 3c5c1716c2039a0993218a702093185beb70ecab959c10cd9f80a1f2904c7db6 .lake/build/lib/lean/GP/Motion.olean
c0305c3d2292a2806917be264e6b7ad765471edba3ab05f7b9298d6fae86743e c0305c3d2292a2806917be264e6b7ad765471edba3ab05f7b9298d6fae86743e .lake/build/lib/lean/GP/MotionBalance.olean
821902a8e14ff1932735a911af8aaf35b2b93225b49ea5770f88e85eba099a73 821902a8e14ff1932735a911af8aaf35b2b93225b49ea5770f88e85eba099a73 .lake/build/lib/lean/GP/MotionBasic.olean
62b51879a91bd135ac621eb19362389fd1b48bf7fa73ee367f9d90de9c59762a 62b51879a91bd135ac621eb19362389fd1b48bf7fa73ee367f9d90de9c59762a .lake/build/lib/lean/GP/MotionReady.olean
903ece445d649d580b236247d7d4d3d8c5dd7d0882571c961773241314046fbb 903ece445d649d580b236247d7d4d3d8c5dd7d0882571c961773241314046fbb .lake/build/lib/lean/GP/MotionSlope.olean
d26af7e49f84c73497214dd77db8d0e6d7b9005f164042d2f01be54e8d48f53e d26af7e49f84c73497214dd77db8d0e6d7b9005f164042d2f01be54e8d48f53e .lake/build/lib/lean/GP/MotionTrial.olean
a8822b7c54da667931489c96add2532944bb07498971ec635b93f5befdf75782 a8822b7c54da667931489c96add2532944bb07498971ec635b93f5befdf75782 .lake/build/lib/lean/GP/Network.olean
27436ee519ca98c397fc72de93c232d8abd5c26b6a01b3d033fca2cd3de6a689 27436ee519ca98c397fc72de93c232d8abd5c26b6a01b3d033fca2cd3de6a689 .lake/build/lib/lean/GP/Planar.olean
a699d347e755cb09066e8a9b32f93d99f67c4e4be18e393b91d8fd72dd9472d3 a699d347e755cb09066e8a9b32f93d99f67c4e4be18e393b91d8fd72dd9472d3 .lake/build/lib/lean/GP/Problem.olean
122a45db71adcab6af7720d043c3b9d879a72a56e7e5845471d6d18a9bfd7788 122a45db71adcab6af7720d043c3b9d879a72a56e7e5845471d6d18a9bfd7788 .lake/build/lib/lean/GP/Rank.olean
c06474b29c8279857eefb032b5f6a2b221fff9568741172740dae24b5221d3fa c06474b29c8279857eefb032b5f6a2b221fff9568741172740dae24b5221d3fa .lake/build/lib/lean/GP/Real.olean
9499a4dae46a613d4e0b4d4d5dbd541c5d12cb44c892c23e3caff8e07b1f6c18 9499a4dae46a613d4e0b4d4d5dbd541c5d12cb44c892c23e3caff8e07b1f6c18 .lake/build/lib/lean/GP/Reduce.olean
49e49d7b4290d1cdea11771c06780b40eea9dd64dbc33c5235490eb7eefafdc7 49e49d7b4290d1cdea11771c06780b40eea9dd64dbc33c5235490eb7eefafdc7 .lake/build/lib/lean/GP/Rename.olean
531c2894dea087328b8426d1428c2b0f4c1e3295c3166f0534cd101470ae29e3 531c2894dea087328b8426d1428c2b0f4c1e3295c3166f0534cd101470ae29e3 .lake/build/lib/lean/GP/Rod.olean
97d8b15726cca7755ea3715b2bb5058db8c5ab4a2798df9a44a1ff73d0c7f48f 97d8b15726cca7755ea3715b2bb5058db8c5ab4a2798df9a44a1ff73d0c7f48f .lake/build/lib/lean/GP/Scheme.olean
12a08d60ba1d8368861267874e6a35e4374e7fa79de4d727c935a210621e3a23 12a08d60ba1d8368861267874e6a35e4374e7fa79de4d727c935a210621e3a23 .lake/build/lib/lean/GP/Select.olean
4a5672907bdcb75e45c93758535565003472137edee8d96eadccf32a1e19a644 4a5672907bdcb75e45c93758535565003472137edee8d96eadccf32a1e19a644 .lake/build/lib/lean/GP/Standard.olean
2c7e0062fa2a0eae237112af4fe1c487812a651148b4c944e272ce625f88ff30 2c7e0062fa2a0eae237112af4fe1c487812a651148b4c944e272ce625f88ff30 .lake/build/lib/lean/GP/Star.olean
eb9d69aee16731ad96e6f7edfd25b724616b0f8db3b6eb89da4503e2da8c0411 eb9d69aee16731ad96e6f7edfd25b724616b0f8db3b6eb89da4503e2da8c0411 .lake/build/lib/lean/GP/Surgery.olean
7218b7e97d2de4e827b6f8718404fbd7b7391818825ad230f8d0c9cca420b092 7218b7e97d2de4e827b6f8718404fbd7b7391818825ad230f8d0c9cca420b092 .lake/build/lib/lean/GP/TightMST.olean
fe580bd3348815731e88b0168f4d6e193fd0e5cabe346d3be17ab4a3d0bea65b fe580bd3348815731e88b0168f4d6e193fd0e5cabe346d3be17ab4a3d0bea65b .lake/build/lib/lean/GP/Trial.olean
617bd39efce71012719a664783becd88a675dc47b5bba8ce50888b96aaf88ece 617bd39efce71012719a664783becd88a675dc47b5bba8ce50888b96aaf88ece .lake/build/lib/lean/GP/Trim.olean
83c91b9a6b0006e45cc896a95f2ffa66163c198ba6d9ce1084abe2e228f20f6b 83c91b9a6b0006e45cc896a95f2ffa66163c198ba6d9ce1084abe2e228f20f6b .lake/build/lib/lean/GP/Wind.olean
9de05b325f26cd2d79ceea1ddaa560004606e3eab97619511225091c35895caf 9de05b325f26cd2d79ceea1ddaa560004606e3eab97619511225091c35895caf .lake/build/lib/lean/GP/WindPlane.olean
75144ee41d24e6ca228e8ad67173089203964447cb8345d565473ce18fe4ab3a 75144ee41d24e6ca228e8ad67173089203964447cb8345d565473ce18fe4ab3a .lake/build/lib/lean/GP/WindStep.olean
0049e6280ccd1b34beb908d50b3bf0cff2a2c7028aaa8c3c6b1c3fa2194756d8 0049e6280ccd1b34beb908d50b3bf0cff2a2c7028aaa8c3c6b1c3fa2194756d8 .lake/build/lib/lean/GP.olean
6355e3c1f025d2a8d2fd0ce690a57ca56249daa8e7fc9ff7117c446c32ba41e9 6355e3c1f025d2a8d2fd0ce690a57ca56249daa8e7fc9ff7117c446c32ba41e9 .lake/build/lib/lean/GP135/Geometry.olean
47f40bb04775a0dffc4e5b7be01f96b7b6de668d7e36c532489400afa3e50cf3 47f40bb04775a0dffc4e5b7be01f96b7b6de668d7e36c532489400afa3e50cf3 .lake/build/lib/lean/GP135/Rules.olean
d2af8f56ada830154349ce01a1edde166a1b54c86290ec551aa4c00be6fc61c0 d2af8f56ada830154349ce01a1edde166a1b54c86290ec551aa4c00be6fc61c0 .lake/build/lib/lean/GP135/Tree.olean
dabb25ccea9187220a107efe426f5a28f18eb2f314be5f560cb8679bcf8aa8be dabb25ccea9187220a107efe426f5a28f18eb2f314be5f560cb8679bcf8aa8be .lake/build/lib/lean/GP135/Witness.olean
10e302a38e3a465039ec227932a93ee91d720d94c9a805e5854e6908a4e3cc46 10e302a38e3a465039ec227932a93ee91d720d94c9a805e5854e6908a4e3cc46 .lake/build/lib/lean/GP135.olean
identical .olean digests 73/73
Source, lock, audit and input bytes identical.

end=2026-12-13T05:32:49Z
exit_code=0
```

### `logs/clean-statement.log`

```text
cwd=/workspace/work/full/runs/all.Rbvu49nJ/clean
start=2026-12-13T05:32:33Z
$ lake env lean --trust=0 -DwarningAsError=true audit/Statement.lean 
@[reducible] def GP135.Plane : Type :=
EuclideanSpace ℝ (Fin 2)
def GP135.q : ℝ :=
√3 / 2
theorem GP.plane_distance : ∀ (x y : EuclideanSpace ℝ (Fin 2)), dist x y = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) :=
fun x y =>
  Eq.mpr (id (congrArg (fun _a => _a = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)) (EuclideanSpace.dist_eq x y)))
    (Eq.mpr
      (id
        (congrArg (fun _a => √_a = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2))
          (Fin.sum_univ_two fun i => dist (x i) (y i) ^ 2)))
      (of_eq_true
        (Eq.trans
          (congrArg (fun x_1 => √x_1 = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2))
            (congr (congrArg HAdd.hAdd (sq_abs (x 0 - y 0))) (sq_abs (x 1 - y 1))))
          (eq_self √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)))))
def GP.MST.Adj : {L : Type} → Finset (L × L) → L → L → Prop :=
fun {L} E a b => (a, b) ∈ E ∨ (b, a) ∈ E
inductive GP.MST.Reach : {L : Type} → Finset (L × L) → L → L → Prop
number of parameters: 2
constructors:
GP.MST.Reach.refl : ∀ {L : Type} {E : Finset (L × L)} (a : L), GP.MST.Reach E a a
GP.MST.Reach.prepend : ∀ {L : Type} {E : Finset (L × L)} {a b c : L},
  GP.MST.Adj E a b → GP.MST.Reach E b c → GP.MST.Reach E a c
def GP.MST.Connected : {L : Type} → Finset L → Finset (L × L) → Prop :=
fun {L} v E => ∀ i ∈ v, ∀ j ∈ v, GP.MST.Reach E i j
structure GP.MST.Spanning {L : Type} [DecidableEq L] (v : Finset L) (E : Finset (L × L)) : Prop
number of parameters: 4
fields:
  GP.MST.Spanning.valid : E ⊆ v ×ˢ v
  GP.MST.Spanning.conn : GP.MST.Connected v E
  GP.MST.Spanning.essential : ∀ e ∈ E, ¬GP.MST.Reach (E.erase e) e.1 e.2
constructor:
  GP.MST.Spanning.mk {L : Type} [DecidableEq L] {v : Finset L} {E : Finset (L × L)} (valid : E ⊆ v ×ˢ v)
    (conn : GP.MST.Connected v E) (essential : ∀ e ∈ E, ¬GP.MST.Reach (E.erase e) e.1 e.2) : GP.MST.Spanning v E
inductive GP.GTree : {L : Type} → [inst : DecidableEq L] → Finset L → Finset (L × L) → Prop
number of parameters: 2
constructors:
GP.GTree.single : ∀ {L : Type} [inst : DecidableEq L] (i : L), GP.GTree {i} ∅
GP.GTree.grow : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L} {E : Finset (L × L)} {a b : L},
  GP.GTree v E → a ∈ v → b ∉ v → GP.GTree (insert b v) (insert (a, b) E)
def GP.MST.trees : {L : Type} → [inst : DecidableEq L] → Finset L → Finset (Finset (L × L)) :=
fun {L} [DecidableEq L] v => Finset.filter (GP.MST.Spanning v) (v ×ˢ v).powerset
def GP.MST.weight : {L : Type} → [inst : MetricSpace L] → L × L → ℝ :=
fun {L} [MetricSpace L] e => dist e.1 e.2
def GP.MST.length : {L : Type} → [inst : MetricSpace L] → Finset (L × L) → ℝ :=
fun {L} [MetricSpace L] E => ∑ e ∈ E, GP.MST.weight e
def GP.MST.minimum : {L : Type} → [inst : DecidableEq L] → [inst : MetricSpace L] → Finset L → ℝ :=
fun {L} [DecidableEq L] [MetricSpace L] v =>
  let T := Finset.image GP.MST.length (GP.MST.trees v);
  if h : T.Nonempty then T.min' h else 0
def GP.M : Finset GP135.Plane → ℝ :=
fun X => GP.MST.minimum X
def GP.candidates : Finset GP135.Plane → Set ℝ :=
fun X => {r | ∃ Y, X ⊆ Y ∧ GP.M Y = r}
def GP.S : Finset GP135.Plane → ℝ :=
fun X => sInf (GP.candidates X)
def GP.Standard.weight : {X : Finset GP135.Plane} → Sym2 { x // x ∈ X } → ℝ :=
fun {X} => Sym2.lift ⟨fun i j => dist ↑i ↑j, ⋯⟩
def GP.Standard.length : {X : Finset GP135.Plane} → SimpleGraph { x // x ∈ X } → ℝ :=
fun {X} G => ∑ e ∈ G.edgeFinset, GP.Standard.weight e
def GP.rodUnion : {ι : Type} → Finset ι → (ι → GP135.Plane) → (ι → GP135.Plane) → Set GP135.Plane :=
fun {ι} F a b => ⋃ j ∈ F, segment ℝ (a j) (b j)
def GP.geometricCandidates : Finset GP135.Plane → Set ℝ :=
fun X =>
  {c | ∃ ι F a b, IsConnected (GP.rodUnion F a b) ∧ (∀ p ∈ X, p ∈ GP.rodUnion F a b) ∧ ∑ i ∈ F, dist (a i) (b i) = c}
inductive GP.MST.Route : {L : Type} →
  [inst : DecidableEq L] → [inst : MetricSpace L] → Finset (L × L) → L → L → Finset L → ℝ → Prop
number of parameters: 4
constructors:
GP.MST.Route.stay : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : MetricSpace L] {E : Finset (L × L)} (x : L),
  GP.MST.Route E x x {x} 0
GP.MST.Route.edge : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : MetricSpace L] {E : Finset (L × L)} {x y z : L}
  {V : Finset L} {w : ℝ},
  GP.MST.Adj E x y → GP.MST.Route E y z V w → x ∉ V → GP.MST.Route E x z (insert x V) (max (dist x y) w)
def GP.MST.thin : {L : Type} → [inst : MetricSpace L] → Finset (L × L) → ℝ → Finset (L × L) :=
fun {L} [MetricSpace L] E h => {e ∈ E | GP.MST.weight e ≤ h}
def GP.MST.maxima : {L : Type} → [inst : DecidableEq L] → [inst : MetricSpace L] → Finset (L × L) → L → L → Finset ℝ :=
fun {L} [DecidableEq L] [MetricSpace L] E x y => {w ∈ GP.MST.weights E | ∃ V, GP.MST.Route E x y V w}
def GP.MST.bottleneck : {L : Type} → [inst : DecidableEq L] → [inst : MetricSpace L] → Finset (L × L) → L → L → ℝ :=
fun {L} [DecidableEq L] [MetricSpace L] E x y =>
  if h : (GP.MST.maxima E x y).Nonempty then (GP.MST.maxima E x y).min' h else 0
def GP.geoUltra : (X : Finset GP135.Plane) → GP.Ultra { x // x ∈ X } :=
fun X => { d := fun i j => GP.MST.bottleneck (X ×ˢ X) ↑i ↑j, self := ⋯, symm := ⋯, pos := ⋯, tri := ⋯ }
def GP.Ultra.cls : {L : Type} → [inst : Fintype L] → GP.Ultra L → ℝ → L → Finset L :=
fun {L} [Fintype L] u h i => {j | u.d i j ≤ h}
def GP.Ultra.classes : {L : Type} → [inst : Fintype L] → [inst : DecidableEq L] → GP.Ultra L → ℝ → Finset (Finset L) :=
fun {L} [Fintype L] [DecidableEq L] u h => Finset.image (u.cls h) Finset.univ
def GP.Ultra.levels : {L : Type} → [inst : Fintype L] → GP.Ultra L → Finset ℝ :=
fun {L} [Fintype L] u => insert 0 (Finset.image (fun ij => u.d ij.1 ij.2) Finset.univ)
def GP.Ultra.layer : {L : Type} → [inst : Fintype L] → [inst : DecidableEq L] → GP.Ultra L → ℝ → ℝ :=
fun {L} [Fintype L] [DecidableEq L] u t => ↑(u.classes t).card - 1
def GP.Ultra.nextLevel : {L : Type} → [inst : Fintype L] → GP.Ultra L → ℝ → ℝ :=
fun {L} [Fintype L] u h => if hn : {r ∈ u.levels | h < r}.Nonempty then {r ∈ u.levels | h < r}.min' hn else h
def GP.Ultra.gap : {L : Type} → [inst : Fintype L] → GP.Ultra L → ℝ → ℝ :=
fun {L} [Fintype L] u h => u.nextLevel h - h
def GP.Ultra.int : {L : Type} → [inst : Fintype L] → GP.Ultra L → (ℝ → ℝ) → ℝ :=
fun {L} [Fintype L] u f => ∑ h ∈ u.levels, u.gap h * f h
def GP.Ultra.H : {L : Type} → [inst : Fintype L] → GP.Ultra L → [inst : DecidableEq L] → ℝ :=
fun {L} [Fintype L] u [DecidableEq L] => u.int u.layer
def GP.fee : {L : Type} → [inst : DecidableEq L] → Finset L → Finset L → ℝ :=
fun {L} [DecidableEq L] C B => if Disjoint C B then 0 else if C ⊆ B then 1 else 1 / 2
def GP.Ultra.charge : {L : Type} → [inst : DecidableEq L] → [inst : Fintype L] → GP.Ultra L → L → Finset L → ℝ → ℝ :=
fun {L} [DecidableEq L] [Fintype L] u i B h => ∑ C ∈ (u.classes h).erase (u.cls h i), GP.fee C B
def GP.Ultra.p : {L : Type} → [inst : DecidableEq L] → [inst : Fintype L] → GP.Ultra L → L → Finset L → ℝ :=
fun {L} [DecidableEq L] [Fintype L] u i B => -u.int (u.charge i B)
def GP.Ultra.fees : {L : Type} → [inst : DecidableEq L] → [inst_1 : Fintype L] → (u : GP.Ultra L) → GP.Fees u :=
fun {L} [DecidableEq L] [Fintype L] u => { H := u.H, p := u.p, rules := ⋯, singleton := ⋯, diff := ⋯, sharp := ⋯ }
structure GP.Fees {L : Type} [Fintype L] [DecidableEq L] (u : GP.Ultra L) : Type
number of parameters: 4
fields:
  GP.Fees.H : ℝ
  GP.Fees.p : L → Finset L → ℝ
  GP.Fees.rules : ∀ (i : L), GP135.Rules self.H (self.p i)
  GP.Fees.singleton : ∀ (i : L), self.p i {i} = 0
  GP.Fees.diff : ∀ (i j : L) (B : Finset L), |self.p i B - self.p j B| ≤ u.d i j
  GP.Fees.sharp : ∀ (i j k : L) (B : Finset L),
      u.d i j < u.d j k → self.p i B ≠ self.p j B → |self.p i B - self.p k B| ≤ u.d i j + (u.d j k - u.d i j) / 2
constructor:
  GP.Fees.mk {L : Type} [Fintype L] [DecidableEq L] {u : GP.Ultra L} (H : ℝ) (p : L → Finset L → ℝ)
    (rules : ∀ (i : L), GP135.Rules H (p i)) (singleton : ∀ (i : L), p i {i} = 0)
    (diff : ∀ (i j : L) (B : Finset L), |p i B - p j B| ≤ u.d i j)
    (sharp :
      ∀ (i j k : L) (B : Finset L),
        u.d i j < u.d j k → p i B ≠ p j B → |p i B - p k B| ≤ u.d i j + (u.d j k - u.d i j) / 2) :
    GP.Fees u
def GP.Spaced : {L : Type} → GP.Ultra L → Finset L → (L → GP135.Plane) → Prop :=
fun {L} u s x => ∀ i ∈ s, ∀ j ∈ s, u.d i j ≤ dist (x i) (x j)
def GP.Pin.Valid : {L : Type} → GP.Pin L → GP.Ultra L → Finset L → (L → GP135.Plane) → Prop :=
fun {L} P u s x => P.a ∈ s ∧ P.b ∈ s ∧ dist (x P.a) (x P.b) = u.d P.a P.b ∧ P.t ∈ Set.Icc 0 1
def GP.Pin.pt : {L : Type} → GP.Pin L → (L → GP135.Plane) → GP135.Plane :=
fun {L} P x => (AffineMap.lineMap (x P.a) (x P.b)) P.t
def GP.Pin.cost : {L : Type} →
  [inst : Fintype L] → [inst_1 : DecidableEq L] → {u : GP.Ultra L} → GP.Pin L → GP.Fees u → Finset L → ℝ :=
fun {L} [Fintype L] [DecidableEq L] {u} P f B => (1 - P.t) * f.p P.a B + P.t * f.p P.b B
def GP.Linked : {ι : Type} → Finset ι → Finset (ι × ι) → Prop :=
fun {ι} V E => ∀ (c : ι → Prop), (∀ e ∈ E, c e.1 ↔ c e.2) → ∀ i ∈ V, ∀ j ∈ V, c i ↔ c j
structure GP.Trial (L : Type) : Type
number of parameters: 1
fields:
  GP.Trial.V : Finset ℕ
  GP.Trial.E : Finset (ℕ × ℕ)
  GP.Trial.K : Finset ℕ
  GP.Trial.B : ℕ → Finset L
  GP.Trial.P : ℕ → GP.Pin L
  GP.Trial.s : Finset L
  GP.Trial.x : L → GP135.Plane
  GP.Trial.z : ℕ → GP135.Plane
constructor:
  GP.Trial.mk {L : Type} (V : Finset ℕ) (E : Finset (ℕ × ℕ)) (K : Finset ℕ) (B : ℕ → Finset L) (P : ℕ → GP.Pin L)
    (s : Finset L) (x : L → GP135.Plane) (z : ℕ → GP135.Plane) : GP.Trial L
structure GP.Trial.Valid {L : Type} (r : GP.Trial L) [Fintype L] [DecidableEq L] (u : GP.Ultra L) : Prop
number of parameters: 5
fields:
  GP.Trial.Valid.ends : GP.Ends r.V r.E
  GP.Trial.Valid.link : GP.Linked r.V r.E
  GP.Trial.Valid.sub : r.K ⊆ r.V
  GP.Trial.Valid.marked : r.K.Nonempty
  GP.Trial.Valid.groups : ∀ i ∈ r.K, (r.B i).Nonempty
  GP.Trial.Valid.disj : ∀ i ∈ r.K, ∀ j ∈ r.K, i ≠ j → Disjoint (r.B i) (r.B j)
  GP.Trial.Valid.cover : r.K.biUnion r.B = Finset.univ
  GP.Trial.Valid.spaced : GP.Spaced u r.s r.x
  GP.Trial.Valid.pin : ∀ i ∈ r.K, (r.P i).Valid u r.s r.x
  GP.Trial.Valid.placed : ∀ i ∈ r.K, r.z i = (r.P i).pt r.x
constructor:
  GP.Trial.Valid.mk {L : Type} {r : GP.Trial L} [Fintype L] [DecidableEq L] {u : GP.Ultra L} (ends : GP.Ends r.V r.E)
    (link : GP.Linked r.V r.E) (sub : r.K ⊆ r.V) (marked : r.K.Nonempty) (groups : ∀ i ∈ r.K, (r.B i).Nonempty)
    (disj : ∀ i ∈ r.K, ∀ j ∈ r.K, i ≠ j → Disjoint (r.B i) (r.B j)) (cover : r.K.biUnion r.B = Finset.univ)
    (spaced : GP.Spaced u r.s r.x) (pin : ∀ i ∈ r.K, (r.P i).Valid u r.s r.x)
    (placed : ∀ i ∈ r.K, r.z i = (r.P i).pt r.x) : r.Valid u
def GP.Trial.T : {L : Type} → GP.Trial L → ℝ :=
fun {L} r => GP.total r.E r.z
def GP.Trial.R : {L : Type} →
  GP.Trial L → [inst : Fintype L] → [inst_1 : DecidableEq L] → {u : GP.Ultra L} → GP.Fees u → ℝ :=
fun {L} r [Fintype L] [DecidableEq L] {u} f => f.H + ∑ i ∈ r.K, (r.P i).cost f (r.B i)
def GP.Trial.D : {L : Type} →
  GP.Trial L → [inst : Fintype L] → [inst_1 : DecidableEq L] → {u : GP.Ultra L} → GP.Fees u → ℝ :=
fun {L} r [Fintype L] [DecidableEq L] {u} f => GP135.q * r.R f - r.T
def GP.Trial.A : {L : Type} → GP.Trial L → GP.Ultra L → ℝ :=
fun {L} r u => ∑ i ∈ r.K, u.d (r.P i).a (r.P i).b ^ 2 * (r.P i).t * (1 - (r.P i).t)
structure GP.Trial.Best {L : Type} (r : GP.Trial L) [Fintype L] [DecidableEq L] {u : GP.Ultra L} (f : GP.Fees u) : Prop
number of parameters: 6
parents:
  GP.Trial.Best.toValid : r.Valid u
fields:
  GP.Trial.Valid.ends : GP.Ends r.V r.E
  GP.Trial.Valid.link : GP.Linked r.V r.E
  GP.Trial.Valid.sub : r.K ⊆ r.V
  GP.Trial.Valid.marked : r.K.Nonempty
  GP.Trial.Valid.groups : ∀ i ∈ r.K, (r.B i).Nonempty
  GP.Trial.Valid.disj : ∀ i ∈ r.K, ∀ j ∈ r.K, i ≠ j → Disjoint (r.B i) (r.B j)
  GP.Trial.Valid.cover : r.K.biUnion r.B = Finset.univ
  GP.Trial.Valid.spaced : GP.Spaced u r.s r.x
  GP.Trial.Valid.pin : ∀ i ∈ r.K, (r.P i).Valid u r.s r.x
  GP.Trial.Valid.placed : ∀ i ∈ r.K, r.z i = (r.P i).pt r.x
  GP.Trial.Best.bad : 0 < r.D f
  GP.Trial.Best.least : ∀ (w : GP.Trial L), w.Valid u → 0 < w.D f → r.k ≤ w.k
  GP.Trial.Best.maxD : ∀ (w : GP.Trial L), w.Valid u → w.k = r.k → w.D f ≤ r.D f
  GP.Trial.Best.minT : ∀ (w : GP.Trial L), w.Valid u → w.k = r.k → w.D f = r.D f → r.T ≤ w.T
  GP.Trial.Best.minA : ∀ (w : GP.Trial L), w.Valid u → w.k = r.k → w.D f = r.D f → w.T = r.T → r.A u ≤ w.A u
  GP.Trial.Best.minV : ∀ (w : GP.Trial L),
      w.Valid u → w.k = r.k → w.D f = r.D f → w.T = r.T → w.A u = r.A u → r.V.card ≤ w.V.card
constructor:
  GP.Trial.Best.mk {L : Type} {r : GP.Trial L} [Fintype L] [DecidableEq L] {u : GP.Ultra L} {f : GP.Fees u}
    (toValid : r.Valid u) (bad : 0 < r.D f) (least : ∀ (w : GP.Trial L), w.Valid u → 0 < w.D f → r.k ≤ w.k)
    (maxD : ∀ (w : GP.Trial L), w.Valid u → w.k = r.k → w.D f ≤ r.D f)
    (minT : ∀ (w : GP.Trial L), w.Valid u → w.k = r.k → w.D f = r.D f → r.T ≤ w.T)
    (minA : ∀ (w : GP.Trial L), w.Valid u → w.k = r.k → w.D f = r.D f → w.T = r.T → r.A u ≤ w.A u)
    (minV :
      ∀ (w : GP.Trial L), w.Valid u → w.k = r.k → w.D f = r.D f → w.T = r.T → w.A u = r.A u → r.V.card ≤ w.V.card) :
    r.Best f
field notation resolution order:
  GP.Trial.Best, GP.Trial.Valid
structure GP.Trial.Trim {L : Type} (r : GP.Trial L) : Prop
number of parameters: 2
fields:
  GP.Trial.Trim.norm : ∀ i ∈ r.K, (∃ a, r.P i = GP.Pin.vertex a) ∨ (r.P i).Open
  GP.Trial.Trim.used : ∀ a ∈ r.s, ∃ i ∈ r.K, (r.P i).a = a ∨ (r.P i).b = a
constructor:
  GP.Trial.Trim.mk {L : Type} {r : GP.Trial L} (norm : ∀ i ∈ r.K, (∃ a, r.P i = GP.Pin.vertex a) ∨ (r.P i).Open)
    (used : ∀ a ∈ r.s, ∃ i ∈ r.K, (r.P i).a = a ∨ (r.P i).b = a) : r.Trim
structure GP.Trial.Full {L : Type} (r : GP.Trial L) : Prop
number of parameters: 2
fields:
  GP.Trial.Full.many : 3 ≤ r.k
  GP.Trial.Full.pos : ∀ e ∈ r.E, r.z e.1 ≠ r.z e.2
  GP.Trial.Full.edges : r.E.card + 1 = r.V.card
  GP.Trial.Full.count : r.I.card + 2 = r.k
  GP.Trial.Full.leaf : ∀ i ∈ r.K, (GP.neighbors r.E i).card = 1
  GP.Trial.Full.inner : ∀ i ∈ r.I, (GP.neighbors r.E i).card = 3
constructor:
  GP.Trial.Full.mk {L : Type} {r : GP.Trial L} (many : 3 ≤ r.k) (pos : ∀ e ∈ r.E, r.z e.1 ≠ r.z e.2)
    (edges : r.E.card + 1 = r.V.card) (count : r.I.card + 2 = r.k) (leaf : ∀ i ∈ r.K, (GP.neighbors r.E i).card = 1)
    (inner : ∀ i ∈ r.I, (GP.neighbors r.E i).card = 3) : r.Full
def GP.Trial.TopD : {L : Type} →
  [inst : Fintype L] → [inst_1 : DecidableEq L] → {u : GP.Ultra L} → GP.Trial L → GP.Fees u → Prop :=
fun {L} [Fintype L] [DecidableEq L] {u} r f => ∀ (w : GP.Trial L), w.Valid u → w.k = r.k → w.D f ≤ r.D f
def GP.Trial.Locked : {L : Type} → GP.Trial L → Prop :=
fun {L} r =>
  ∀ (σ : ℕ → ℝ) (v : ℕ → GP135.Plane),
    r.SlideRate σ → r.Fit 0 σ v → GP.Motion.Parallel r.z v r.E → (∀ i ∈ r.K, σ i = 0) ∧ ∀ i ∈ r.V, v i = 0
def GP.Trial.Balanced : {L : Type} → GP.Trial L → Prop :=
fun {L} r => ∀ i ∈ r.I, ∑ j ∈ GP.neighbors r.E i, GP.arm (r.z i) (r.z j) = 0
def GP.TightSet : {L : Type} → GP.Ultra L → Finset L → (L → GP135.Plane) → Finset (L × L) → Prop :=
fun {L} u s x e =>
  GP.Ends s e ∧
    (∀ p ∈ e, p.1 ≠ p.2 ∧ p.swap ∉ e) ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (dist (x i) (x j) = u.d i j ↔ (i, j) ∈ e ∨ (j, i) ∈ e)
structure GP.Drawing {L : Type} (s : Finset L) (E : Finset (L × L)) (x : L → GP135.Plane) : Prop
number of parameters: 4
fields:
  GP.Drawing.inj : Set.InjOn x ↑s
  GP.Drawing.ends : ∀ e ∈ E, e.1 ∈ s ∧ e.2 ∈ s ∧ e.1 ≠ e.2
  GP.Drawing.clear : ∀ e ∈ E, ∀ i ∈ s, ∀ t ∈ Set.Ioo 0 1, (AffineMap.lineMap (x e.1) (x e.2)) t ≠ x i
  GP.Drawing.noCross : ∀ e ∈ E,
      ∀ d ∈ E,
        ∀ t ∈ Set.Ioo 0 1,
          ∀ u ∈ Set.Ioo 0 1, (AffineMap.lineMap (x e.1) (x e.2)) t = (AffineMap.lineMap (x d.1) (x d.2)) u → e = d
constructor:
  GP.Drawing.mk {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane} (inj : Set.InjOn x ↑s)
    (ends : ∀ e ∈ E, e.1 ∈ s ∧ e.2 ∈ s ∧ e.1 ≠ e.2)
    (clear : ∀ e ∈ E, ∀ i ∈ s, ∀ t ∈ Set.Ioo 0 1, (AffineMap.lineMap (x e.1) (x e.2)) t ≠ x i)
    (noCross :
      ∀ e ∈ E,
        ∀ d ∈ E,
          ∀ t ∈ Set.Ioo 0 1,
            ∀ u ∈ Set.Ioo 0 1, (AffineMap.lineMap (x e.1) (x e.2)) t = (AffineMap.lineMap (x d.1) (x d.2)) u → e = d) :
    GP.Drawing s E x
def GP.Hull.wall : {L : Type} → Finset L → (L → GP135.Plane) → Finset L :=
fun {L} s x => {i ∈ s | ∃ l, l ≠ 0 ∧ ∀ j ∈ s, l (x j) ≤ l (x i)}
def GP.Hull.missing : {L : Type} → Finset L → Finset (L × L) → (L → GP135.Plane) → Finset (Sym2 L) :=
fun {L} s E x =>
  Finset.image (fun e => s(e.1, e.2)) ({e ∈ s ×ˢ s | (∃ f g, GP.Hull.Side s x f g e.1 e.2) ∧ e ∉ E ∧ e.swap ∉ E})
structure GP135.Rules.{u_1} {L : Type u_1} [Fintype L] [DecidableEq L] (H : ℝ) (p : Finset L → ℝ) : Prop
number of parameters: 5
fields:
  GP135.Rules.empty : p ∅ = 0
  GP135.Rules.nonpos : ∀ (A : Finset L), p A ≤ 0
  GP135.Rules.full : p Finset.univ = -H
  GP135.Rules.compl : ∀ (A : Finset L), p A + p (Finset.univ \ A) = -H
  GP135.Rules.union : ∀ (A B : Finset L), Disjoint A B → p A + p B ≤ p (A ∪ B)
constructor:
  GP135.Rules.mk.{u_1} {L : Type u_1} [Fintype L] [DecidableEq L] {H : ℝ} {p : Finset L → ℝ} (empty : p ∅ = 0)
    (nonpos : ∀ (A : Finset L), p A ≤ 0) (full : p Finset.univ = -H)
    (compl : ∀ (A : Finset L), p A + p (Finset.univ \ A) = -H)
    (union : ∀ (A B : Finset L), Disjoint A B → p A + p B ≤ p (A ∪ B)) : GP135.Rules H p
def GP135.BoundaryChord : GP135.Tri → (Fin 3 → ℝ) → Prop :=
fun b a =>
  ∀ (i j k l : Fin 3),
    i ≠ j →
      k ≠ l →
        ∀ t ∈ Set.Icc 0 1,
          ∀ u ∈ Set.Icc 0 1,
            GP135.q * |GP135.interp a i j t - GP135.interp a k l u| ≤ dist (GP135.edge b i j t) (GP135.edge b k l u)
def GP135.Tree.Partition.{u_1} : {L : Type u_1} → [inst : Fintype L] → [inst : DecidableEq L] → GP135.Tree L → Prop :=
fun {L} [Fintype L] [DecidableEq L] t => t.Separated ∧ t.labels = Finset.univ
def GP135.Tree.Placed.{u_1} : {L : Type u_1} → GP135.Tri → GP135.Tree L → Prop :=
fun {L} b x =>
  GP135.Tree.brecOn x fun x f =>
    (match (motive := (x : GP135.Tree L) → GP135.Tree.below x → Prop) x with
      | GP135.Tree.leaf x A => fun x_1 => GP135.OnSide b x
      | GP135.Tree.fork n x child => fun x_1 => GP135.Inside b x ∧ ∀ (i : Fin (n + 1)), x_1.1 i)
      f
def GP135.Tree.R.{u_1} : {L : Type u_1} → ℝ → GP135.Pot L → GP135.Tree L → ℝ :=
fun {L} H p t => H + GP135.Tree.leafSum p t
theorem GP.network : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} (f : GP.Fees u)
  (r : GP.Trial L), r.Valid u → GP135.q * r.R f ≤ r.T :=
fun {L} [Fintype L] [DecidableEq L] {u} f r h =>
  Classical.byContradiction fun hbad =>
    Exists.casesOn
      (GP.Trial.exists_best r h (sub_pos.mpr (Eq.mp (Mathlib.Tactic.PushNeg.not_le_eq (GP135.q * r.R f) r.T) hbad)))
      fun z hz =>
      Exists.casesOn (GP.Trial.Best.tree hz) fun w h =>
        And.casesOn h fun hw right =>
          And.casesOn right fun ht right =>
            Exists.casesOn (GP.Trial.Best.trim hw ht) fun a h =>
              And.casesOn h fun ha right => And.casesOn right fun htrim hat => GP.Trial.Best.impossible ha htrim hat
theorem GP.finite_superset : ∀ {X Y : Finset (EuclideanSpace ℝ (Fin 2))},
  X.Nonempty → X ⊆ Y → √3 / 2 * GP.M X ≤ GP.M Y :=
fun {X Y} hX hXY =>
  Exists.casesOn (GP.M_attained (Finset.Nonempty.mono hXY hX)) fun E h =>
    And.casesOn h fun t hE =>
      Exists.casesOn (GP.terminal_trial hX hXY t) fun r h =>
        And.casesOn h fun hr right =>
          And.casesOn right fun left right =>
            And.casesOn right fun left right =>
              And.casesOn right fun left right =>
                And.casesOn right fun left right =>
                  And.casesOn right fun hR hT =>
                    let_fun h := GP.network (GP.geoUltra X).fees r hr;
                    Eq.mp (congrArg (fun _a => GP135.q * GP.M X ≤ _a) hE)
                      (Eq.mp (congrArg (fun _a => GP135.q * GP.M X ≤ _a) hT)
                        (Eq.mp (congrArg (fun _a => GP135.q * _a ≤ r.T) (GP.geoUltra_H_eq_M hX))
                          (Eq.mp (congrArg (fun _a => GP135.q * _a ≤ r.T) hR) h)))
theorem GP.gilbert_pollak : ∀ (X : Finset (EuclideanSpace ℝ (Fin 2))), 2 ≤ X.card → GP.S X ≥ √3 / 2 * GP.M X :=
fun X hX =>
  GP.le_S fun Y hXY =>
    GP.finite_superset (Finset.card_pos.mp (Decidable.byContradiction fun a => GP.gilbert_pollak._proof_1 X hX a)) hXY
theorem GP.gilbert_pollak_standard : ∀ (X : Finset (EuclideanSpace ℝ (Fin 2))),
  2 ≤ X.card →
    sInf {m | ∃ Y, X ⊆ Y ∧ IsLeast {r | ∃ G, G.IsTree ∧ GP.Standard.length G = r} m} ≥
      √3 / 2 * sInf {r | ∃ G, G.IsTree ∧ GP.Standard.length G = r} :=
fun X hX =>
  let_fun hn := Finset.card_pos.mp (Decidable.byContradiction fun a => GP.gilbert_pollak_standard._proof_1 X hX a);
  Eq.mpr
    (id
      (congrArg (fun _a => sInf _a ≥ √3 / 2 * sInf {r | ∃ G, G.IsTree ∧ GP.Standard.length G = r})
        (GP.standard_candidates X hn)))
    (Eq.mpr
      (id (congrArg (fun _a => sInf (GP.candidates X) ≥ √3 / 2 * _a) (IsLeast.csInf_eq (GP.Standard.M_isLeast hn))))
      (GP.gilbert_pollak X hX))
def OrdinaryGilbertPollak : Prop :=
∀ (X : Finset (EuclideanSpace ℝ (Fin 2))),
  2 ≤ X.card →
    let lengths := fun Y => {r | ∃ G, G.IsTree ∧ ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j => dist ↑i ↑j, ⋯⟩ e = r};
    let m := fun Y => sInf (lengths Y);
    let costs := {r | ∃ Y, X ⊆ Y ∧ m Y = r};
    (∀ (Y : Finset (EuclideanSpace ℝ (Fin 2))), X ⊆ Y → IsLeast (lengths Y) (m Y)) ∧
      costs.Nonempty ∧ BddBelow costs ∧ sInf costs ≥ √3 / 2 * m X
theorem OrdinaryGilbertPollak._proof_1 : ∀ (Y : Finset (EuclideanSpace ℝ (Fin 2))) (x x_1 : { x // x ∈ Y }),
  dist ↑x ↑x_1 = dist ↑x_1 ↑x :=
fun Y x x_1 => dist_comm ↑x ↑x_1
theorem OrdinaryGilbertPollak._proof_2 : (1 + 2).AtLeastTwo :=
instNatAtLeastTwo
theorem OrdinaryGilbertPollak._proof_3 : (0 + 2).AtLeastTwo :=
instNatAtLeastTwo
theorem GP.gilbert_pollak_library : OrdinaryGilbertPollak :=
fun X hX =>
  let lengths := fun Y => {r | ∃ G, G.IsTree ∧ GP.Standard.length G = r};
  let m := fun Y => sInf (lengths Y);
  let costs := {r | ∃ Y, X ⊆ Y ∧ m Y = r};
  let_fun hn := Finset.card_pos.mp (Decidable.byContradiction fun a => GP.gilbert_pollak_library._proof_1 X hX a);
  let_fun hleast := fun Y hy => GP.Standard.M_isLeast (Finset.Nonempty.mono hy hn);
  let_fun hm := fun Y hy => IsLeast.csInf_eq (hleast Y hy);
  let_fun hc :=
    Set.ext fun r =>
      {
        mp := fun x =>
          match x with
          | Exists.intro Y ⟨hy, he⟩ => Exists.intro Y ⟨hy, Eq.trans (Eq.symm (hm Y hy)) he⟩,
        mpr := fun x =>
          match x with
          | Exists.intro Y ⟨hy, he⟩ => Exists.intro Y ⟨hy, Eq.trans (hm Y hy) he⟩ };
  id
    ⟨fun Y hy => Eq.symm (hm Y hy) ▸ hleast Y hy,
      Eq.mpr (id (congrArg (fun _a => _a.Nonempty ∧ BddBelow _a ∧ sInf _a ≥ √3 / 2 * m X) hc))
        (Eq.mpr
          (id
            (congrArg
              (fun _a => (GP.candidates X).Nonempty ∧ BddBelow (GP.candidates X) ∧ sInf (GP.candidates X) ≥ √3 / 2 * _a)
              (hm X (Finset.Subset.refl X))))
          ⟨GP.candidates_nonempty X, ⟨GP.candidates_bddBelow X, GP.gilbert_pollak X hX⟩⟩)⟩
'GP.gilbert_pollak' depends on axioms: [propext, Classical.choice, Quot.sound]
'GP.gilbert_pollak_standard' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrdinaryGilbertPollak' depends on axioms: [propext, Classical.choice, Quot.sound]
'GP.gilbert_pollak_library' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.gilbert_pollak : ∀ (X : Finset.{0} (EuclideanSpace.{0, 0} Real (Fin (@OfNat.ofNat.{0} Nat 2 (instOfNatNat 2))))),
  @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat 2 (instOfNatNat 2))
      (@Finset.card.{0} (EuclideanSpace.{0, 0} Real (Fin (@OfNat.ofNat.{0} Nat 2 (instOfNatNat 2)))) X) →
    @GE.ge.{0} Real Real.instLE (GP.S X)
      (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
        (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
          (Real.sqrt
            (@OfNat.ofNat.{0} Real 3
              (@instOfNatAtLeastTwo.{0} Real 3 Real.instNatCast
                (@instNatAtLeastTwo (@OfNat.ofNat.{0} Nat 1 (instOfNatNat 1))))))
          (@OfNat.ofNat.{0} Real 2
            (@instOfNatAtLeastTwo.{0} Real 2 Real.instNatCast
              (@instNatAtLeastTwo (@OfNat.ofNat.{0} Nat 0 (instOfNatNat 0))))))
        (GP.M X))

end=2026-12-13T05:32:41Z
exit_code=0
```

### `logs/clean-guard.log`

```text
cwd=/workspace/work/full/runs/all.Rbvu49nJ/clean
start=2026-12-13T05:32:41Z
$ lake env lean --trust=0 -DwarningAsError=true audit/Guard.lean 
'Audit.literal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.library' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.witness' depends on axioms: [propext, Classical.choice, Quot.sound]

end=2026-12-13T05:32:49Z
exit_code=0
```

### `crosscheck/foundations.log`

```text
+ lake env lean --trust=0 -DwarningAsError=true tools/Foundations.lean
axiom propext : ∀ {a b : Prop}, (a ↔ b) → a = b
axiom Classical.choice.{u} : {α : Sort u} → Nonempty α → α
axiom Quot.sound.{u} : ∀ {α : Sort u} {r : α → α → Prop} {a b : α}, r a b → Quot.mk r a = Quot.mk r b
structure SimpleGraph.IsTree.{u} {V : Type u} (G : SimpleGraph V) : Prop
number of parameters: 2
fields:
  SimpleGraph.IsTree.isConnected : G.Connected
  SimpleGraph.IsTree.IsAcyclic : G.IsAcyclic
constructor:
  SimpleGraph.IsTree.mk.{u} {V : Type u} {G : SimpleGraph V} (isConnected : G.Connected) (IsAcyclic : G.IsAcyclic) :
    G.IsTree
def SimpleGraph.IsAcyclic.{u} : {V : Type u} → SimpleGraph V → Prop :=
fun {V} G => ∀ ⦃v : V⦄ (c : G.Walk v v), ¬c.IsCycle
structure SimpleGraph.Connected.{u} {V : Type u} (G : SimpleGraph V) : Prop
number of parameters: 2
fields:
  SimpleGraph.Connected.preconnected : G.Preconnected
  SimpleGraph.Connected.nonempty : Nonempty V
constructor:
  SimpleGraph.Connected.mk.{u} {V : Type u} {G : SimpleGraph V} (preconnected : G.Preconnected)
    [nonempty : Nonempty V] : G.Connected
def SimpleGraph.Reachable.{u} : {V : Type u} → SimpleGraph V → V → V → Prop :=
fun {V} G u v => Nonempty (G.Walk u v)
@[reducible] def SimpleGraph.edgeSet.{u} : {V : Type u} → SimpleGraph V → Set (Sym2 V) :=
fun {V} G => (SimpleGraph.edgeSetEmbedding V) G
@[reducible] def SimpleGraph.edgeFinset.{u_1} : {V : Type u_1} →
  (G : SimpleGraph V) → [inst : Fintype ↑G.edgeSet] → Finset (Sym2 V) :=
fun {V} G [Fintype ↑G.edgeSet] => G.edgeSet.toFinset
def Sym2.lift.{u_1, u_2} : {α : Type u_1} → {β : Type u_2} → { f // ∀ (a₁ a₂ : α), f a₁ a₂ = f a₂ a₁ } ≃ (Sym2 α → β) :=
fun {α} {β} =>
  { toFun := fun f => Quot.lift (Function.uncurry ↑f) ⋯, invFun := fun F => ⟨Function.curry (F ∘ Sym2.mk), ⋯⟩,
    left_inv := ⋯, right_inv := ⋯ }
def IsLeast.{u_1} : {α : Type u_1} → [inst : LE α] → Set α → α → Prop :=
fun {α} [LE α] s a => a ∈ s ∧ a ∈ lowerBounds s
def BddBelow.{u_1} : {α : Type u_1} → [inst : LE α] → Set α → Prop :=
fun {α} [LE α] s => (lowerBounds s).Nonempty
@[reducible] def EuclideanSpace.{u_7, u_8} : Type u_7 → Type u_8 → Type (max u_7 u_8) :=
fun 𝕜 n => PiLp 2 fun x => 𝕜
@EuclideanSpace.dist_eq : ∀ {𝕜 : Type u_1} [inst : RCLike 𝕜] {n : Type u_2} [inst_1 : Fintype n]
  (x y : EuclideanSpace 𝕜 n), dist x y = √(∑ i, dist (x i) (y i) ^ 2)
Real.sqrt_nonneg : ∀ (x : ℝ), 0 ≤ √x
@Real.sq_sqrt : ∀ {x : ℝ}, 0 ≤ x → √x ^ 2 = x
'Real.sq_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound]
'GP.plane_distance' depends on axioms: [propext, Classical.choice, Quot.sound]
'GP.Standard.lengths_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'GP.Standard.M_isLeast' depends on axioms: [propext, Classical.choice, Quot.sound]
'GP.candidates_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'GP.candidates_bddBelow' depends on axioms: [propext, Classical.choice, Quot.sound]
'GP.S_eq_geometric_inf' depends on axioms: [propext, Classical.choice, Quot.sound]
'GP.geometric_contact' depends on axioms: [propext, Classical.choice, Quot.sound]
'GP135.Tree.section5_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
'GP.network' depends on axioms: [propext, Classical.choice, Quot.sound]
'GP.finite_superset' depends on axioms: [propext, Classical.choice, Quot.sound]
'GP.gilbert_pollak' depends on axioms: [propext, Classical.choice, Quot.sound]
'GP.gilbert_pollak_standard' depends on axioms: [propext, Classical.choice, Quot.sound]
'GP.gilbert_pollak_library' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `crosscheck/foundations.exit`

```text
0
```

### `crosscheck/original.log`

```text
cwd=/workspace/work/full
2026-12-13T05:40:44Z
+ lake env lean --trust=0 -DwarningAsError=true -s 131072 --run audit/Dependencies.lean crosscheck/tables
GP.gilbert_pollak	26739	#[propext, Quot.sound, Classical.choice]
GP.gilbert_pollak_standard	27521	#[propext, Quot.sound, Classical.choice]
GP.gilbert_pollak_library	27530	#[propext, Quot.sound, Classical.choice]
mathlib-only statement component OrdinaryGilbertPollak._proof_3
mathlib-only statement component OrdinaryGilbertPollak
mathlib-only statement component OrdinaryGilbertPollak._proof_1
mathlib-only statement component OrdinaryGilbertPollak._proof_2
OrdinaryGilbertPollak	15080	#[propext, Quot.sound, Classical.choice]
GP.geometric_contact	26658	#[propext, Quot.sound, Classical.choice]
GP.S_eq_geometric_inf	16216	#[propext, Quot.sound, Classical.choice]
GP.Ultra.H_eq_integral	29583	#[propext, Quot.sound, Classical.choice]
GP.Ultra.p_eq_integral	29588	#[propext, Quot.sound, Classical.choice]
GP.Standard.M_isLeast	17136	#[propext, Quot.sound, Classical.choice]
GP.geoUltra_H_eq_M	15613	#[propext, Quot.sound, Classical.choice]
GP.tight_iff_standard	17195	#[propext, Quot.sound, Classical.choice]
GP.network	26545	#[propext, Quot.sound, Classical.choice]
GP135.Tree.section5_boundary	16432	#[propext, Quot.sound, Classical.choice]
modules=3603, local modules=73, local logical=1465
main local=1110, union=34149, direct edges=718079
compiler entries outside logical closure=323, axioms=#[propext, Quot.sound, Classical.choice]
+ set +x
2026-12-13T05:42:12Z
```

### `crosscheck/original.exit`

```text
0
```

### `crosscheck/compare.log`

```text
+ bash tools/crosscheck.sh compare crosscheck/tables /workspace/work/full/runs/all.Rbvu49nJ/tables
9e3f0fd0e8cb12a8fd09fde8040dc03c403a27b493462d3a24c2391a27ce105d  crosscheck/tables/modules.txt
9e3f0fd0e8cb12a8fd09fde8040dc03c403a27b493462d3a24c2391a27ce105d  /workspace/work/full/runs/all.Rbvu49nJ/tables/modules.txt
017ec0eefd37b4c67b0941423cbf281a39e4d6b44941d4397992829b1ed14ffe  crosscheck/tables/imports.tsv
017ec0eefd37b4c67b0941423cbf281a39e4d6b44941d4397992829b1ed14ffe  /workspace/work/full/runs/all.Rbvu49nJ/tables/imports.tsv
0440c99be52354cd992e83b9e702e0e3ffa602b4330463dcd62e5ff510edd538  crosscheck/tables/constants.tsv
0440c99be52354cd992e83b9e702e0e3ffa602b4330463dcd62e5ff510edd538  /workspace/work/full/runs/all.Rbvu49nJ/tables/constants.tsv
4ff234ee7bcb49351a06f472a6803ca426b84b817fb99e0bb4dd38d0c5261f49  crosscheck/tables/direct.tsv
4ff234ee7bcb49351a06f472a6803ca426b84b817fb99e0bb4dd38d0c5261f49  /workspace/work/full/runs/all.Rbvu49nJ/tables/direct.tsv
7ead6be66a726adf870b57c74931b80b6204126405b7047434ae7384b4c62283  crosscheck/tables/compiler.tsv
7ead6be66a726adf870b57c74931b80b6204126405b7047434ae7384b4c62283  /workspace/work/full/runs/all.Rbvu49nJ/tables/compiler.tsv
Identical module and constant graphs, including the 13 root columns
```

### `crosscheck/compare.exit`

```text
0
```

### `crosscheck/guide.log`

```text
+ python3 -B tools/guide.py /workspace/work/full/runs/all.Rbvu49nJ ../general-delivery/GP-Ordinary-guide.html
Guide verified 73 sources 700 theorems 785 anchors 771 distinct targets
```

### `crosscheck/guide.exit`

```text
0
```

## 3　每条具名定理的类型和传递公理

### `logs/clean-source.log`

```text
cwd=/workspace/work/full/runs/all.Rbvu49nJ/clean
start=2026-12-13T05:32:49Z
$ lake env python3 audit/source_check.py 
cwd: /workspace/work/full/runs/all.Rbvu49nJ/clean
LEAN_PATH: ././.lake/packages/Cli/.lake/build/lib/lean:././.lake/packages/batteries/.lake/build/lib/lean:././.lake/packages/Qq/.lake/build/lib/lean:././.lake/packages/aesop/.lake/build/lib/lean:././.lake/packages/proofwidgets/.lake/build/lib/lean:././.lake/packages/importGraph/.lake/build/lib/lean:././.lake/packages/LeanSearchClient/.lake/build/lib/lean:././.lake/packages/plausible/.lake/build/lib/lean:././.lake/packages/mathlib/.lake/build/lib/lean:././.lake/build/lib/lean:/workspace/work/lean-4.19.0-linux/lib/lean
workers: 3 files: 73
2026-12-13T05:32:50+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/Attach.lean
2026-12-13T05:32:53+00:00 exit_code=0
2026-12-13T05:32:50+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/Avoid.lean
2026-12-13T05:32:54+00:00 exit_code=0
2026-12-13T05:32:50+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/Base.lean
2026-12-13T05:32:53+00:00 exit_code=0
2026-12-13T05:32:53+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/Center.lean
2026-12-13T05:32:57+00:00 exit_code=0
2026-12-13T05:32:53+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/Chord.lean
2026-12-13T05:32:56+00:00 exit_code=0
2026-12-13T05:32:54+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/ChordCore.lean
2026-12-13T05:33:00+00:00 exit_code=0
2026-12-13T05:32:56+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/ChordVertex.lean
2026-12-13T05:33:00+00:00 exit_code=0
2026-12-13T05:32:57+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/Contact.lean
2026-12-13T05:33:00+00:00 exit_code=0
2026-12-13T05:33:00+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/Cut.lean
2026-12-13T05:33:03+00:00 exit_code=0
2026-12-13T05:33:00+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/CutBranches.lean
2026-12-13T05:33:03+00:00 exit_code=0
2026-12-13T05:33:00+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/CutFees.lean
2026-12-13T05:33:03+00:00 exit_code=0
2026-12-13T05:33:03+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/CutGraph.lean
2026-12-13T05:33:07+00:00 exit_code=0
2026-12-13T05:33:03+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/CutTree.lean
2026-12-13T05:33:06+00:00 exit_code=0
2026-12-13T05:33:03+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/Faces.lean
2026-12-13T05:33:08+00:00 exit_code=0
2026-12-13T05:33:06+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/FacesBase.lean
2026-12-13T05:33:09+00:00 exit_code=0
2026-12-13T05:33:07+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/FacesCount.lean
2026-12-13T05:33:12+00:00 exit_code=0
2026-12-13T05:33:08+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/FacesLocal.lean
2026-12-13T05:33:14+00:00 exit_code=0
2026-12-13T05:33:09+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/FacesRank.lean
2026-12-13T05:33:14+00:00 exit_code=0
2026-12-13T05:33:12+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/FacesVertex.lean
2026-12-13T05:33:17+00:00 exit_code=0
2026-12-13T05:33:14+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/Fees.lean
2026-12-13T05:33:19+00:00 exit_code=0
2026-12-13T05:33:14+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/Fork.lean
2026-12-13T05:33:17+00:00 exit_code=0
2026-12-13T05:33:17+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/Geometric.lean
2026-12-13T05:33:22+00:00 exit_code=0
2026-12-13T05:33:17+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/GeometricInf.lean
2026-12-13T05:33:20+00:00 exit_code=0
2026-12-13T05:33:19+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/Hull.lean
2026-12-13T05:33:21+00:00 exit_code=0
2026-12-13T05:33:20+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/HullBoundary.lean
2026-12-13T05:33:27+00:00 exit_code=0
2026-12-13T05:33:21+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/HullPlaced.lean
2026-12-13T05:33:24+00:00 exit_code=0
2026-12-13T05:33:22+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/HullPlane.lean
2026-12-13T05:33:27+00:00 exit_code=0
2026-12-13T05:33:24+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/HullReduction.lean
2026-12-13T05:33:27+00:00 exit_code=0
2026-12-13T05:33:27+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/HullSide.lean
2026-12-13T05:33:32+00:00 exit_code=0
2026-12-13T05:33:27+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/HullTriangle.lean
2026-12-13T05:33:32+00:00 exit_code=0
2026-12-13T05:33:27+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/Interior.lean
2026-12-13T05:33:31+00:00 exit_code=0
2026-12-13T05:33:31+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/InteriorBody.lean
2026-12-13T05:33:35+00:00 exit_code=0
2026-12-13T05:33:32+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/InteriorGraph.lean
2026-12-13T05:33:34+00:00 exit_code=0
2026-12-13T05:33:32+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/Layers.lean
2026-12-13T05:33:37+00:00 exit_code=0
2026-12-13T05:33:34+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/LayersIntegral.lean
2026-12-13T05:33:37+00:00 exit_code=0
2026-12-13T05:33:35+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/MST.lean
2026-12-13T05:33:39+00:00 exit_code=0
2026-12-13T05:33:37+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/MSTCount.lean
2026-12-13T05:33:39+00:00 exit_code=0
2026-12-13T05:33:37+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/MSTExchange.lean
2026-12-13T05:33:41+00:00 exit_code=0
2026-12-13T05:33:39+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/MSTGraph.lean
2026-12-13T05:33:43+00:00 exit_code=0
2026-12-13T05:33:39+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/MSTMinimum.lean
2026-12-13T05:33:43+00:00 exit_code=0
2026-12-13T05:33:41+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/MSTPath.lean
2026-12-13T05:33:44+00:00 exit_code=0
2026-12-13T05:33:43+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/MSTTree.lean
2026-12-13T05:33:46+00:00 exit_code=0
2026-12-13T05:33:43+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/Motion.lean
2026-12-13T05:33:51+00:00 exit_code=0
2026-12-13T05:33:44+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/MotionBalance.lean
2026-12-13T05:33:54+00:00 exit_code=0
2026-12-13T05:33:46+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/MotionBasic.lean
2026-12-13T05:33:52+00:00 exit_code=0
2026-12-13T05:33:51+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/MotionReady.lean
2026-12-13T05:33:55+00:00 exit_code=0
2026-12-13T05:33:52+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/MotionSlope.lean
2026-12-13T05:33:59+00:00 exit_code=0
2026-12-13T05:33:54+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/MotionTrial.lean
2026-12-13T05:34:00+00:00 exit_code=0
2026-12-13T05:33:55+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/Network.lean
2026-12-13T05:33:58+00:00 exit_code=0
2026-12-13T05:33:58+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/Planar.lean
2026-12-13T05:34:03+00:00 exit_code=0
2026-12-13T05:33:59+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/Problem.lean
2026-12-13T05:34:01+00:00 exit_code=0
2026-12-13T05:34:00+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/Rank.lean
2026-12-13T05:34:11+00:00 exit_code=0
2026-12-13T05:34:01+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/Real.lean
2026-12-13T05:34:04+00:00 exit_code=0
2026-12-13T05:34:03+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/Reduce.lean
2026-12-13T05:34:07+00:00 exit_code=0
2026-12-13T05:34:04+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/Rename.lean
2026-12-13T05:34:07+00:00 exit_code=0
2026-12-13T05:34:07+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/Rod.lean
2026-12-13T05:34:11+00:00 exit_code=0
2026-12-13T05:34:07+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/Scheme.lean
2026-12-13T05:34:12+00:00 exit_code=0
2026-12-13T05:34:11+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/Select.lean
2026-12-13T05:34:14+00:00 exit_code=0
2026-12-13T05:34:11+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/Standard.lean
2026-12-13T05:34:15+00:00 exit_code=0
2026-12-13T05:34:12+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/Star.lean
2026-12-13T05:34:22+00:00 exit_code=0
2026-12-13T05:34:14+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/Surgery.lean
2026-12-13T05:34:18+00:00 exit_code=0
2026-12-13T05:34:15+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/TightMST.lean
2026-12-13T05:34:18+00:00 exit_code=0
2026-12-13T05:34:18+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/Trial.lean
2026-12-13T05:34:20+00:00 exit_code=0
2026-12-13T05:34:18+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/Trim.lean
2026-12-13T05:34:22+00:00 exit_code=0
2026-12-13T05:34:20+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/Wind.lean
2026-12-13T05:34:28+00:00 exit_code=0
2026-12-13T05:34:22+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/WindPlane.lean
2026-12-13T05:34:30+00:00 exit_code=0
2026-12-13T05:34:22+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP/WindStep.lean
2026-12-13T05:34:27+00:00 exit_code=0
2026-12-13T05:34:27+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP.lean
2026-12-13T05:34:30+00:00 exit_code=0
2026-12-13T05:34:28+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP135/Geometry.lean
2026-12-13T05:34:36+00:00 exit_code=0
2026-12-13T05:34:30+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP135/Rules.lean
2026-12-13T05:34:34+00:00 exit_code=0
2026-12-13T05:34:30+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP135/Tree.lean
2026-12-13T05:34:34+00:00 exit_code=0
2026-12-13T05:34:34+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP135/Witness.lean
2026-12-13T05:34:40+00:00 exit_code=0
2026-12-13T05:34:34+00:00
$ lean -j1 --trust=0 -DwarningAsError=true GP135.lean
2026-12-13T05:34:37+00:00 exit_code=0
2026-12-13T05:34:36+00:00
$ lean -j1 --trust=0 -DwarningAsError=true --stdin  # stdin = GP/ChordCore.lean plus 9 private checks
GP.parallel_direction : ∀ (V W D : GP135.Plane), D ≠ 0 → ∃ a b c, (a ≠ 0 ∨ b ≠ 0) ∧ a • V - b • W = c • D
'_private._stdin.0.GP.parallel_direction' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.first_hit : ∀ {ι : Type} [inst : Fintype ι] (y v : ι → ℝ),
  (∀ (i : ι), 0 < y i) → (∃ i, v i < 0) → ∃ t, 0 < t ∧ (∀ (i : ι), 0 ≤ y i + t * v i) ∧ ∃ i, y i + t * v i = 0
'_private._stdin.0.GP.first_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.hit_square : ∀ {s u a b : ℝ},
  s ∈ Set.Ioo 0 1 →
    u ∈ Set.Ioo 0 1 →
      a ≠ 0 ∨ b ≠ 0 →
        ∀ (c : ℝ),
          ∃ t,
            0 < t ∧
              s + t * a ∈ Set.Icc 0 1 ∧
                u + t * b ∈ Set.Icc 0 1 ∧
                  0 ≤ 1 + t * c ∧ (s + t * a = 0 ∨ s + t * a = 1 ∨ u + t * b = 0 ∨ u + t * b = 1 ∨ 1 + t * c = 0)
'_private._stdin.0.GP.hit_square' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.interp_abs : ∀ {C V R c t r : ℝ},
  0 < t →
    0 < r → GP135.q * |C + t * V| ≤ (1 + t * c) * R → GP135.q * |C + r * -V| ≤ (1 + r * -c) * R → GP135.q * |C| ≤ R
'_private._stdin.0.GP.interp_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.endpoint_left : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {s : Finset L}
  {x : L → GP135.Plane} (f : GP.Fees u),
  GP.Spaced u s x →
    ∀ {P Q : GP.Pin L},
      P.Valid u s x →
        Q.Valid u s x → ∀ (B : Finset L), ¬P.Open → GP135.q * |P.cost f B - Q.cost f B| ≤ dist (P.pt x) (Q.pt x)
'_private._stdin.0.GP.endpoint_left' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.endpoint_either : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {s : Finset L}
  {x : L → GP135.Plane} (f : GP.Fees u),
  GP.Spaced u s x →
    ∀ {P Q : GP.Pin L},
      P.Valid u s x →
        Q.Valid u s x →
          ∀ (B : Finset L),
            ¬P.Open ∨ ¬Q.Open ∨ P.pt x = Q.pt x → GP135.q * |P.cost f B - Q.cost f B| ≤ dist (P.pt x) (Q.pt x)
'_private._stdin.0.GP.endpoint_either' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.shifted_pt : ∀ {L : Type} (P : GP.Pin L) (a t : ℝ) (x : L → GP135.Plane),
  (GP.shifted P a t).pt x = P.pt x + t • a • (x P.b - x P.a)
'_private._stdin.0.GP.shifted_pt' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.shifted_cost : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} (P : GP.Pin L) (a t : ℝ)
  (f : GP.Fees u) (B : Finset L), (GP.shifted P a t).cost f B = P.cost f B + t * (a * (f.p P.b B - f.p P.a B))
'_private._stdin.0.GP.shifted_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.ray_estimate : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {s : Finset L}
  {x : L → GP135.Plane} (f : GP.Fees u),
  GP.Spaced u s x →
    ∀ {P Q : GP.Pin L},
      P.Valid u s x →
        Q.Valid u s x →
          ∀ (B : Finset L),
            P.Open →
              Q.Open →
                ∀ {a b c : ℝ},
                  a ≠ 0 ∨ b ≠ 0 →
                    a • (x P.b - x P.a) - b • (x Q.b - x Q.a) = c • (P.pt x - Q.pt x) →
                      ∃ t,
                        0 < t ∧
                          GP135.q *
                              |P.cost f B - Q.cost f B +
                                  t * (a * (f.p P.b B - f.p P.a B) - b * (f.p Q.b B - f.p Q.a B))| ≤
                            (1 + t * c) * dist (P.pt x) (Q.pt x)
'_private._stdin.0.GP.ray_estimate' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-13T05:34:47+00:00 exit_code=0
2026-12-13T05:34:37+00:00
$ lean -j1 --trust=0 -DwarningAsError=true --stdin  # stdin = GP/ChordVertex.lean plus 3 private checks
@GP.interp_sq : ∀ {t X A B a b : ℝ},
  t ∈ Set.Icc 0 1 → |X - A| ≤ a → |X - B| ≤ b → (X - ((1 - t) * A + t * B)) ^ 2 ≤ ((1 - t) * a + t * b) ^ 2
'_private._stdin.0.GP.interp_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.vertex_sq : ∀ {t X A B r R l : ℝ},
  t ∈ Set.Icc 0 1 →
    0 ≤ r →
      0 ≤ l →
        r ≤ R →
          R ≤ max r l →
            l ≤ max r R →
              |X - A| ≤ r →
                |X - B| ≤ R →
                  (r < l → X ≠ A → |X - B| ≤ r + (l - r) / 2) →
                    3 * (X - ((1 - t) * A + t * B)) ^ 2 ≤ 4 * ((1 - t) * r ^ 2 + t * R ^ 2 - t * (1 - t) * l ^ 2)
'_private._stdin.0.GP.vertex_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.vertex_chord_sorted : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {s : Finset L}
  {x : L → GP135.Plane} (f : GP.Fees u),
  GP.Spaced u s x →
    ∀ {i : L},
      i ∈ s →
        ∀ {P : GP.Pin L},
          P.Valid u s x →
            u.d i P.a ≤ u.d i P.b → ∀ (B : Finset L), GP135.q * |f.p i B - P.cost f B| ≤ dist (x i) (P.pt x)
'_private._stdin.0.GP.vertex_chord_sorted' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-13T05:34:42+00:00 exit_code=0
2026-12-13T05:34:40+00:00
$ lean -j1 --trust=0 -DwarningAsError=true --stdin  # stdin = GP/CutTree.lean plus 1 private checks
@GP.Trial.reindex_sum : ∀ {S : Finset ℕ} {n : ℕ} (e : Fin n ≃ { x // x ∈ S }) (f : Fin n → ℝ) (g : ℕ → ℝ),
  (∀ (l : Fin n), f l = g ↑(e l)) → ∑ l, f l = ∑ k ∈ S, g k
'_private._stdin.0.GP.Trial.reindex_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-13T05:34:43+00:00 exit_code=0
2026-12-13T05:34:42+00:00
$ lean -j1 --trust=0 -DwarningAsError=true --stdin  # stdin = GP/HullTriangle.lean plus 1 private checks
GP.Hull.third : ∀ (i j : Fin 3), i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ ∀ (v : Fin 3), v = i ∨ v = j ∨ v = k
'_private._stdin.0.GP.Hull.third' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-13T05:34:47+00:00 exit_code=0
2026-12-13T05:34:43+00:00
$ lean -j1 --trust=0 -DwarningAsError=true --stdin  # stdin = GP/Interior.lean plus 2 private checks
@GP.Trial.pin_le : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L},
  r.Valid u → ∀ {i : ℕ}, i ∈ r.K → ∀ (l : GP.Hull.Form), ∃ a ∈ r.s, l (r.z i) ≤ l (r.x a)
'_private._stdin.0.GP.Trial.pin_le' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.support_max : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L},
  r.Valid u →
    GP.GTree r.V r.E →
      (∀ i ∈ r.I, ∀ (l : GP.Hull.Form), l ≠ 0 → ∃ j ∈ GP.neighbors r.E i, l (r.z i) < l (r.z j)) →
        ∀ (l : GP.Hull.Form), l ≠ 0 → ∃ a ∈ r.s, (∀ i ∈ r.V, l (r.z i) ≤ l (r.x a)) ∧ ∀ i ∈ r.I, l (r.z i) < l (r.x a)
'_private._stdin.0.GP.Trial.support_max' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-13T05:34:47+00:00 exit_code=0
2026-12-13T05:34:47+00:00
$ lean -j1 --trust=0 -DwarningAsError=true --stdin  # stdin = GP/InteriorBody.lean plus 1 private checks
GP.Trial.line_cont : ∀ (a b : GP135.Plane), Continuous fun t => (AffineMap.lineMap a b) t
'_private._stdin.0.GP.Trial.line_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-13T05:34:51+00:00 exit_code=0
2026-12-13T05:34:47+00:00
$ lean -j1 --trust=0 -DwarningAsError=true --stdin  # stdin = GP/Motion.lean plus 3 private checks
@GP.Trial.Ready.zero_of_fixed : ∀ {L : Type} {u : GP.Ultra L} {e : Finset (L × L)} [inst : Fintype L]
  [inst_1 : DecidableEq L] {f : GP.Fees u} {r : GP.Trial L},
  r.Ready f →
    GP.TightSet u r.s r.x e →
      ∀ {A : { x // x ∈ r.s } → GP135.Plane} {σ : ℕ → ℝ} {v : ℕ → GP135.Plane} {a : L},
        a ∈ r.s →
          (GP.Motion.pad r.s) A a = 0 →
            (GP.Motion.edgeRows r.x e) ((GP.Motion.pad r.s) A) = 0 →
              r.FixedBases ((GP.Motion.pad r.s) A) →
                r.SlideRate σ → r.Fit ((GP.Motion.pad r.s) A) σ v → GP.Motion.Parallel r.z v r.E → A = 0
'_private._stdin.0.GP.Trial.Ready.zero_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Ready.without_slider : ∀ {L : Type} {u : GP.Ultra L} {e : Finset (L × L)} [inst : Fintype L]
  [inst_1 : DecidableEq L] {f : GP.Fees u} {r : GP.Trial L},
  r.Ready f → GP.TightSet u r.s r.x e → ¬r.sliders.Nonempty → 2 * r.s.card ≤ e.card + 3
'_private._stdin.0.GP.Trial.Ready.without_slider' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Ready.with_slider : ∀ {L : Type} {u : GP.Ultra L} {e : Finset (L × L)} [inst : Fintype L]
  [inst_1 : DecidableEq L] {f : GP.Fees u} {r : GP.Trial L},
  r.Ready f → GP.TightSet u r.s r.x e → r.sliders.Nonempty → 2 * r.s.card ≤ e.card + 3
'_private._stdin.0.GP.Trial.Ready.with_slider' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-13T05:34:57+00:00 exit_code=0
2026-12-13T05:34:47+00:00
$ lean -j1 --trust=0 -DwarningAsError=true --stdin  # stdin = GP/Planar.lean plus 5 private checks
@GP.near_left : ∀ {L : Type} {u : GP.Ultra L} {s : Finset L} {x : L → GP135.Plane},
  GP.Spaced u s x →
    ∀ {P : GP.Pin L},
      P.Valid u s x →
        P.Open →
          ∀ {i : L},
            i ∈ s → dist (P.pt x) (x i) ≤ dist (P.pt x) (x P.a) → dist (x P.a) (x P.b) ≤ dist (x i) (x P.b) → i = P.a
'_private._stdin.0.GP.near_left' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.cancel_line : ∀ {A B C : GP135.Plane} {t : ℝ}, t ≠ 0 → (AffineMap.lineMap A B) t = (AffineMap.lineMap A C) t → B = C
'_private._stdin.0.GP.cancel_line' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.meet_time_le : ∀ {L : Type} {u : GP.Ultra L} {s : Finset L} {x : L → GP135.Plane},
  GP.Spaced u s x →
    ∀ {P Q : GP.Pin L}, P.Valid u s x → Q.Valid u s x → P.Open → Q.Open → P.pt x = Q.pt x → P.a = Q.a → P.t ≤ Q.t
'_private._stdin.0.GP.meet_time_le' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.meet_same : ∀ {L : Type} {u : GP.Ultra L} {s : Finset L} {x : L → GP135.Plane},
  GP.Spaced u s x →
    ∀ {P Q : GP.Pin L}, P.Valid u s x → Q.Valid u s x → P.Open → Q.Open → P.pt x = Q.pt x → P.a = Q.a → P = Q
'_private._stdin.0.GP.meet_same' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.meet_min : ∀ {L : Type} {u : GP.Ultra L} {s : Finset L} {x : L → GP135.Plane},
  GP.Spaced u s x →
    ∀ {P Q : GP.Pin L},
      P.Valid u s x →
        Q.Valid u s x →
          P.Open →
            Q.Open →
              P.pt x = Q.pt x →
                min (dist (P.pt x) (x P.a)) (dist (P.pt x) (x P.b)) ≤
                    min (dist (Q.pt x) (x Q.a)) (dist (Q.pt x) (x Q.b)) →
                  P = Q ∨ P = Q.rev
'_private._stdin.0.GP.meet_min' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-13T05:34:55+00:00 exit_code=0
2026-12-13T05:34:51+00:00
$ lean -j1 --trust=0 -DwarningAsError=true --stdin  # stdin = GP/Star.lean plus 1 private checks
@GP.triple_strict : ∀ {a b c : GP135.Plane},
  ‖a‖ = 1 →
    ‖b‖ = 1 →
      a + b + c = 0 → inner a b = -1 / 2 → ∀ (l : GP135.Plane →ₗ[ℝ] ℝ), l ≠ 0 → l a ≤ 0 → l b ≤ 0 → l c ≤ 0 → False
'_private._stdin.0.GP.triple_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-13T05:35:01+00:00 exit_code=0
checked=73 private batches=9 failures=0

end=2026-12-13T05:35:01Z
exit_code=0
```

### `logs/clean-axioms.log`

```text
cwd=/workspace/work/full/runs/all.Rbvu49nJ/clean
start=2026-12-13T05:35:01Z
$ lake env lean --trust=0 -DwarningAsError=true audit/Check.lean 
@GP.GTree.reindex : ∀ {ι κ : Type} [inst : DecidableEq ι] [inst_1 : DecidableEq κ] {V : Finset ι} {E : Finset (ι × ι)},
  GP.GTree V E → ∀ {φ : ι → κ}, Set.InjOn φ ↑V → GP.GTree (Finset.image φ V) (GP.remap φ E)
'GP.GTree.reindex' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.add_markers : ∀ {ι : Type} {V : Finset ℕ} {E : Finset (ℕ × ℕ)},
  GP.GTree V E →
    ∀ (K : Finset ι) (p h : ι → ℕ) (z : ℕ → GP135.Plane),
      Set.InjOn p ↑K →
        (∀ i ∈ K, h i ∈ V) →
          (∀ i ∈ K, p i ∉ V) →
            (∀ i ∈ K, z (h i) = z (p i)) →
              ∃ W F, GP.GTree W F ∧ Finset.image p K ⊆ W ∧ GP.total F z = GP.total E z ∧ W = V ∪ Finset.image p K
'GP.add_markers' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.mark_tree : ∀ {ι L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {s : Finset L}
  {x : L → GP135.Plane} {Y : Finset GP135.Plane} {E : Finset (GP135.Plane × GP135.Plane)} (f : GP.Fees u),
  GP.Spaced u s x →
    GP.GTree Y E →
      ∀ (K : Finset ι) (B : ι → Finset L) (P : ι → GP.Pin L),
        K.Nonempty →
          (∀ i ∈ K, (B i).Nonempty) →
            (∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (B i) (B j)) →
              K.biUnion B = Finset.univ →
                (∀ i ∈ K, (P i).Valid u s x) →
                  (∀ i ∈ K, (P i).pt x ∈ Y) →
                    ∃ r,
                      r.Valid u ∧
                        GP.GTree r.V r.E ∧
                          r.k = K.card ∧
                            r.s = s ∧ r.x = x ∧ r.R f = f.H + ∑ i ∈ K, (P i).cost f (B i) ∧ r.T = GP.total E id
'GP.mark_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.retarget : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L}
  {P : GP.Pin L}, r.Valid u → ∀ (i : ℕ), P.Valid u r.s r.x → (r.retarget i P).Valid u
'GP.Trial.Valid.retarget' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.retarget_R : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L}
  {P : GP.Pin L} {i : ℕ},
  r.Valid u →
    ∀ (f : GP.Fees u),
      i ∈ r.K → P.Valid u r.s r.x → GP135.q * r.R f - GP135.q * (r.retarget i P).R f ≤ dist (P.pt r.x) (r.z i)
'GP.Trial.Valid.retarget_R' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.retarget_T : ∀ {L : Type} {i j : ℕ} (r : GP.Trial L),
  GP.MST.Spanning r.V r.E →
    GP.MST.Adj r.E i j →
      (GP.neighbors r.E i).card = 1 →
        ∀ (P : GP.Pin L),
          dist (P.pt r.x) (r.z j) + dist (P.pt r.x) (r.z i) = dist (r.z i) (r.z j) →
            (r.retarget i P).T + dist (P.pt r.x) (r.z i) = r.T
'GP.Trial.retarget_T' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Best.avoid_terminal : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L}
  {r : GP.Trial L} {f : GP.Fees u} {i j : ℕ},
  r.Best f →
    GP.MST.Spanning r.V r.E →
      GP.MST.Adj r.E i j →
        i ∈ r.K →
          (GP.neighbors r.E i).card = 1 →
            ∀ {x : GP135.Plane},
              dist x (r.z j) + dist x (r.z i) = dist (r.z i) (r.z j) → 0 < dist x (r.z i) → ¬GP.OnGraph u r.s r.x x
'GP.Trial.Best.avoid_terminal' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Best.avoid_open : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L}
  {f : GP.Fees u},
  r.Best f →
    GP.GTree r.V r.E →
      (∀ i ∈ r.I, 3 ≤ (GP.neighbors r.E i).card) →
        3 ≤ r.k →
          (∀ e ∈ r.E, r.z e.1 ≠ r.z e.2) →
            ∀ e ∈ r.E, ∀ t ∈ Set.Ioo 0 1, ¬GP.OnGraph u r.s r.x ((AffineMap.lineMap (r.z e.1) (r.z e.2)) t)
'GP.Trial.Best.avoid_open' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.nonneg : ∀ {L : Type} (u : GP.Ultra L) (i j : L), 0 ≤ u.d i j
'GP.Ultra.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Pin.vertex_pt : ∀ {L : Type} (i : L) (x : L → GP135.Plane), (GP.Pin.vertex i).pt x = x i
'GP.Pin.vertex_pt' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Pin.vertex_cost : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} (f : GP.Fees u) (i : L)
  (B : Finset L), (GP.Pin.vertex i).cost f B = f.p i B
'GP.Pin.vertex_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Pin.vertex_valid : ∀ {L : Type} {u : GP.Ultra L} {s : Finset L} {x : L → GP135.Plane} {i : L},
  i ∈ s → (GP.Pin.vertex i).Valid u s x
'GP.Pin.vertex_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.endsA : ∀ {L : Type} [inst : DecidableEq L] {r : GP.Trial L} {i : ℕ}, i ∈ r.K → (r.P i).a ∈ r.usedEnds
'GP.Trial.endsA' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.endsB : ∀ {L : Type} [inst : DecidableEq L] {r : GP.Trial L} {i : ℕ}, i ∈ r.K → (r.P i).b ∈ r.usedEnds
'GP.Trial.endsB' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.used_sub : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L},
  r.Valid u → r.usedEnds ⊆ r.s
'GP.Trial.Valid.used_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.le_total : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {f : GP.Fees u}
  {r : GP.Trial L}, r.Valid u → 0 ≤ r.D f → r.T ≤ GP135.q * f.H
'GP.Trial.Valid.le_total' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.node_bound : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {f : GP.Fees u}
  {r : GP.Trial L}, r.Valid u → 0 ≤ r.D f → ∀ {c i : ℕ}, c ∈ r.V → i ∈ r.V → dist (r.z i) (r.z c) ≤ GP135.q * f.H
'GP.Trial.Valid.node_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.end_bound : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {f : GP.Fees u}
  {r : GP.Trial L},
  r.Valid u → 0 ≤ r.D f → ∀ {c : ℕ}, c ∈ r.V → ∀ {a : L}, a ∈ r.usedEnds → dist (r.x a) (r.z c) ≤ f.radius
'GP.Trial.Valid.end_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.shifted_box : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {f : GP.Fees u}
  {r : GP.Trial L}, r.Valid u → 0 ≤ r.D f → ∀ {c : ℕ}, c ∈ r.V → r.shifted c ∈ GP.Scheme.box L f.radius
'GP.Trial.Valid.shifted_box' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.record_mark : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L}
  {n : ℕ} (h : r.Valid u) (hv : r.V ⊆ Finset.range n) (c : ℕ) {i : ℕ},
  i ∈ r.K → (h.record hv c).B i = r.B i ∧ (h.record hv c).P i = r.P i
'GP.Trial.Valid.record_mark' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.record_node : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L}
  {n : ℕ} (h : r.Valid u) (hv : r.V ⊆ Finset.range n) (c : ℕ) {i : ℕ}, i ∈ r.V → (h.record hv c).z i = r.z i - r.z c
'GP.Trial.Valid.record_node' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.record_end : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L}
  {n : ℕ} (h : r.Valid u) (hv : r.V ⊆ Finset.range n) (c : ℕ) {a : L},
  a ∈ r.usedEnds → (h.record hv c).x a = r.x a - r.z c
'GP.Trial.Valid.record_end' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.record_valid : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L}
  {r : GP.Trial L} {n : ℕ} (h : r.Valid u) (hv : r.V ⊆ Finset.range n) (c : ℕ), (h.record hv c).Valid u
'GP.Trial.Valid.record_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.record_score : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L}
  {r : GP.Trial L} {n : ℕ} (h : r.Valid u) (hv : r.V ⊆ Finset.range n) (c : ℕ) (f : GP.Fees u),
  (h.record hv c).score f = r.score f
'GP.Trial.Valid.record_score' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.scores_of_small : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L}
  {f : GP.Fees u} {r : GP.Trial L}, r.Valid u → 0 ≤ r.D f → r.V.card ≤ 2 * r.k → r.score f ∈ GP.scores f r.k f.radius
'GP.Trial.Valid.scores_of_small' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.pin_cost_unique : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {s : Finset L}
  {x : L → GP135.Plane} (f : GP.Fees u),
  GP.Spaced u s x →
    ∀ {P Q : GP.Pin L}, P.Valid u s x → Q.Valid u s x → P.pt x = Q.pt x → ∀ (B : Finset L), P.cost f B = Q.cost f B
'GP.pin_cost_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.graphPot_pin : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {s : Finset L}
  {x : L → GP135.Plane} (f : GP.Fees u),
  GP.Spaced u s x → ∀ {P : GP.Pin L}, P.Valid u s x → ∀ (B : Finset L), GP.graphPot f s x B (P.pt x) = P.cost f B
'GP.graphPot_pin' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.graphPot_vertex : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {s : Finset L}
  {x : L → GP135.Plane} (f : GP.Fees u),
  GP.Spaced u s x → ∀ {i : L}, i ∈ s → ∀ (B : Finset L), GP.graphPot f s x B (x i) = f.p i B
'GP.graphPot_vertex' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.graphPot_chord : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {s : Finset L}
  {x : L → GP135.Plane} (f : GP.Fees u),
  GP.Spaced u s x →
    ∀ {z w : GP135.Plane},
      GP.OnGraph u s x z →
        GP.OnGraph u s x w → ∀ (B : Finset L), GP135.q * |GP.graphPot f s x B z - GP.graphPot f s x B w| ≤ dist z w
'GP.graphPot_chord' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.graphPot_edge : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {s : Finset L}
  {x : L → GP135.Plane} (f : GP.Fees u),
  GP.Spaced u s x →
    ∀ {b : GP135.Tri} {v : Fin 3 → L},
      (∀ (i : Fin 3), v i ∈ s) →
        (∀ (i : Fin 3), b i = x (v i)) →
          (∀ (i j : Fin 3), dist (x (v i)) (x (v j)) = u.d (v i) (v j)) →
            ∀ (B : Finset L) (i j : Fin 3),
              i ≠ j →
                ∀ t ∈ Set.Icc 0 1, GP.graphPot f s x B (GP135.edge b i j t) = GP135.interp (fun k => f.p (v k) B) i j t
'GP.graphPot_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.triangle_chord : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {s : Finset L}
  {x : L → GP135.Plane} (f : GP.Fees u),
  GP.Spaced u s x →
    ∀ {b : GP135.Tri} {v : Fin 3 → L},
      (∀ (i : Fin 3), v i ∈ s) →
        (∀ (i : Fin 3), b i = x (v i)) →
          (∀ (i j : Fin 3), dist (x (v i)) (x (v j)) = u.d (v i) (v j)) →
            ∀ (B : Finset L), GP135.BoundaryChord b fun i => f.p (v i) B
'GP.triangle_chord' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.triangle_contact : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {s : Finset L}
  {x : L → GP135.Plane} (f : GP.Fees u),
  GP.Spaced u s x →
    ∀ {b : GP135.Tri} {v : Fin 3 → L},
      (∀ (i : Fin 3), v i ∈ s) →
        (∀ (i : Fin 3), b i = x (v i)) →
          (∀ (i j : Fin 3), dist (x (v i)) (x (v j)) = u.d (v i) (v j)) →
            ∀ (T : GP135.Tree L),
              T.Partition → GP135.Tree.Placed b T → GP135.q * GP135.Tree.R f.H (GP.graphPot f s x) T ≤ T.length
'GP.triangle_contact' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Pin.Valid.as_vertex : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {s : Finset L}
  {x : L → GP135.Plane} {P : GP.Pin L},
  P.Valid u s x → ¬P.Open → ∃ i ∈ s, P.pt x = x i ∧ ∀ (f : GP.Fees u) (B : Finset L), P.cost f B = f.p i B
'GP.Pin.Valid.as_vertex' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.chord : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {s : Finset L}
  {x : L → GP135.Plane} (f : GP.Fees u),
  GP.Spaced u s x →
    ∀ {P Q : GP.Pin L},
      P.Valid u s x → Q.Valid u s x → ∀ (B : Finset L), GP135.q * |P.cost f B - Q.cost f B| ≤ dist (P.pt x) (Q.pt x)
'GP.chord' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.q_sq : GP135.q ^ 2 = 3 / 4
'GP.q_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.vertex_chord : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {s : Finset L}
  {x : L → GP135.Plane} (f : GP.Fees u),
  GP.Spaced u s x →
    ∀ {i : L},
      i ∈ s → ∀ {P : GP.Pin L}, P.Valid u s x → ∀ (B : Finset L), GP135.q * |f.p i B - P.cost f B| ≤ dist (x i) (P.pt x)
'GP.vertex_chord' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.geometric_contact : ∀ {L ι J : Type} [inst : Fintype L] [inst_1 : DecidableEq L] (u : GP.Ultra L) {s : Finset L}
  {x : L → GP135.Plane},
  GP.Spaced u s x →
    ∀ (K : Finset ι) (B : ι → Finset L) (P : ι → GP.Pin L),
      K.Nonempty →
        (∀ i ∈ K, (B i).Nonempty) →
          (∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (B i) (B j)) →
            K.biUnion B = Finset.univ →
              (∀ i ∈ K, (P i).Valid u s x) →
                ∀ (F : Finset J) (a b : J → GP135.Plane),
                  IsConnected (GP.rodUnion F a b) →
                    (∀ i ∈ K, (P i).pt x ∈ GP.rodUnion F a b) →
                      GP135.q * (u.H + ∑ i ∈ K, (P i).cost u.fees (B i)) ≤ ∑ j ∈ F, dist (a j) (b j)
'GP.geometric_contact' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Best.piece_bound : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L}
  {f : GP.Fees u} {P : GP.Pin L} {M V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i : ℕ},
  r.Best f →
    GP.Ends V E →
      GP.Linked V E →
        M ⊆ r.K →
          M ⊆ V →
            i ∈ V →
              i ∉ M →
                M.card + 1 < r.k →
                  P.Valid u r.s r.x → GP135.q * r.payable f P M ≤ GP.total E (Function.update r.z i (P.pt r.x))
'GP.Trial.Best.piece_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Best.limb_bound : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L}
  {f : GP.Fees u} {P : GP.Pin L} {i j : ℕ},
  r.Best f →
    GP.MST.Spanning r.V r.E →
      (∀ i ∈ r.I, 3 ≤ (GP.neighbors r.E i).card) →
        2 ≤ (GP.neighbors r.E i).card →
          GP.MST.Adj r.E i j →
            P.Valid u r.s r.x →
              GP135.q * r.payable f P (GP.Cut.marks r.K r.V r.E i j) ≤
                GP.total (GP.Cut.limb r.V r.E i j) (Function.update r.z i (P.pt r.x))
'GP.Trial.Best.limb_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.payable_biUnion : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L}
  {r : GP.Trial L} {P : GP.Pin L},
  r.Valid u →
    ∀ (f : GP.Fees u),
      P.Valid u r.s r.x →
        ∀ {S : Finset ℕ} {A : ℕ → Finset ℕ},
          (∀ i ∈ S, A i ⊆ r.K) → (↑S).PairwiseDisjoint A → r.payable f P (S.biUnion A) ≤ ∑ i ∈ S, r.payable f P (A i)
'GP.Trial.Valid.payable_biUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Best.no_branch_contact : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L}
  {r : GP.Trial L} {f : GP.Fees u} {i : ℕ},
  r.Best f →
    GP.MST.Spanning r.V r.E →
      (∀ i ∈ r.I, 3 ≤ (GP.neighbors r.E i).card) →
        i ∈ r.V → 2 ≤ (GP.neighbors r.E i).card → ¬GP.OnGraph u r.s r.x (r.z i)
'GP.Trial.Best.no_branch_contact' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Best.leaves : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L}
  {f : GP.Fees u},
  r.Best f →
    GP.GTree r.V r.E → (∀ i ∈ r.I, 3 ≤ (GP.neighbors r.E i).card) → 3 ≤ r.k → ∀ i ∈ r.K, (GP.neighbors r.E i).card = 1
'GP.Trial.Best.leaves' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Best.avoid_inner : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L}
  {f : GP.Fees u},
  r.Best f →
    GP.GTree r.V r.E → (∀ i ∈ r.I, 3 ≤ (GP.neighbors r.E i).card) → 3 ≤ r.k → ∀ i ∈ r.I, ¬GP.OnGraph u r.s r.x (r.z i)
'GP.Trial.Best.avoid_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.payable_two : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L}
  {P : GP.Pin L} {M N : Finset ℕ},
  r.Valid u →
    ∀ (f : GP.Fees u), P.Valid u r.s r.x → Disjoint M N → M ∪ N = r.K → r.payable f P M + r.payable f P N = r.R f
'GP.Trial.Valid.payable_two' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Best.avoid_between : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L}
  {r : GP.Trial L} {f : GP.Fees u} {i j : ℕ},
  r.Best f →
    GP.MST.Spanning r.V r.E →
      (∀ i ∈ r.I, 3 ≤ (GP.neighbors r.E i).card) →
        GP.MST.Adj r.E i j →
          i ∈ r.I →
            j ∈ r.I →
              ∀ {x : GP135.Plane}, dist x (r.z j) + dist x (r.z i) = dist (r.z i) (r.z j) → ¬GP.OnGraph u r.s r.x x
'GP.Trial.Best.avoid_between' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.Cut.marks_sub : ∀ (K V : Finset ℕ) (E : Finset (ℕ × ℕ)) (i j : ℕ), GP.Cut.marks K V E i j ⊆ K
'GP.Cut.marks_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.marks_disjoint : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j : ℕ},
  GP.MST.Spanning V E → GP.MST.Adj E i j → ∀ (K : Finset ℕ), Disjoint (GP.Cut.marks K V E i j) (GP.Cut.marks K V E j i)
'GP.Cut.marks_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.marks_cover : ∀ {V K : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j : ℕ},
  GP.MST.Spanning V E → GP.MST.Adj E i j → K ⊆ V → GP.Cut.marks K V E i j ∪ GP.Cut.marks K V E j i = K
'GP.Cut.marks_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.marks_card : ∀ {V K : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j : ℕ},
  GP.MST.Spanning V E →
    GP.MST.Adj E i j → K ⊆ V → (GP.Cut.marks K V E i j).card + (GP.Cut.marks K V E j i).card = K.card
'GP.Cut.marks_card' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.fan_sides : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i : ℕ},
  GP.MST.Spanning V E → i ∈ V → (GP.neighbors E i).biUnion (GP.Cut.side V E i) = V.erase i
'GP.Cut.fan_sides' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.fan_limbs : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i : ℕ},
  GP.MST.Spanning V E → i ∈ V → (GP.neighbors E i).biUnion (GP.Cut.limb V E i) = E
'GP.Cut.fan_limbs' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.fan_marks : ∀ {V K : Finset ℕ} {E : Finset (ℕ × ℕ)} {i : ℕ},
  GP.MST.Spanning V E → i ∈ V → K ⊆ V → (GP.neighbors E i).biUnion (GP.Cut.marks K V E i) = K.erase i
'GP.Cut.fan_marks' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.disjoint_limbs : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)},
  GP.MST.Spanning V E → ∀ (i : ℕ) {S : Finset ℕ}, S ⊆ GP.neighbors E i → (↑S).PairwiseDisjoint (GP.Cut.limb V E i)
'GP.Cut.disjoint_limbs' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.disjoint_marks : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)},
  GP.MST.Spanning V E →
    ∀ (i : ℕ) (K : Finset ℕ) {S : Finset ℕ}, S ⊆ GP.neighbors E i → (↑S).PairwiseDisjoint (GP.Cut.marks K V E i)
'GP.Cut.disjoint_marks' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.fan_total : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i : ℕ},
  GP.MST.Spanning V E →
    i ∈ V → ∀ (z : ℕ → GP135.Plane), ∑ j ∈ GP.neighbors E i, GP.total (GP.Cut.limb V E i j) z = GP.total E z
'GP.Cut.fan_total' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.fan_sum : ∀ {V K : Finset ℕ} {E : Finset (ℕ × ℕ)} {i : ℕ},
  GP.MST.Spanning V E →
    i ∈ V → K ⊆ V → ∀ (g : ℕ → ℝ), ∑ j ∈ GP.neighbors E i, ∑ k ∈ GP.Cut.marks K V E i j, g k = ∑ k ∈ K.erase i, g k
'GP.Cut.fan_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.child_marks : ∀ {V K : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j : ℕ},
  GP.MST.Spanning V E →
    GP.MST.Adj E i j →
      K ⊆ V → ((GP.neighbors E j).erase i).biUnion (GP.Cut.marks K V E j) = (GP.Cut.marks K V E i j).erase j
'GP.Cut.child_marks' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.child_limbs : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j : ℕ},
  GP.MST.Spanning V E →
    GP.MST.Adj E i j →
      ((GP.neighbors E j).erase i).biUnion (GP.Cut.limb V E j) = (GP.Cut.limb V E i j).erase (GP.Cut.rod E i j)
'GP.Cut.child_limbs' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.marks_nonempty : ∀ {V K : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j : ℕ},
  GP.MST.Spanning V E →
    (∀ a ∈ V \ K, 3 ≤ (GP.neighbors E a).card) → GP.MST.Adj E i j → (GP.Cut.marks K V E i j).Nonempty
'GP.Cut.marks_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.marks_two : ∀ {V K : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j : ℕ},
  GP.MST.Spanning V E →
    (∀ a ∈ V \ K, 3 ≤ (GP.neighbors E a).card) →
      GP.MST.Adj E i j → 2 ≤ (GP.neighbors E j).card → 2 ≤ (GP.Cut.marks K V E i j).card
'GP.Cut.marks_two' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.group_disjoint : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L}
  {r : GP.Trial L} {M N : Finset ℕ},
  r.Valid u → M ⊆ r.K → N ⊆ r.K → Disjoint M N → Disjoint (M.biUnion r.B) (N.biUnion r.B)
'GP.Trial.Valid.group_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.complement : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L}
  {M : Finset ℕ}, r.Valid u → M ⊆ r.K → (r.K \ M).biUnion r.B = Finset.univ \ M.biUnion r.B
'GP.Trial.Valid.complement' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.missing : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L}
  {M : Finset ℕ}, r.Valid u → M ⊆ r.K → M.card < r.k → (Finset.univ \ M.biUnion r.B).Nonempty
'GP.Trial.Valid.missing' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.piece : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L}
  {P : GP.Pin L} {M V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i : ℕ},
  r.Valid u →
    GP.Ends V E →
      GP.Linked V E → M ⊆ r.K → M ⊆ V → i ∈ V → i ∉ M → M.card < r.k → P.Valid u r.s r.x → (r.piece V E M i P).Valid u
'GP.Trial.Valid.piece' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.piece_k : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {M : Finset ℕ} {i : ℕ} (r : GP.Trial L)
  (V : Finset ℕ) (E : Finset (ℕ × ℕ)) (P : GP.Pin L), i ∉ M → (r.piece V E M i P).k = M.card + 1
'GP.Trial.piece_k' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.piece_R : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {P : GP.Pin L}
  {M : Finset ℕ} {i : ℕ} (r : GP.Trial L) (f : GP.Fees u) (V : Finset ℕ) (E : Finset (ℕ × ℕ)),
  P.Valid u r.s r.x → i ∉ M → (r.piece V E M i P).R f = r.payable f P M
'GP.Trial.piece_R' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.merge_le : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L}
  {P : GP.Pin L} {M : Finset ℕ},
  r.Valid u →
    ∀ (f : GP.Fees u), P.Valid u r.s r.x → M ⊆ r.K → (∀ a ∈ r.K \ M, r.z a = P.pt r.x) → r.R f ≤ r.payable f P M
'GP.Trial.Valid.merge_le' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Best.marks_inj : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L}
  {f : GP.Fees u}, r.Best f → Set.InjOn r.z ↑r.K
'GP.Trial.Best.marks_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.Cut.rod_cases : ∀ (E : Finset (ℕ × ℕ)) (i j : ℕ), GP.Cut.rod E i j = (i, j) ∨ GP.Cut.rod E i j = (j, i)
'GP.Cut.rod_cases' depends on axioms: [propext, Quot.sound]
@GP.Cut.rod_mem : ∀ {E : Finset (ℕ × ℕ)} {i j : ℕ}, GP.MST.Adj E i j → GP.Cut.rod E i j ∈ E
'GP.Cut.rod_mem' depends on axioms: [propext, Quot.sound]
@GP.Cut.rod_swap : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j : ℕ},
  GP.MST.Spanning V E → GP.MST.Adj E i j → GP.Cut.rod E j i = GP.Cut.rod E i j
'GP.Cut.rod_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.adj_ne : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j : ℕ}, GP.MST.Spanning V E → GP.MST.Adj E i j → i ≠ j
'GP.Cut.adj_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.sep : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j : ℕ},
  GP.MST.Spanning V E → GP.MST.Adj E i j → ¬GP.MST.Reach (E.erase (GP.Cut.rod E i j)) i j
'GP.Cut.sep' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.mem_side : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j k : ℕ},
  k ∈ GP.Cut.side V E i j ↔ k ∈ V ∧ GP.MST.Reach (E.erase (GP.Cut.rod E i j)) j k
'GP.Cut.mem_side' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.Cut.side_subset : ∀ (V : Finset ℕ) (E : Finset (ℕ × ℕ)) (i j : ℕ), GP.Cut.side V E i j ⊆ V
'GP.Cut.side_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.side_self : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j : ℕ},
  GP.MST.Spanning V E → GP.MST.Adj E i j → j ∈ GP.Cut.side V E i j
'GP.Cut.side_self' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.side_excl : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j : ℕ},
  GP.MST.Spanning V E → GP.MST.Adj E i j → i ∉ GP.Cut.side V E i j
'GP.Cut.side_excl' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.side_other : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)},
  GP.MST.Spanning V E →
    ∀ {i j : ℕ} {e : ℕ × ℕ}, e ∈ E → e ≠ GP.Cut.rod E i j → (e.1 ∈ GP.Cut.side V E i j ↔ e.2 ∈ GP.Cut.side V E i j)
'GP.Cut.side_other' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.side_step : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j a b : ℕ},
  GP.MST.Spanning V E →
    GP.MST.Adj E i j → GP.MST.Adj E a b → a ∈ GP.Cut.side V E i j → b ∈ GP.Cut.side V E i j ∨ a = j ∧ b = i
'GP.Cut.side_step' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.side_disjoint : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j : ℕ},
  GP.MST.Spanning V E → GP.MST.Adj E i j → Disjoint (GP.Cut.side V E i j) (GP.Cut.side V E j i)
'GP.Cut.side_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.side_cover : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j : ℕ},
  GP.MST.Spanning V E → GP.MST.Adj E i j → GP.Cut.side V E i j ∪ GP.Cut.side V E j i = V
'GP.Cut.side_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.mem_side_opp : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j k : ℕ},
  GP.MST.Spanning V E → GP.MST.Adj E i j → k ∈ V → (k ∈ GP.Cut.side V E i j ↔ k ∉ GP.Cut.side V E j i)
'GP.Cut.mem_side_opp' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.sibling_disjoint : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j k : ℕ},
  GP.MST.Spanning V E →
    GP.MST.Adj E i j → GP.MST.Adj E i k → j ≠ k → Disjoint (GP.Cut.side V E i j) (GP.Cut.side V E i k)
'GP.Cut.sibling_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.side_strict : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j k : ℕ},
  GP.MST.Spanning V E → GP.MST.Adj E i j → GP.MST.Adj E j k → k ≠ i → GP.Cut.side V E j k ⊂ GP.Cut.side V E i j
'GP.Cut.side_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.neighbor_of_side : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j k : ℕ},
  GP.MST.Spanning V E → GP.MST.Adj E i j → GP.MST.Adj E i k → k ∈ GP.Cut.side V E i j → k = j
'GP.Cut.neighbor_of_side' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.side_exists : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i k : ℕ},
  GP.MST.Spanning V E → i ∈ V → k ∈ V → k ≠ i → ∃ j, GP.MST.Adj E i j ∧ k ∈ GP.Cut.side V E i j
'GP.Cut.side_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.mem_limb : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j : ℕ} {e : ℕ × ℕ},
  e ∈ GP.Cut.limb V E i j ↔ e ∈ E ∧ (e.1 ∈ GP.Cut.side V E i j ∨ e.2 ∈ GP.Cut.side V E i j)
'GP.Cut.mem_limb' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.Cut.limb_subset : ∀ (V : Finset ℕ) (E : Finset (ℕ × ℕ)) (i j : ℕ), GP.Cut.limb V E i j ⊆ E
'GP.Cut.limb_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.rod_limb : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j : ℕ},
  GP.MST.Spanning V E → GP.MST.Adj E i j → GP.Cut.rod E i j ∈ GP.Cut.limb V E i j
'GP.Cut.rod_limb' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.limb_ends_aux : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j a b : ℕ},
  GP.MST.Spanning V E →
    GP.MST.Adj E i j →
      GP.MST.Adj E a b → a ∈ GP.Cut.side V E i j ∨ b ∈ GP.Cut.side V E i j → a ∈ insert i (GP.Cut.side V E i j)
'GP.Cut.limb_ends_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.limb_ends : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j : ℕ},
  GP.MST.Spanning V E → GP.MST.Adj E i j → GP.Ends (insert i (GP.Cut.side V E i j)) (GP.Cut.limb V E i j)
'GP.Cut.limb_ends' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.limb_link : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j : ℕ},
  GP.MST.Spanning V E → GP.MST.Adj E i j → GP.Linked (insert i (GP.Cut.side V E i j)) (GP.Cut.limb V E i j)
'GP.Cut.limb_link' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.limb_disjoint : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j k : ℕ},
  GP.MST.Spanning V E →
    GP.MST.Adj E i j → GP.MST.Adj E i k → j ≠ k → Disjoint (GP.Cut.limb V E i j) (GP.Cut.limb V E i k)
'GP.Cut.limb_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.limb_exists : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i : ℕ},
  GP.MST.Spanning V E → i ∈ V → ∀ {e : ℕ × ℕ}, e ∈ E → ∃ j, GP.MST.Adj E i j ∧ e ∈ GP.Cut.limb V E i j
'GP.Cut.limb_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.mem_strip : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j : ℕ},
  GP.MST.Spanning V E →
    GP.MST.Adj E i j →
      ∀ {e : ℕ × ℕ},
        e ∈ (GP.Cut.limb V E i j).erase (GP.Cut.rod E i j) ↔
          e ∈ E ∧ e.1 ∈ GP.Cut.side V E i j ∧ e.2 ∈ GP.Cut.side V E i j
'GP.Cut.mem_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.limb_union_strip : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j : ℕ},
  GP.MST.Spanning V E → GP.MST.Adj E i j → GP.Cut.limb V E i j ∪ (GP.Cut.limb V E j i).erase (GP.Cut.rod E j i) = E
'GP.Cut.limb_union_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.limb_disjoint_strip : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j : ℕ},
  GP.MST.Spanning V E →
    GP.MST.Adj E i j → Disjoint (GP.Cut.limb V E i j) ((GP.Cut.limb V E j i).erase (GP.Cut.rod E j i))
'GP.Cut.limb_disjoint_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.Cut.rod_dist : ∀ (E : Finset (ℕ × ℕ)) (z : ℕ → GP135.Plane) (i j : ℕ),
  dist (z (GP.Cut.rod E i j).1) (z (GP.Cut.rod E i j).2) = dist (z i) (z j)
'GP.Cut.rod_dist' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.limb_total : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j : ℕ},
  GP.MST.Spanning V E →
    GP.MST.Adj E i j →
      ∀ (z : ℕ → GP135.Plane),
        GP.total (GP.Cut.limb V E i j) z =
          dist (z i) (z j) + GP.total ((GP.Cut.limb V E i j).erase (GP.Cut.rod E i j)) z
'GP.Cut.limb_total' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.limb_total_update : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j : ℕ},
  GP.MST.Spanning V E →
    GP.MST.Adj E i j →
      ∀ (z : ℕ → GP135.Plane) (x : GP135.Plane),
        GP.total (GP.Cut.limb V E i j) (Function.update z i x) =
          dist x (z j) + GP.total ((GP.Cut.limb V E i j).erase (GP.Cut.rod E i j)) z
'GP.Cut.limb_total_update' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Cut.split_total : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j : ℕ},
  GP.MST.Spanning V E →
    GP.MST.Adj E i j →
      ∀ (z : ℕ → GP135.Plane) {x : GP135.Plane},
        dist x (z j) + dist x (z i) = dist (z i) (z j) →
          GP.total (GP.Cut.limb V E i j) (Function.update z i x) +
              GP.total (GP.Cut.limb V E j i) (Function.update z j x) =
            GP.total E z
'GP.Cut.split_total' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.join : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L}
  {b : GP135.Tri} {i : ℕ},
  r.Valid u →
    GP.MST.Spanning r.V r.E →
      GP135.Inside b (r.z i) →
        ∀ {S : Finset ℕ},
          S ⊆ GP.neighbors r.E i →
            S.Nonempty →
              (∀ j ∈ S,
                  r.Encoded b j (GP.Cut.marks r.K r.V r.E i j) ((GP.Cut.limb r.V r.E i j).erase (GP.Cut.rod r.E i j))) →
                r.Encoded b i (S.biUnion (GP.Cut.marks r.K r.V r.E i)) (S.biUnion (GP.Cut.limb r.V r.E i))
'GP.Trial.Valid.join' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.as_subtree : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L}
  {b : GP135.Tri} {i j : ℕ},
  r.Valid u →
    r.Full →
      GP.MST.Spanning r.V r.E →
        (∀ i ∈ r.I, GP135.Inside b (r.z i)) →
          (∀ i ∈ r.K, GP135.OnSide b (r.z i)) →
            GP.MST.Adj r.E i j →
              r.Encoded b j (GP.Cut.marks r.K r.V r.E i j) ((GP.Cut.limb r.V r.E i j).erase (GP.Cut.rod r.E i j))
'GP.Trial.Valid.as_subtree' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.as_tree : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L},
  r.Valid u →
    r.Full →
      GP.GTree r.V r.E →
        ∀ {b : GP135.Tri},
          (∀ i ∈ r.I, GP135.Inside b (r.z i)) →
            (∀ i ∈ r.K, GP135.OnSide b (r.z i)) →
              ∃ t,
                t.Partition ∧
                  GP135.Tree.Placed b t ∧
                    t.length = r.T ∧ ∀ (g : GP135.Pot L), GP135.Tree.leafSum g t = ∑ i ∈ r.K, g (r.B i) (r.z i)
'GP.Trial.Valid.as_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.outside_off : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane},
  GP.Drawing s E x → ∀ {z : GP135.Plane}, z ∈ GP.StrictOutside s x → ¬GP.OnDrawing s E x z
'GP.Wind.outside_off' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.far_abscissa : ∀ {L : Type} (s : Finset L) (x : L → GP135.Plane) (c : ℝ) (f : GP135.Plane →ₗ[ℝ] ℝ)
  (z : GP135.Plane), ∃ p k, f z ≤ f p ∧ ∀ i ∈ s, GP.Wind.cut c (x i) p = k
'GP.Wind.far_abscissa' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.outer_tag : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x) {z : GP135.Plane}, z ∈ GP.StrictOutside s x \ D.K → z ∈ D.carrier (GP.Wind.outer s E)
'GP.Wind.Chart.outer_tag' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Drawing.face_bound : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane} {C : Set GP135.Plane},
  GP.Drawing s E x →
    3 ≤ s.card →
      GP.NoIsolates s E →
        IsConnected C → (∀ z ∈ C, ¬GP.OnDrawing s E x z) → GP.SeesAll s E x C → E.card + 3 ≤ 2 * s.card
'GP.Drawing.face_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Drawing.two_face_bound : ∀ {L : Type} {s w : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  {C K : Set GP135.Plane},
  GP.Drawing s E x →
    3 ≤ s.card →
      GP.NoIsolates s E →
        IsConnected C →
          (∀ z ∈ C, ¬GP.OnDrawing s E x z) →
            GP.SeesAll s E x C →
              C ⊆ K →
                (∀ (z : GP135.Plane), ¬GP.OnDrawing s E x z → ∀ᶠ (z' : GP135.Plane) in nhds z, z' ∈ K ↔ z ∈ K) →
                  w ⊆ s → (∀ i ∈ w, x i ∈ closure (GP.StrictOutside s x \ K)) → E.card + w.card ≤ 2 * s.card
'GP.Drawing.two_face_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Drawing.exterior_bound : ∀ {L : Type} {s w : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  {C K : Set GP135.Plane},
  GP.Drawing s E x →
    3 ≤ s.card →
      GP.NoIsolates s E →
        IsConnected C →
          (∀ z ∈ C, ¬GP.OnDrawing s E x z) →
            GP.SeesAll s E x C →
              C ⊆ K →
                (∀ (z : GP135.Plane), ¬GP.OnDrawing s E x z → ∀ᶠ (z' : GP135.Plane) in nhds z, z' ∈ K ↔ z ∈ K) →
                  w ⊆ s → (∀ i ∈ w, x i ∈ closure (GP.StrictOutside s x \ K)) → 2 * s.card ≤ E.card + 3 → w.card ≤ 3
'GP.Drawing.exterior_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.two_ends : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane},
  GP.Drawing s E x → ∀ {e d : { x // x ∈ E }}, GP.Wind.Touch (↑e).1 d → GP.Wind.Touch (↑e).2 d → d = e
'GP.Wind.two_ends' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.significant_iff : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x) {A : GP.Wind.Tag s E}, A ∈ D.significant ↔ 3 ≤ D.degree A
'GP.Wind.Chart.significant_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.total_degree : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x) (T : Finset (GP.Wind.Tag s E)), ∑ A ∈ T, D.degree A ≤ 2 * E.card
'GP.Wind.Chart.total_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.incidence : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x) (p : { x // x ∈ E } × Bool) (A : GP.Wind.Tag s E),
  (∑ i ∈ s, if D.Hit A i p then 1 else 0) = if D.side p = A then 2 else 0
'GP.Wind.Chart.incidence' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.incidence_count : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x) (A : GP.Wind.Tag s E), ∑ i ∈ s, D.localDegree A i = 2 * D.degree A
'GP.Wind.Chart.incidence_count' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.degree_of_closure : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x),
  GP.NoIsolates s E →
    ∀ {w : Finset L}, w ⊆ s → ∀ {A : GP.Wind.Tag s E}, (∀ i ∈ w, x i ∈ closure (D.carrier A)) → w.card ≤ D.degree A
'GP.Wind.Chart.degree_of_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.other_side : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x) (e : { x // x ∈ E }) (b : Bool),
  D.side (e, true) ≠ D.side (e, false) → ∀ {i : L}, i ∈ s → GP.Wind.Touch i e → ∃ p, p.1 ≠ e ∧ D.Hit (D.side (e, b)) i p
'GP.Wind.Chart.other_side' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.active_significant : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x) (e : { x // x ∈ E }) (b : Bool),
  D.side (e, true) ≠ D.side (e, false) → D.side (e, b) ∈ D.significant
'GP.Wind.Chart.active_significant' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.segment_constant : ∀ {A : Type} (g : GP135.Plane → A) (p q : GP135.Plane),
  (∀ t ∈ Set.Icc 0 1, ∀ᶠ (z : GP135.Plane) in nhds ((AffineMap.lineMap p q) t), g z = g ((AffineMap.lineMap p q) t)) →
    g p = g q
'GP.Wind.segment_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.Wind.near_segment : ∀ (a b z : GP135.Plane),
  ∀ᶠ (w : GP135.Plane) in nhds z, GP.Wind.Joins a b w → GP.Wind.Joins a b z
'GP.Wind.near_segment' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.near_drawing : ∀ {L : Type} (s : Finset L) (E : Finset (L × L)) (x : L → GP135.Plane) (z : GP135.Plane),
  ∀ᶠ (w : GP135.Plane) in nhds z,
    (∀ i ∈ s, x i = w → x i = z) ∧ ∀ e ∈ E, GP.Wind.Joins (x e.1) (x e.2) w → GP.Wind.Joins (x e.1) (x e.2) z
'GP.Wind.near_drawing' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.hgt_zero : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x) (e : { x // x ∈ E }) (t : ℝ), D.hgt e (GP.Wind.Chart.point x e t) = 0
'GP.Wind.Chart.hgt_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.near_interior : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x) (e : { x // x ∈ E }) {t : ℝ},
  t ∈ Set.Ioo 0 1 → ∀ᶠ (w : GP135.Plane) in nhds (GP.Wind.Chart.point x e t), GP.OnDrawing s E x w ↔ D.hgt e w = 0
'GP.Wind.Chart.near_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.adjacent_exists : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x) (e : { x // x ∈ E }) {t : ℝ},
  t ∈ Set.Ioo 0 1 → ∃ A B, D.Adjacent e (GP.Wind.Chart.point x e t) A B
'GP.Wind.Chart.adjacent_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.adjacent_unique : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x) {e : { x // x ∈ E }} {t : ℝ} {A B A' B' : GP.Wind.Tag s E},
  D.Adjacent e (GP.Wind.Chart.point x e t) A B → D.Adjacent e (GP.Wind.Chart.point x e t) A' B' → A = A' ∧ B = B'
'GP.Wind.Chart.adjacent_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.adjacent_all : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x) (e : { x // x ∈ E }), ∃ A B, ∀ t ∈ Set.Ioo 0 1, D.Adjacent e (GP.Wind.Chart.point x e t) A B
'GP.Wind.Chart.adjacent_all' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.adjacent : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x) (e : { x // x ∈ E }) {t : ℝ},
  t ∈ Set.Ioo 0 1 → D.Adjacent e (GP.Wind.Chart.point x e t) (D.upper e) (D.lower e)
'GP.Wind.Chart.adjacent' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.side_true : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x) (e : { x // x ∈ E }), D.side (e, true) = D.upper e
'GP.Wind.Chart.side_true' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.side_false : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x) (e : { x // x ∈ E }), D.side (e, false) = D.lower e
'GP.Wind.Chart.side_false' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.jump_zero : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x) (e : { x // x ∈ E }) (f : GP.Wind.Flow s E),
  (D.side (e, true)).1 f = (D.side (e, false)).1 f → ↑f e = 0
'GP.Wind.Chart.jump_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.near_sides : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x) (e : { x // x ∈ E }) {t : ℝ},
  t ∈ Set.Ioo 0 1 →
    ∀ᶠ (w : GP135.Plane) in nhds (GP.Wind.Chart.point x e t),
      ¬GP.OnDrawing s E x w → D.tag w = D.upper e ∨ D.tag w = D.lower e
'GP.Wind.Chart.near_sides' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.side_of_closure : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x) (e : { x // x ∈ E }) {t : ℝ},
  t ∈ Set.Ioo 0 1 → ∀ {A : GP.Wind.Tag s E}, GP.Wind.Chart.point x e t ∈ closure (D.carrier A) → ∃ b, D.side (e, b) = A
'GP.Wind.Chart.side_of_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.closure_side_open : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x) (e : { x // x ∈ E }) (b : Bool) {t : ℝ},
  t ∈ Set.Ioo 0 1 → GP.Wind.Chart.point x e t ∈ closure (D.carrier (D.side (e, b)))
'GP.Wind.Chart.closure_side_open' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.closure_side : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x) (e : { x // x ∈ E }) (b : Bool) {t : ℝ},
  t ∈ Set.Icc 0 1 → GP.Wind.Chart.point x e t ∈ closure (D.carrier (D.side (e, b)))
'GP.Wind.Chart.closure_side' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.carrier_end : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x) (e : { x // x ∈ E }) (b : Bool) {i : L},
  (↑e).1 = i ∨ (↑e).2 = i → x i ∈ closure (D.carrier (D.side (e, b)))
'GP.Wind.Chart.carrier_end' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.common_face : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x) {C : Set GP135.Plane},
  IsConnected C →
    (∀ z ∈ C, ¬GP.OnDrawing s E x z) → GP.SeesAll s E x C → ∃ A, C ⊆ D.carrier A ∧ ∀ i ∈ s, x i ∈ closure (D.carrier A)
'GP.Wind.Chart.common_face' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.sample_tag : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x) {A : GP.Wind.Tag s E}, A ∈ D.significant → D.tag (D.sample A) = A
'GP.Wind.Chart.sample_tag' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.measurements_injective : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x) {i : L} {A : GP.Wind.Tag s E},
  i ∈ s → A ∈ D.significant → Function.Injective ⇑(D.measurements i A)
'GP.Wind.Chart.measurements_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.euler_lower : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x) {i : L} {A : GP.Wind.Tag s E},
  i ∈ s → A ∈ D.significant → E.card + 2 ≤ s.card + D.significant.card
'GP.Wind.Chart.euler_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.count_except : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x) {A : GP.Wind.Tag s E},
  A ∈ D.significant → 3 * D.significant.card + D.degree A ≤ 2 * E.card + 3
'GP.Wind.Chart.count_except' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.count_except_two : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x) {A B : GP.Wind.Tag s E},
  A ∈ D.significant → B ∈ D.significant → A ≠ B → 3 * D.significant.card + D.degree A + D.degree B ≤ 2 * E.card + 6
'GP.Wind.Chart.count_except_two' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.one_face : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x),
  3 ≤ s.card →
    GP.NoIsolates s E → ∀ {A : GP.Wind.Tag s E}, (∀ i ∈ s, x i ∈ closure (D.carrier A)) → E.card + 3 ≤ 2 * s.card
'GP.Wind.Chart.one_face' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.two_faces : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x),
  3 ≤ s.card →
    GP.NoIsolates s E →
      ∀ {A B : GP.Wind.Tag s E},
        (∀ i ∈ s, x i ∈ closure (D.carrier A)) →
          ∀ {w : Finset L}, w ⊆ s → (∀ i ∈ w, x i ∈ closure (D.carrier B)) → A ≠ B → E.card + w.card ≤ 2 * s.card
'GP.Wind.Chart.two_faces' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.joins_rev : ∀ {a b z : GP135.Plane}, GP.Wind.Joins a b z → GP.Wind.Joins b a z
'GP.Wind.joins_rev' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.ray_near : ∀ {a b : GP135.Plane} {c : ℝ},
  (GP.Wind.X c) a ≠ (GP.Wind.X c) b → ∀ᶠ (w : GP135.Plane) in nhds a, GP.Wind.Ray a b w → GP.Wind.Joins a b w
'GP.Wind.ray_near' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.ray_star : ∀ {a b : GP135.Plane},
  a ≠ b →
    ∀ {u : ℝ},
      u < 0 →
        ∀ {z : GP135.Plane},
          ¬GP.Wind.Ray a b z →
            ∀ {t : ℝ}, t ∈ Set.Icc 0 1 → ¬GP.Wind.Ray a b ((AffineMap.lineMap ((AffineMap.lineMap a b) u) z) t)
'GP.Wind.ray_star' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.slit_constant : ∀ {a b : GP135.Plane} {T : Type} {g : GP135.Plane → T} {r : ℝ},
  a ≠ b →
    0 < r →
      (∀ z ∈ Metric.ball a r, ¬GP.Wind.Ray a b z → ∀ᶠ (w : GP135.Plane) in nhds z, g w = g z) →
        ∀ {p q : GP135.Plane},
          p ∈ Metric.ball a r → q ∈ Metric.ball a r → ¬GP.Wind.Ray a b p → ¬GP.Wind.Ray a b q → g p = g q
'GP.Wind.slit_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.vertex_joins : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane},
  GP.Drawing s E x →
    ∀ {i : L}, i ∈ s → ∀ {e : { x // x ∈ E }}, GP.Wind.Joins (x (↑e).1) (x (↑e).2) (x i) → GP.Wind.Touch i e
'GP.Wind.vertex_joins' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.near_vertex : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane},
  GP.Drawing s E x →
    ∀ {i : L},
      i ∈ s →
        ∀ᶠ (w : GP135.Plane) in nhds (x i),
          w ≠ x i → GP.OnDrawing s E x w → ∃ e, GP.Wind.Touch i e ∧ ∃ t ∈ Set.Ioo 0 1, GP.Wind.Chart.point x e t = w
'GP.Wind.near_vertex' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.near_outside : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane},
  GP.Drawing s E x → ∀ {z : GP135.Plane}, ¬GP.OnDrawing s E x z → ∀ᶠ (w : GP135.Plane) in nhds z, ¬GP.OnDrawing s E x w
'GP.Wind.near_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.near_not_face : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x) {A : GP.Wind.Tag s E} {e : { x // x ∈ E }},
  (∀ (b : Bool), D.side (e, b) ≠ A) →
    ∀ {t : ℝ}, t ∈ Set.Ioo 0 1 → ∀ᶠ (w : GP135.Plane) in nhds (GP.Wind.Chart.point x e t), w ∉ D.carrier A
'GP.Wind.Chart.near_not_face' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.face_locally_constant : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x) {z : GP135.Plane},
  ¬GP.OnDrawing s E x z → ∀ (A : GP.Wind.Tag s E), ∀ᶠ (w : GP135.Plane) in nhds z, (w ∈ D.carrier A) = (z ∈ D.carrier A)
'GP.Wind.Chart.face_locally_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.both_sides : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x) {i : L} {A : GP.Wind.Tag s E},
  i ∈ s →
    x i ∈ closure (D.carrier A) →
      ∀ (e : { x // x ∈ E }),
        GP.Wind.Touch i e →
          (∀ (d : { x // x ∈ E }), GP.Wind.Touch i d → d ≠ e → ∀ (b : Bool), D.side (d, b) ≠ A) →
            ∀ (b : Bool), D.side (e, b) = A
'GP.Wind.Chart.both_sides' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.two_at : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane} (D : GP.Wind.Chart s E x)
  {i : L} {A : GP.Wind.Tag s E},
  i ∈ s → (∃ e, GP.Wind.Touch i e) → x i ∈ closure (D.carrier A) → ∃ p q, p ≠ q ∧ D.Hit A i p ∧ D.Hit A i q
'GP.Wind.Chart.two_at' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.fee.of_disjoint : ∀ {L : Type} [inst : DecidableEq L] {C B : Finset L}, Disjoint C B → GP.fee C B = 0
'GP.fee.of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.fee.of_subset : ∀ {L : Type} [inst : DecidableEq L] {C B : Finset L}, C.Nonempty → C ⊆ B → GP.fee C B = 1
'GP.fee.of_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.fee.nonneg : ∀ {L : Type} [inst : DecidableEq L] (C B : Finset L), 0 ≤ GP.fee C B
'GP.fee.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.fee.le_one : ∀ {L : Type} [inst : DecidableEq L] (C B : Finset L), GP.fee C B ≤ 1
'GP.fee.le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.fee.half_le : ∀ {L : Type} [inst : DecidableEq L] {C B : Finset L}, ¬Disjoint C B → 1 / 2 ≤ GP.fee C B
'GP.fee.half_le' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.fee.union_of_disjoint : ∀ {L : Type} [inst : DecidableEq L] {C B : Finset L} (A : Finset L),
  Disjoint C B → GP.fee C (A ∪ B) = GP.fee C A
'GP.fee.union_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.fee.subadd : ∀ {L : Type} [inst : DecidableEq L] (C A B : Finset L), GP.fee C (A ∪ B) ≤ GP.fee C A + GP.fee C B
'GP.fee.subadd' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.fee.compl : ∀ {L : Type} [inst : DecidableEq L] {C : Finset L} [inst_1 : Fintype L],
  C.Nonempty → ∀ (B : Finset L), GP.fee C B + GP.fee C (Finset.univ \ B) = 1
'GP.fee.compl' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.charge_on_interval : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : Fintype L] (u : GP.Ultra L) {h t : ℝ},
  t ∈ Set.Ico h (u.nextLevel h) → ∀ (i : L) (B : Finset L), u.charge i B t = u.charge i B h
'GP.Ultra.charge_on_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.charge_of_topLevel_le : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : Fintype L] (u : GP.Ultra L) {h : ℝ},
  u.topLevel ≤ h → ∀ (i : L) (B : Finset L), u.charge i B h = 0
'GP.Ultra.charge_of_topLevel_le' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.charge_add_fee : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : Fintype L] (u : GP.Ultra L) (i : L)
  (B : Finset L) (h : ℝ), u.charge i B h + GP.fee (u.cls h i) B = ∑ C ∈ u.classes h, GP.fee C B
'GP.Ultra.charge_add_fee' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.charge_nonneg : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : Fintype L] (u : GP.Ultra L) (i : L)
  (B : Finset L) (h : ℝ), 0 ≤ u.charge i B h
'GP.Ultra.charge_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.charge_empty : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : Fintype L] (u : GP.Ultra L) (i : L) (h : ℝ),
  u.charge i ∅ h = 0
'GP.Ultra.charge_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.charge_singleton : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : Fintype L] (u : GP.Ultra L) (i : L) (h : ℝ),
  u.charge i {i} h = 0
'GP.Ultra.charge_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.sum_ones : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : Fintype L] (u : GP.Ultra L) (i : L) (h : ℝ),
  ∑ _C ∈ (u.classes h).erase (u.cls h i), 1 = u.layer h
'GP.Ultra.sum_ones' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.charge_full : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : Fintype L] (u : GP.Ultra L) (i : L) {h : ℝ},
  0 ≤ h → u.charge i Finset.univ h = u.layer h
'GP.Ultra.charge_full' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.charge_compl : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : Fintype L] (u : GP.Ultra L) (i : L)
  (B : Finset L) {h : ℝ}, 0 ≤ h → u.charge i B h + u.charge i (Finset.univ \ B) h = u.layer h
'GP.Ultra.charge_compl' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.charge_union : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : Fintype L] (u : GP.Ultra L) (i : L)
  (A B : Finset L) (h : ℝ), u.charge i (A ∪ B) h ≤ u.charge i A h + u.charge i B h
'GP.Ultra.charge_union' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.p_singleton : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : Fintype L] (u : GP.Ultra L) (i : L), u.p i {i} = 0
'GP.Ultra.p_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.p_rules : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : Fintype L] (u : GP.Ultra L) (i : L),
  GP135.Rules u.H (u.p i)
'GP.Ultra.p_rules' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.p_sub : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : Fintype L] (u : GP.Ultra L) (i j : L) (B : Finset L),
  u.p i B - u.p j B = u.int fun h => GP.fee (u.cls h i) B - GP.fee (u.cls h j) B
'GP.Ultra.p_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.fee_diff_le : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : Fintype L] (u : GP.Ultra L) (i j : L)
  (B : Finset L) (h : ℝ), |GP.fee (u.cls h i) B - GP.fee (u.cls h j) B| ≤ if h < u.d i j then 1 else 0
'GP.Ultra.fee_diff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.p_diff : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : Fintype L] (u : GP.Ultra L) (i j : L) (B : Finset L),
  |u.p i B - u.p j B| ≤ u.d i j
'GP.Ultra.p_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.exists_fee_ne : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : Fintype L] (u : GP.Ultra L) {i j : L}
  {B : Finset L}, u.p i B ≠ u.p j B → ∃ h, 0 ≤ h ∧ h < u.d i j ∧ GP.fee (u.cls h i) B ≠ GP.fee (u.cls h j) B
'GP.Ultra.exists_fee_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.merged_half : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : Fintype L] (u : GP.Ultra L) {i j : L}
  {B : Finset L}, u.p i B ≠ u.p j B → ∀ {h : ℝ}, u.d i j ≤ h → GP.fee (u.cls h i) B = 1 / 2
'GP.Ultra.merged_half' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.p_sharp : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : Fintype L] (u : GP.Ultra L) (i j k : L)
  (B : Finset L), u.d i j < u.d j k → u.p i B ≠ u.p j B → |u.p i B - u.p k B| ≤ u.d i j + (u.d j k - u.d i j) / 2
'GP.Ultra.p_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Pin.cost_rules : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : Fintype L] {u : GP.Ultra L} (P : GP.Pin L)
  (f : GP.Fees u), P.t ∈ Set.Icc 0 1 → GP135.Rules f.H (P.cost f)
'GP.Pin.cost_rules' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Fork.kept : ∀ {E : Finset (ℕ × ℕ)} {i a b : ℕ}, GP.Fork.keep E i a b ⊆ E
'GP.Fork.kept' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Fork.ends : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i a b : ℕ},
  GP.Ends V E → i ∈ V → a ∈ V → b ∈ V → ∀ (g : ℕ), GP.Ends (insert g V) (GP.Fork.rods E i a b g)
'GP.Fork.ends' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Fork.link : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i : ℕ},
  GP.Linked V E → i ∈ V → ∀ (a b g : ℕ), GP.Linked (insert g V) (GP.Fork.rods E i a b g)
'GP.Fork.link' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Fork.original : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i a b : ℕ},
  GP.GTree V E →
    a ∈ GP.neighbors E i →
      b ∈ GP.neighbors E i →
        a ≠ b →
          ∀ (z : ℕ → GP135.Plane),
            GP.total E z = dist (z i) (z a) + dist (z i) (z b) + GP.total (GP.Fork.keep E i a b) z
'GP.Fork.original' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Fork.new_length : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i a b g : ℕ},
  GP.Ends V E →
    i ∈ V →
      a ∈ V →
        b ∈ V →
          a ≠ b →
            g ∉ V →
              ∀ (z : ℕ → GP135.Plane) (y : GP135.Plane),
                GP.total (GP.Fork.rods E i a b g) (Function.update z g y) =
                  dist (z i) y + dist y (z a) + dist y (z b) + GP.total (GP.Fork.keep E i a b) z
'GP.Fork.new_length' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.add_node : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L},
  r.Valid u →
    ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)},
      r.K ⊆ V →
        GP.Ends V E →
          GP.Linked V E →
            ∀ {g : ℕ},
              g ∉ r.V →
                ∀ (y : GP135.Plane),
                  { V := V, E := E, K := r.K, B := r.B, P := r.P, s := r.s, x := r.x,
                        z := Function.update r.z g y }.Valid
                    u
'GP.Trial.Valid.add_node' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Best.pair_min : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L}
  {f : GP.Fees u},
  r.Best f →
    GP.GTree r.V r.E →
      ∀ i ∈ r.V,
        ∀ a ∈ GP.neighbors r.E i,
          ∀ b ∈ GP.neighbors r.E i,
            a ≠ b →
              ∀ (y : GP135.Plane),
                dist (r.z i) (r.z a) + dist (r.z i) (r.z b) ≤ dist (r.z i) y + dist y (r.z a) + dist y (r.z b)
'GP.Trial.Best.pair_min' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.mem_rodUnion : ∀ {ι : Type} {F : Finset ι} {a b : ι → GP135.Plane} {p : GP135.Plane},
  p ∈ GP.rodUnion F a b ↔ ∃ i ∈ F, p ∈ segment ℝ (a i) (b i)
'GP.mem_rodUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.closed_rodUnion : ∀ {ι : Type} (F : Finset ι) (a b : ι → GP135.Plane), IsClosed (GP.rodUnion F a b)
'GP.closed_rodUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Geometric.along : ∀ {a b p q : GP135.Plane},
  p ∈ segment ℝ a b → q ∈ segment ℝ a b → dist p q = |dist p a - dist q a|
'GP.Geometric.along' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Geometric.chain : ∀ {a b : GP135.Plane} {V : Finset GP135.Plane},
  a ∈ V → (∀ p ∈ V, p ∈ segment ℝ a b) → ∀ {R : ℝ}, (∀ p ∈ V, dist p a ≤ R) → ∃ E, GP.GTree V E ∧ GP.total E id ≤ R
'GP.Geometric.chain' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Geometric.segment_tree : ∀ {a b : GP135.Plane} {V : Finset GP135.Plane},
  a ∈ V → (∀ p ∈ V, p ∈ segment ℝ a b) → ∃ E, GP.GTree V E ∧ GP.total E id ≤ dist a b
'GP.Geometric.segment_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Geometric.constant_color : ∀ {ι : Type} {F : Finset ι} {A B : ι → GP135.Plane},
  IsConnected (GP.rodUnion F A B) →
    ∀ (c : ι → Prop),
      (∀ i ∈ F, ∀ j ∈ F, (segment ℝ (A i) (B i) ∩ segment ℝ (A j) (B j)).Nonempty → (c i ↔ c j)) →
        ∀ i ∈ F, ∀ j ∈ F, c i ↔ c j
'GP.Geometric.constant_color' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Geometric.union_total : ∀ {ι : Type} (F : Finset ι) (E : ι → Finset (GP135.Plane × GP135.Plane)),
  GP.total (F.biUnion E) id ≤ ∑ j ∈ F, GP.total (E j) id
'GP.Geometric.union_total' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Geometric.samples : ∀ {ι : Type} (F : Finset ι) (A B : ι → GP135.Plane) (K : Finset GP135.Plane),
  (∀ p ∈ K, p ∈ GP.rodUnion F A B) →
    ∃ V,
      (∀ i ∈ F, A i ∈ V i ∧ B i ∈ V i ∧ ∀ p ∈ V i, p ∈ segment ℝ (A i) (B i)) ∧
        K ⊆ F.biUnion V ∧
          ∀ i ∈ F, ∀ j ∈ F, (segment ℝ (A i) (B i) ∩ segment ℝ (A j) (B j)).Nonempty → ∃ p ∈ V i, p ∈ V j
'GP.Geometric.samples' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Geometric.merge : ∀ {ι : Type} {F : Finset ι} {A B : ι → GP135.Plane},
  IsConnected (GP.rodUnion F A B) →
    ∀ {V : ι → Finset GP135.Plane} {E : ι → Finset (GP135.Plane × GP135.Plane)},
      (∀ i ∈ F, A i ∈ V i) →
        (∀ i ∈ F, ∀ j ∈ F, (segment ℝ (A i) (B i) ∩ segment ℝ (A j) (B j)).Nonempty → ∃ p ∈ V i, p ∈ V j) →
          (∀ i ∈ F, GP.GTree (V i) (E i)) → GP.Linked (F.biUnion V) (F.biUnion E)
'GP.Geometric.merge' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.geometric_tree : ∀ {ι : Type} (F : Finset ι) (a b : ι → GP135.Plane),
  IsConnected (GP.rodUnion F a b) →
    ∀ (K : Finset GP135.Plane),
      (∀ p ∈ K, p ∈ GP.rodUnion F a b) → ∃ V E, K ⊆ V ∧ GP.GTree V E ∧ GP.total E id ≤ ∑ j ∈ F, dist (a j) (b j)
'GP.geometric_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.S_le_geometric : ∀ {ι : Type} {F : Finset ι} {a b : ι → GP135.Plane} {X : Finset GP135.Plane},
  IsConnected (GP.rodUnion F a b) → (∀ p ∈ X, p ∈ GP.rodUnion F a b) → GP.S X ≤ ∑ i ∈ F, dist (a i) (b i)
'GP.S_le_geometric' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.rodUnion_insert : ∀ {ι : Type} [inst : DecidableEq ι] {F : Finset ι} {a b : ι → GP135.Plane} {i : ι},
  GP.rodUnion (insert i F) a b = segment ℝ (a i) (b i) ∪ GP.rodUnion F a b
'GP.rodUnion_insert' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.GTree.realize : ∀ {V : Finset GP135.Plane} {E : Finset (GP135.Plane × GP135.Plane)},
  GP.GTree V E →
    ∃ F,
      GP.Ends V F ∧
        IsConnected (GP.rodUnion F Prod.fst Prod.snd) ∧
          (∀ p ∈ V, p ∈ GP.rodUnion F Prod.fst Prod.snd) ∧ GP.total F id = GP.total E id
'GP.GTree.realize' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.geometric_of_superset : ∀ {X Y : Finset GP135.Plane}, Y.Nonempty → X ⊆ Y → GP.M Y ∈ GP.geometricCandidates X
'GP.geometric_of_superset' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.geometricCandidates_nonempty : ∀ {X : Finset GP135.Plane}, X.Nonempty → (GP.geometricCandidates X).Nonempty
'GP.geometricCandidates_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.geometricCandidates_bddBelow : ∀ (X : Finset GP135.Plane), BddBelow (GP.geometricCandidates X)
'GP.geometricCandidates_bddBelow' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.S_eq_geometric_inf : ∀ {X : Finset GP135.Plane}, X.Nonempty → GP.S X = sInf (GP.geometricCandidates X)
'GP.S_eq_geometric_inf' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Drawing.tight_triangle : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {E : Finset (L × L)}
  {C : Set GP135.Plane} {u : GP.Ultra L},
  GP.Drawing s E x →
    3 ≤ s.card →
      GP.NoIsolates s E →
        IsConnected C →
          (∀ z ∈ C, ¬GP.OnDrawing s E x z) →
            GP.SeesAll s E x C →
              (∀ z ∈ C, ∀ (l : GP135.Plane →ₗ[ℝ] ℝ), l ≠ 0 → ∃ i ∈ s, l z < l (x i)) →
                2 * s.card ≤ E.card + 3 →
                  GP.TightSet u s x E →
                    GP.Spaced u s x →
                      s.card = 3 ∧
                        ∃ b a,
                          (∀ (i : Fin 3), a i ∈ s) ∧
                            (∀ i ∈ s, ∃ j, a j = i) ∧
                              (∀ (i : Fin 3), b i = x (a i)) ∧ ∀ (i j : Fin 3), dist (b i) (b j) = u.d (a i) (a j)
'GP.Drawing.tight_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.convex_region : ∀ {L : Type} (s : Finset L) (x : L → GP135.Plane), Convex ℝ (GP.Hull.region s x)
'GP.Hull.convex_region' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.closed_region : ∀ {L : Type} (s : Finset L) (x : L → GP135.Plane), IsClosed (GP.Hull.region s x)
'GP.Hull.closed_region' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.mem_region : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {i : L}, i ∈ s → x i ∈ GP.Hull.region s x
'GP.Hull.mem_region' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.InsideAll.interior_nonempty : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {z : GP135.Plane},
  GP.Hull.InsideAll s x z → (interior (GP.Hull.region s x)).Nonempty
'GP.Hull.InsideAll.interior_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.support_of_not_interior : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {z : GP135.Plane},
  (interior (GP.Hull.region s x)).Nonempty → z ∉ interior (GP.Hull.region s x) → ∃ f, f ≠ 0 ∧ ∀ i ∈ s, f (x i) ≤ f z
'GP.Hull.support_of_not_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.InsideAll.mem_interior : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {z : GP135.Plane},
  GP.Hull.InsideAll s x z → z ∈ interior (GP.Hull.region s x)
'GP.Hull.InsideAll.mem_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.wall_visible : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {i : L},
  i ∈ GP.Hull.wall s x → x i ∈ closure (GP.StrictOutside s x \ GP.Hull.region s x)
'GP.Hull.wall_visible' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.Hull.lex_convex : ∀ (f g : GP.Hull.Form) (z : GP135.Plane), Convex ℝ {v | f v ≤ f z ∧ (f v = f z → g v < g z)}
'GP.Hull.lex_convex' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.exists_face_le : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {z : GP135.Plane} {f : GP.Hull.Form},
  z ∈ GP.Hull.region s x → (∀ k ∈ s, f (x k) ≤ f z) → ∀ (g : GP.Hull.Form), ∃ j ∈ s, f (x j) = f z ∧ g z ≤ g (x j)
'GP.Hull.exists_face_le' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.boundary_on_drawing : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {E : Finset (L × L)} {z : GP135.Plane},
  GP.Hull.Saturated s E x →
    (interior (GP.Hull.region s x)).Nonempty →
      z ∈ GP.Hull.region s x → z ∉ interior (GP.Hull.region s x) → GP.OnDrawing s E x z
'GP.Hull.boundary_on_drawing' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.region_locally_constant : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {E : Finset (L × L)},
  GP.Hull.Saturated s E x →
    (interior (GP.Hull.region s x)).Nonempty →
      ∀ (z : GP135.Plane),
        ¬GP.OnDrawing s E x z → ∀ᶠ (z' : GP135.Plane) in nhds z, z' ∈ GP.Hull.region s x ↔ z ∈ GP.Hull.region s x
'GP.Hull.region_locally_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.inside_triangle : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {b : GP135.Tri} {v : Fin 3 → L},
  (∀ (i : Fin 3), v i ∈ s) →
    (∀ i ∈ s, ∃ j, v j = i) →
      (∀ (i : Fin 3), b i = x (v i)) →
        ∀ {z : GP135.Plane}, (∀ (l : GP135.Plane →ₗ[ℝ] ℝ), l ≠ 0 → ∃ i ∈ s, l z < l (x i)) → GP135.Inside b z
'GP.Hull.inside_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.onSide_of_valid : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {b : GP135.Tri} {v : Fin 3 → L},
  (∀ i ∈ s, ∃ j, v j = i) →
    (∀ (i : Fin 3), b i = x (v i)) → ∀ {P : GP.Pin L} {u : GP.Ultra L}, P.Valid u s x → GP135.OnSide b (P.pt x)
'GP.Hull.onSide_of_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.transverse : ∀ {f : GP.Hull.Form}, f ≠ 0 → ∃ g, ∀ (y z : GP135.Plane), f y = f z → g y = g z → y = z
'GP.Hull.transverse' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.mem_wall : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {i : L},
  i ∈ GP.Hull.wall s x ↔ i ∈ s ∧ ∃ l, l ≠ 0 ∧ ∀ j ∈ s, l (x j) ≤ l (x i)
'GP.Hull.mem_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.wall_subset : ∀ {L : Type} (s : Finset L) (x : L → GP135.Plane), GP.Hull.wall s x ⊆ s
'GP.Hull.wall_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.exists_wall_max : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane},
  s.Nonempty → ∀ {f : GP.Hull.Form}, f ≠ 0 → ∃ i ∈ GP.Hull.wall s x, ∀ j ∈ s, f (x j) ≤ f (x i)
'GP.Hull.exists_wall_max' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.InsideAll.wall : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {z : GP135.Plane},
  GP.Hull.InsideAll s x z → GP.Hull.InsideAll (GP.Hull.wall s x) x z
'GP.Hull.InsideAll.wall' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.InsideAll.span : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {z : GP135.Plane},
  GP.Hull.InsideAll s x z → vectorSpan ℝ (x '' ↑s) = ⊤
'GP.Hull.InsideAll.span' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.InsideAll.affine : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {z : GP135.Plane},
  GP.Hull.InsideAll s x z → affineSpan ℝ (x '' ↑s) = ⊤
'GP.Hull.InsideAll.affine' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.InsideAll.card : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {z : GP135.Plane},
  GP.Hull.InsideAll s x z → 3 ≤ s.card
'GP.Hull.InsideAll.card' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.InsideAll.triangle : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {z : GP135.Plane},
  GP.Hull.InsideAll s x z →
    s.card = 3 → ∃ b a, (∀ (i : Fin 3), a i ∈ s) ∧ (∀ i ∈ s, ∃ j, a j = i) ∧ ∀ (i : Fin 3), b i = x (a i)
'GP.Hull.InsideAll.triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.Saturated.no_missing : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {E : Finset (L × L)},
  GP.Hull.Saturated s E x → (GP.Hull.missing s E x).card = 0
'GP.Hull.Saturated.no_missing' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Drawing.hull_count : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {E : Finset (L × L)} {C : Set GP135.Plane},
  GP.Drawing s E x →
    3 ≤ s.card →
      GP.NoIsolates s E →
        IsConnected C →
          (∀ z ∈ C, ¬GP.OnDrawing s E x z) →
            GP.SeesAll s E x C →
              (∀ z ∈ C, GP.Hull.InsideAll s x z) →
                2 * s.card ≤ E.card + 3 →
                  (GP.Hull.wall s x).card = 3 ∧ (GP.Hull.missing s E x).card = 0 ∧ GP.Hull.Saturated s E x
'GP.Drawing.hull_count' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.Hull.form_line : ∀ (f : GP.Hull.Form) (a b : GP135.Plane) (t : ℝ),
  f ((AffineMap.lineMap a b) t) = (1 - t) * f a + t * f b
'GP.Hull.form_line' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.on_line : ∀ {f g : GP.Hull.Form} {a b z : GP135.Plane},
  (∀ (y z : GP135.Plane), f y = f z → g y = g z → y = z) →
    f b = f a → f z = f a → g a < g z → g z < g b → ∃ t ∈ Set.Ioo 0 1, (AffineMap.lineMap a b) t = z
'GP.Hull.on_line' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.both_eq_max : ∀ {a b m t : ℝ}, a ≤ m → b ≤ m → t ∈ Set.Ioo 0 1 → (1 - t) * a + t * b = m → a = m ∧ b = m
'GP.Hull.both_eq_max' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.Side.ne : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {f g : GP.Hull.Form} {i j : L},
  GP.Hull.Side s x f g i j → i ≠ j
'GP.Hull.Side.ne' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.Side.height : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {f g : GP.Hull.Form} {i j : L},
  GP.Hull.Side s x f g i j → ∀ (t : ℝ), f ((AffineMap.lineMap (x i) (x j)) t) = f (x i)
'GP.Hull.Side.height' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.Side.between : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {f g : GP.Hull.Form} {i j : L},
  GP.Hull.Side s x f g i j →
    ∀ {t : ℝ}, t ∈ Set.Ioo 0 1 → g ((AffineMap.lineMap (x i) (x j)) t) ∈ Set.Ioo (g (x i)) (g (x j))
'GP.Hull.Side.between' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.Side.clear : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {f g : GP.Hull.Form} {i j : L},
  GP.Hull.Side s x f g i j → ∀ k ∈ s, ∀ t ∈ Set.Ioo 0 1, (AffineMap.lineMap (x i) (x j)) t ≠ x k
'GP.Hull.Side.clear' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.Side.unique_segment : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {E : Finset (L × L)}
  {f g : GP.Hull.Form} {i j : L},
  GP.Hull.Side s x f g i j →
    GP.Drawing s E x →
      ∀ {p q : L},
        p ∈ s →
          q ∈ s →
            (∀ k ∈ s, ∀ t ∈ Set.Ioo 0 1, (AffineMap.lineMap (x p) (x q)) t ≠ x k) →
              f (x p) = f (x i) → f (x q) = f (x i) → g (x p) ≤ g (x i) → g (x j) ≤ g (x q) → p = i ∧ q = j
'GP.Hull.Side.unique_segment' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.Side.crossing : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {E : Finset (L × L)} {f g : GP.Hull.Form}
  {i j : L},
  GP.Hull.Side s x f g i j →
    GP.Drawing s E x →
      ∀ {e : L × L},
        e ∈ E →
          ∀ {t u : ℝ},
            t ∈ Set.Ioo 0 1 →
              u ∈ Set.Ioo 0 1 →
                (AffineMap.lineMap (x i) (x j)) t = (AffineMap.lineMap (x e.1) (x e.2)) u → (i, j) ∈ E ∨ (j, i) ∈ E
'GP.Hull.Side.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.Side.insert_drawing : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {E : Finset (L × L)}
  {f g : GP.Hull.Form} {i j : L},
  GP.Hull.Side s x f g i j →
    ∀ [inst : DecidableEq L], GP.Drawing s E x → ¬((i, j) ∈ E ∨ (j, i) ∈ E) → GP.Drawing s (insert (i, j) E) x
'GP.Hull.Side.insert_drawing' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.Side.off_insert : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {E : Finset (L × L)} {C : Set GP135.Plane}
  {f g : GP.Hull.Form} {i j : L},
  GP.Hull.Side s x f g i j →
    ∀ [inst : DecidableEq L],
      (∀ z ∈ C, ¬GP.OnDrawing s E x z) →
        (∀ z ∈ C, GP.Hull.InsideAll s x z) → ∀ z ∈ C, ¬GP.OnDrawing s (insert (i, j) E) x z
'GP.Hull.Side.off_insert' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.saturated_of_count : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {E : Finset (L × L)}
  {C : Set GP135.Plane},
  GP.Drawing s E x →
    GP.NoIsolates s E →
      (∀ z ∈ C, ¬GP.OnDrawing s E x z) →
        GP.SeesAll s E x C →
          (∀ z ∈ C, GP.Hull.InsideAll s x z) →
            2 * s.card ≤ E.card + 3 →
              (∀ (E' : Finset (L × L)),
                  GP.Drawing s E' x →
                    GP.NoIsolates s E' →
                      (∀ z ∈ C, ¬GP.OnDrawing s E' x z) → GP.SeesAll s E' x C → E'.card + 3 ≤ 2 * s.card) →
                GP.Hull.Saturated s E x
'GP.Hull.saturated_of_count' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.Saturated.two : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {E : Finset (L × L)} {f : GP.Hull.Form}
  {i j : L},
  GP.Hull.Saturated s E x →
    i ∈ s →
      j ∈ s →
        x i ≠ x j →
          f ≠ 0 →
            (∀ k ∈ s, f (x k) ≤ f (x i)) →
              f (x j) = f (x i) → (∀ k ∈ s, f (x k) = f (x i) → k = i ∨ k = j) → (i, j) ∈ E ∨ (j, i) ∈ E
'GP.Hull.Saturated.two' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.Hull.pair_functional : ∀ (b : GP135.Tri) {i j : Fin 3},
  i ≠ j →
    ∃ f,
      f ≠ 0 ∧ f (b j) = f (b i) ∧ (∀ (v : Fin 3), f (b v) ≤ f (b i)) ∧ ∀ (v : Fin 3), f (b v) = f (b i) → v = i ∨ v = j
'GP.Hull.pair_functional' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.Saturated.wall_complete : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {E : Finset (L × L)},
  GP.Hull.Saturated s E x →
    ∀ {b : GP135.Tri} {a : Fin 3 → L},
      (∀ (i : Fin 3), a i ∈ GP.Hull.wall s x) →
        (∀ i ∈ GP.Hull.wall s x, ∃ j, a j = i) →
          (∀ (i : Fin 3), b i = x (a i)) →
            ∀ i ∈ GP.Hull.wall s x, ∀ j ∈ GP.Hull.wall s x, i ≠ j → (i, j) ∈ E ∨ (j, i) ∈ E
'GP.Hull.Saturated.wall_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.farthest_wall : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {i : L} {y : GP135.Plane},
  i ∈ s → 0 < dist (x i) y → (∀ k ∈ s, dist (x k) y ≤ dist (x i) y) → i ∈ GP.Hull.wall s x
'GP.Hull.farthest_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.eq_wall_of_complete : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {E : Finset (L × L)} {u : GP.Ultra L},
  3 ≤ s.card →
    GP.TightSet u s x E →
      GP.Spaced u s x →
        (∀ i ∈ GP.Hull.wall s x, ∀ j ∈ GP.Hull.wall s x, i ≠ j → (i, j) ∈ E ∨ (j, i) ∈ E) → s = GP.Hull.wall s x
'GP.Hull.eq_wall_of_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Hull.triangle_of_wall : ∀ {L : Type} {s : Finset L} {x : L → GP135.Plane} {E : Finset (L × L)} {u : GP.Ultra L}
  {z : GP135.Plane},
  GP.Hull.InsideAll s x z →
    GP.Hull.Saturated s E x →
      (GP.Hull.wall s x).card ≤ 3 →
        GP.TightSet u s x E →
          GP.Spaced u s x →
            s.card = 3 ∧
              ∃ b a,
                (∀ (i : Fin 3), a i ∈ s) ∧
                  (∀ i ∈ s, ∃ j, a j = i) ∧
                    (∀ (i : Fin 3), b i = x (a i)) ∧ ∀ (i j : Fin 3), dist (b i) (b j) = u.d (a i) (a j)
'GP.Hull.triangle_of_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.body_inside : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L},
  r.Valid u →
    r.Full →
      GP.GTree r.V r.E →
        (∀ i ∈ r.I, ∀ (l : GP.Hull.Form), l ≠ 0 → ∃ j ∈ GP.neighbors r.E i, l (r.z i) < l (r.z j)) →
          ∀ z ∈ r.body, GP.Hull.InsideAll r.s r.x z
'GP.Trial.body_inside' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.support_three : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L},
  r.Valid u →
    r.Full →
      GP.GTree r.V r.E →
        (∀ i ∈ r.I, ∀ (l : GP135.Plane →ₗ[ℝ] ℝ), l ≠ 0 → ∃ j ∈ GP.neighbors r.E i, l (r.z i) < l (r.z j)) → 3 ≤ r.s.card
'GP.Trial.support_three' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.interior : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L}
  {E : Finset (L × L)},
  r.Valid u →
    r.Full →
      r.Trim →
        GP.GTree r.V r.E →
          (∀ i ∈ r.I, ∀ (l : GP135.Plane →ₗ[ℝ] ℝ), l ≠ 0 → ∃ j ∈ GP.neighbors r.E i, l (r.z i) < l (r.z j)) →
            (∀ i ∈ r.I, ¬GP.OnGraph u r.s r.x (r.z i)) →
              (∀ e ∈ r.E, ∀ t ∈ Set.Ioo 0 1, ¬GP.OnGraph u r.s r.x ((AffineMap.lineMap (r.z e.1) (r.z e.2)) t)) →
                GP.TightSet u r.s r.x E →
                  ∃ C,
                    IsConnected C ∧
                      (∀ z ∈ C, ¬GP.OnDrawing r.s E r.x z) ∧
                        GP.SeesAll r.s E r.x C ∧ (∀ z ∈ C, GP.Hull.InsideAll r.s r.x z) ∧ ∀ i ∈ r.I, r.z i ∈ C
'GP.Trial.interior' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Full.inner_exists : ∀ {L : Type} {r : GP.Trial L}, r.Full → r.I.Nonempty
'GP.Trial.Full.inner_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.inner_in_body : ∀ {L : Type} (r : GP.Trial L), ∀ i ∈ r.I, r.z i ∈ r.body
'GP.Trial.inner_in_body' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.open_in_body : ∀ {L : Type} {r : GP.Trial L} {i j : ℕ} {t : ℝ},
  GP.MST.Adj r.E i j → t ∈ Set.Ioo 0 1 → (AffineMap.lineMap (r.z i) (r.z j)) t ∈ r.body
'GP.Trial.open_in_body' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Full.leaf_closure : ∀ {L : Type} {r : GP.Trial L}, r.Full → ∀ i ∈ r.K, r.z i ∈ closure r.body
'GP.Trial.Full.leaf_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Full.inner_end : ∀ {L : Type} {r : GP.Trial L} {i j : ℕ} [inst : Fintype L] [inst_1 : DecidableEq L]
  {u : GP.Ultra L}, r.Full → r.Valid u → GP.MST.Adj r.E i j → i ∈ r.I ∨ j ∈ r.I
'GP.Trial.Full.inner_end' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.body_avoid : ∀ {L : Type} {r : GP.Trial L} {u : GP.Ultra L},
  (∀ i ∈ r.I, ¬GP.OnGraph u r.s r.x (r.z i)) →
    (∀ e ∈ r.E, ∀ t ∈ Set.Ioo 0 1, ¬GP.OnGraph u r.s r.x ((AffineMap.lineMap (r.z e.1) (r.z e.2)) t)) →
      ∀ z ∈ r.body, ¬GP.OnGraph u r.s r.x z
'GP.Trial.body_avoid' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.body_connected : ∀ {L : Type} {r : GP.Trial L} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L},
  r.Valid u → r.Full → IsConnected r.body
'GP.Trial.body_connected' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Linked.noIsolates : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)}, GP.Linked s E → 2 ≤ s.card → GP.NoIsolates s E
'GP.Linked.noIsolates' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.TightSet.pin : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {u : GP.Ultra L} {x : L → GP135.Plane},
  GP.TightSet u s x E →
    ∀ {e : L × L},
      e ∈ E →
        ∀ {t : ℝ}, t ∈ Set.Ioo 0 1 → { a := e.1, b := e.2, t := t }.Valid u s x ∧ { a := e.1, b := e.2, t := t }.Open
'GP.TightSet.pin' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.TightSet.drawing : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {u : GP.Ultra L} {x : L → GP135.Plane},
  GP.TightSet u s x E → GP.Spaced u s x → GP.Drawing s E x
'GP.TightSet.drawing' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.TightSet.onGraph : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {u : GP.Ultra L} {x : L → GP135.Plane},
  GP.TightSet u s x E → ∀ {w : GP135.Plane}, GP.OnDrawing s E x w → GP.OnGraph u s x w
'GP.TightSet.onGraph' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.seesAll : ∀ {L : Type} {E : Finset (L × L)} {u : GP.Ultra L} [inst : Fintype L] [inst_1 : DecidableEq L]
  {r : GP.Trial L},
  r.Valid u →
    r.Trim → GP.TightSet u r.s r.x E → ∀ {C : Set GP135.Plane}, (∀ i ∈ r.K, r.z i ∈ closure C) → GP.SeesAll r.s E r.x C
'GP.Trial.seesAll' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.mem_cls : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) {i j : L} {h : ℝ}, j ∈ u.cls h i ↔ u.d i j ≤ h
'GP.Ultra.mem_cls' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.self_mem_cls : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) {h : ℝ}, 0 ≤ h → ∀ (i : L), i ∈ u.cls h i
'GP.Ultra.self_mem_cls' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.cls_subset : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) {h t : ℝ},
  h ≤ t → ∀ (i : L), u.cls h i ⊆ u.cls t i
'GP.Ultra.cls_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.cls_eq_of_le : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) {h : ℝ} {i j : L},
  u.d i j ≤ h → u.cls h i = u.cls h j
'GP.Ultra.cls_eq_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.cls_eq_iff : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) {h : ℝ},
  0 ≤ h → ∀ (i j : L), u.cls h i = u.cls h j ↔ u.d i j ≤ h
'GP.Ultra.cls_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.cls_mem_classes : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) [inst_1 : DecidableEq L] (h : ℝ) (i : L),
  u.cls h i ∈ u.classes h
'GP.Ultra.cls_mem_classes' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.classes_nonempty : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) [inst_1 : DecidableEq L] {h : ℝ},
  0 ≤ h → ∀ {C : Finset L}, C ∈ u.classes h → C.Nonempty
'GP.Ultra.classes_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.cls_eq_of_mem : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) [inst_1 : DecidableEq L] {h : ℝ}
  {C : Finset L} {i : L}, C ∈ u.classes h → i ∈ C → u.cls h i = C
'GP.Ultra.cls_eq_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.zero_mem_levels : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L), 0 ∈ u.levels
'GP.Ultra.zero_mem_levels' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.d_mem_levels : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) (i j : L), u.d i j ∈ u.levels
'GP.Ultra.d_mem_levels' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.level_nonneg : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) {h : ℝ}, h ∈ u.levels → 0 ≤ h
'GP.Ultra.level_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.le_nextLevel : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) (h : ℝ), h ≤ u.nextLevel h
'GP.Ultra.le_nextLevel' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.gap_nonneg : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) (h : ℝ), 0 ≤ u.gap h
'GP.Ultra.gap_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.nextLevel_mem : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) {h : ℝ},
  h ∈ u.levels → u.nextLevel h ∈ u.levels
'GP.Ultra.nextLevel_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.nextLevel_le : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) {h a : ℝ},
  a ∈ u.levels → h < a → u.nextLevel h ≤ a
'GP.Ultra.nextLevel_le' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.lt_nextLevel : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) {h a : ℝ},
  a ∈ u.levels → h < a → h < u.nextLevel h
'GP.Ultra.lt_nextLevel' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.le_iff_left : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) {h t r : ℝ},
  t ∈ Set.Ico h (u.nextLevel h) → r ∈ u.levels → (r ≤ t ↔ r ≤ h)
'GP.Ultra.le_iff_left' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.cls_on_interval : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) {h t : ℝ},
  t ∈ Set.Ico h (u.nextLevel h) → u.cls t = u.cls h
'GP.Ultra.cls_on_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.classes_on_interval : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) [inst_1 : DecidableEq L] {h t : ℝ},
  t ∈ Set.Ico h (u.nextLevel h) → u.classes t = u.classes h
'GP.Ultra.classes_on_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.layer_on_interval : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) [inst_1 : DecidableEq L] {h t : ℝ},
  t ∈ Set.Ico h (u.nextLevel h) → u.layer t = u.layer h
'GP.Ultra.layer_on_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.topLevel_mem : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L), u.topLevel ∈ u.levels
'GP.Ultra.topLevel_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.le_topLevel : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) {h : ℝ}, h ∈ u.levels → h ≤ u.topLevel
'GP.Ultra.le_topLevel' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.cls_of_topLevel_le : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) {h : ℝ},
  u.topLevel ≤ h → ∀ (i : L), u.cls h i = Finset.univ
'GP.Ultra.cls_of_topLevel_le' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.classes_of_topLevel_le : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) [inst_1 : DecidableEq L]
  [inst_2 : Nonempty L] {h : ℝ}, u.topLevel ≤ h → u.classes h = {Finset.univ}
'GP.Ultra.classes_of_topLevel_le' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.layer_of_topLevel_le : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) [inst_1 : DecidableEq L]
  [inst_2 : Nonempty L] {h : ℝ}, u.topLevel ≤ h → u.layer h = 0
'GP.Ultra.layer_of_topLevel_le' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.existsUnique_interval : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) {t : ℝ},
  0 ≤ t → t < u.topLevel → ∃! h, h ∈ u.levels ∧ t ∈ Set.Ico h (u.nextLevel h)
'GP.Ultra.existsUnique_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.int_congr : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) {f g : ℝ → ℝ},
  (∀ (x : ℝ), 0 ≤ x → f x = g x) → u.int f = u.int g
'GP.Ultra.int_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.int_mono : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) {f g : ℝ → ℝ},
  (∀ (x : ℝ), 0 ≤ x → f x ≤ g x) → u.int f ≤ u.int g
'GP.Ultra.int_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.int_nonneg : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) {f : ℝ → ℝ},
  (∀ (x : ℝ), 0 ≤ x → 0 ≤ f x) → 0 ≤ u.int f
'GP.Ultra.int_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.int_zero : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L), (u.int fun x => 0) = 0
'GP.Ultra.int_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.int_add : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) (f g : ℝ → ℝ),
  (u.int fun h => f h + g h) = u.int f + u.int g
'GP.Ultra.int_add' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.int_sub : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) (f g : ℝ → ℝ),
  (u.int fun h => f h - g h) = u.int f - u.int g
'GP.Ultra.int_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.int_neg : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) (f : ℝ → ℝ), (u.int fun h => -f h) = -u.int f
'GP.Ultra.int_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.int_div : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) (f : ℝ → ℝ) (r : ℝ),
  (u.int fun h => f h / r) = u.int f / r
'GP.Ultra.int_div' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.int_sum : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) {ι : Type u_1} (s : Finset ι) (f : ι → ℝ → ℝ),
  (u.int fun h => ∑ i ∈ s, f i h) = ∑ i ∈ s, u.int (f i)
'GP.Ultra.int_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.abs_int_le : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) {f g : ℝ → ℝ},
  (∀ (x : ℝ), 0 ≤ x → |f x| ≤ g x) → |u.int f| ≤ u.int g
'GP.Ultra.abs_int_le' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.sum_gap_lt : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) {a : ℝ},
  a ∈ u.levels → ∑ h ∈ {h ∈ u.levels | h < a}, u.gap h = a
'GP.Ultra.sum_gap_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.int_lt_level : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) {a : ℝ},
  a ∈ u.levels → (u.int fun h => if h < a then 1 else 0) = a
'GP.Ultra.int_lt_level' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.int_lt : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) (i j : L),
  (u.int fun h => if h < u.d i j then 1 else 0) = u.d i j
'GP.Ultra.int_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.H_eq_sum_of_layer : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) [inst_1 : DecidableEq L] {ι : Type u_1}
  (s : Finset ι) (w : ι → ℝ),
  (∀ i ∈ s, w i ∈ u.levels) → (∀ (h : ℝ), 0 ≤ h → u.layer h = ∑ i ∈ s, if h < w i then 1 else 0) → u.H = ∑ i ∈ s, w i
'GP.Ultra.H_eq_sum_of_layer' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.staircase_indicator : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) (f : ℝ → ℝ),
  (∀ ⦃h t : ℝ⦄, t ∈ Set.Ico h (u.nextLevel h) → f t = f h) →
    (∀ ⦃t : ℝ⦄, u.topLevel ≤ t → f t = 0) →
      (Set.Ici 0).indicator f = fun t => ∑ h ∈ u.levels, (Set.Ico h (u.nextLevel h)).indicator (fun x => f h) t
'GP.Ultra.staircase_indicator' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.int_eq_integral : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) (f : ℝ → ℝ),
  (∀ ⦃h t : ℝ⦄, t ∈ Set.Ico h (u.nextLevel h) → f t = f h) →
    (∀ ⦃t : ℝ⦄, u.topLevel ≤ t → f t = 0) →
      MeasureTheory.IntegrableOn f (Set.Ici 0) MeasureTheory.volume ∧ u.int f = ∫ (t : ℝ) in Set.Ici 0, f t
'GP.Ultra.int_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.layer_integrable : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) [inst_1 : DecidableEq L]
  [inst_2 : Nonempty L], MeasureTheory.IntegrableOn u.layer (Set.Ici 0) MeasureTheory.volume
'GP.Ultra.layer_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.H_eq_integral : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) [inst_1 : DecidableEq L]
  [inst_2 : Nonempty L], u.H = ∫ (t : ℝ) in Set.Ici 0, ↑(u.classes t).card - 1
'GP.Ultra.H_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.charge_integrable : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) [inst_1 : DecidableEq L] (i : L)
  (B : Finset L), MeasureTheory.IntegrableOn (u.charge i B) (Set.Ici 0) MeasureTheory.volume
'GP.Ultra.charge_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ultra.p_eq_integral : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) [inst_1 : DecidableEq L] (i : L)
  (B : Finset L), u.p i B = -∫ (t : ℝ) in Set.Ici 0, ∑ C ∈ (u.classes t).erase (u.cls t i), GP.fee C B
'GP.Ultra.p_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.geoUltra_isLeast : ∀ {X : Finset GP135.Plane} (i j : { x // x ∈ X }),
  IsLeast {w | ∃ V ⊆ X, GP.MST.Route (X ×ˢ X) (↑i) (↑j) V w} ((GP.geoUltra X).d i j)
'GP.geoUltra_isLeast' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.geoUltra_le : ∀ {X : Finset GP135.Plane} (i j : { x // x ∈ X }), (GP.geoUltra X).d i j ≤ dist ↑i ↑j
'GP.geoUltra_le' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.geoSpaced : ∀ (X : Finset GP135.Plane), GP.Spaced (GP.geoUltra X) Finset.univ fun i => ↑i
'GP.geoSpaced' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.geoUltra_tree_path : ∀ {X : Finset GP135.Plane} {E : Finset (GP135.Plane × GP135.Plane)},
  GP.MST.Spanning X E →
    GP.MST.length E = GP.M X →
      ∀ (i j : { x // x ∈ X }) {V : Finset GP135.Plane} {w : ℝ},
        GP.MST.Route E (↑i) (↑j) V w → w = (GP.geoUltra X).d i j
'GP.geoUltra_tree_path' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.geoUltra_threshold : ∀ {X : Finset GP135.Plane} {E : Finset (GP135.Plane × GP135.Plane)},
  GP.MST.Spanning X E →
    GP.MST.length E = GP.M X →
      ∀ (i j : { x // x ∈ X }) {h : ℝ}, 0 ≤ h → ((GP.geoUltra X).d i j ≤ h ↔ GP.MST.Reach (GP.MST.thin E h) ↑i ↑j)
'GP.geoUltra_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.geoUltra_edge : ∀ {X : Finset GP135.Plane} {E : Finset (GP135.Plane × GP135.Plane)} (t : GP.MST.Spanning X E),
  GP.MST.length E = GP.M X →
    ∀ (e : GP135.Plane × GP135.Plane) (he : e ∈ E), GP.MST.weight e = (GP.geoUltra X).d ⟨e.1, ⋯⟩ ⟨e.2, ⋯⟩
'GP.geoUltra_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.geoUltra_count : ∀ {X : Finset GP135.Plane} {E : Finset (GP135.Plane × GP135.Plane)},
  X.Nonempty →
    GP.MST.Spanning X E →
      GP.MST.length E = GP.M X →
        ∀ {h : ℝ}, 0 ≤ h → ((GP.geoUltra X).classes h).card = {e ∈ E | h < GP.MST.weight e}.card + 1
'GP.geoUltra_count' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.geoUltra_layer : ∀ {X : Finset GP135.Plane} {E : Finset (GP135.Plane × GP135.Plane)},
  X.Nonempty →
    GP.MST.Spanning X E →
      GP.MST.length E = GP.M X →
        ∀ (h : ℝ), 0 ≤ h → (GP.geoUltra X).layer h = ∑ e ∈ E, if h < GP.MST.weight e then 1 else 0
'GP.geoUltra_layer' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.geoUltra_H_eq_M : ∀ {X : Finset GP135.Plane}, X.Nonempty → (GP.geoUltra X).H = GP.M X
'GP.geoUltra_H_eq_M' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Reach.mem : ∀ {L : Type} {v : Finset L} {E : Finset (L × L)} {x y : L},
  GP.MST.Reach E x y → E ⊆ v ×ˢ v → x ∈ v → y ∈ v
'GP.MST.Reach.mem' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Reach.without_leaf : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L} {E : Finset (L × L)} {x y a b : L}
  [inst_1 : MetricSpace L] {h : ℝ},
  GP.MST.Reach (GP.MST.thin (insert (a, b) E) h) x y →
    E ⊆ v ×ˢ v → b ∉ v → x ∈ v → y ∈ v → GP.MST.Reach (GP.MST.thin E h) x y
'GP.MST.Reach.without_leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.GTree.count_components : ∀ {L A : Type} [inst : DecidableEq L] [inst_1 : DecidableEq A] {v : Finset L}
  {E : Finset (L × L)} [inst_2 : MetricSpace L] {h : ℝ},
  GP.GTree v E →
    ∀ (c : L → A),
      (∀ i ∈ v, ∀ j ∈ v, c i = c j ↔ GP.MST.Reach (GP.MST.thin E h) i j) →
        (Finset.image c v).card = {e ∈ E | h < GP.MST.weight e}.card + 1
'GP.GTree.count_components' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Spanning.count_components : ∀ {L A : Type} [inst : DecidableEq L] [inst_1 : DecidableEq A] {v : Finset L}
  {E : Finset (L × L)} [inst_2 : MetricSpace L] {h : ℝ},
  GP.MST.Spanning v E →
    GP.MST.length E = GP.MST.minimum v →
      v.Nonempty →
        0 ≤ h →
          ∀ (c : L → A),
            (∀ i ∈ v, ∀ j ∈ v, c i = c j ↔ GP.MST.bottleneck (v ×ˢ v) i j ≤ h) →
              (Finset.image c v).card = {e ∈ E | h < GP.MST.weight e}.card + 1
'GP.MST.Spanning.count_components' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Reach.insert_cases : ∀ {L : Type} [inst : DecidableEq L] {F : Finset (L × L)} {e : L × L} {x y : L},
  GP.MST.Reach (insert e F) x y →
    GP.MST.Reach F x y ∨ GP.MST.Reach F x e.1 ∧ GP.MST.Reach F e.2 y ∨ GP.MST.Reach F x e.2 ∧ GP.MST.Reach F e.1 y
'GP.MST.Reach.insert_cases' depends on axioms: [propext, Quot.sound]
@GP.MST.exchange_connected : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L} {E : Finset (L × L)} {e : L × L}
  {x y : L},
  GP.MST.Connected v E →
    e ∈ E → x ∈ v → y ∈ v → ¬GP.MST.Reach (E.erase e) x y → GP.MST.Connected v (insert (x, y) (E.erase e))
'GP.MST.exchange_connected' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Spanning.cut : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L} {E : Finset (L × L)} {e : L × L} {x y : L}
  [inst_1 : MetricSpace L],
  GP.MST.Spanning v E →
    GP.MST.length E = GP.MST.minimum v →
      e ∈ E → x ∈ v → y ∈ v → ¬GP.MST.Reach (E.erase e) x y → GP.MST.weight e ≤ dist x y
'GP.MST.Spanning.cut' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Spanning.erased : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L} {E : Finset (L × L)} {e : L × L} {x y : L}
  [inst_1 : MetricSpace L] {h : ℝ},
  GP.MST.Spanning v E →
    GP.MST.length E = GP.MST.minimum v →
      e ∈ E → h < GP.MST.weight e → GP.MST.Reach (GP.MST.thin (v ×ˢ v) h) x y → GP.MST.Reach (E.erase e) x y
'GP.MST.Spanning.erased' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Route.reach_erase : ∀ {L : Type} [inst : DecidableEq L] {E : Finset (L × L)} {e : L × L} {x y : L}
  [inst_1 : MetricSpace L] {V : Finset L} {w : ℝ},
  GP.MST.Route E x y V w → e.1 ∉ V ∨ e.2 ∉ V → GP.MST.Reach (E.erase e) x y
'GP.MST.Route.reach_erase' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Route.bounded_of_erasures : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L} {E : Finset (L × L)} {x y : L}
  [inst_1 : MetricSpace L] {V : Finset L} {w h : ℝ},
  GP.MST.Route E x y V w →
    GP.MST.Spanning v E → 0 ≤ h → (∀ f ∈ E, h < GP.MST.weight f → GP.MST.Reach (E.erase f) x y) → w ≤ h
'GP.MST.Route.bounded_of_erasures' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Route.tree_max : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L} {E : Finset (L × L)} {x y : L}
  [inst_1 : MetricSpace L] {V : Finset L} {w : ℝ},
  GP.MST.Route E x y V w → GP.MST.Spanning v E → w = GP.MST.bottleneck E x y
'GP.MST.Route.tree_max' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Spanning.threshold : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L} {E : Finset (L × L)} {x y : L}
  [inst_1 : MetricSpace L] {h : ℝ},
  GP.MST.Spanning v E →
    GP.MST.length E = GP.MST.minimum v →
      x ∈ v → y ∈ v → 0 ≤ h → (GP.MST.bottleneck (v ×ˢ v) x y ≤ h ↔ GP.MST.Reach (GP.MST.thin E h) x y)
'GP.MST.Spanning.threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Spanning.bottleneck_eq : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L} {E : Finset (L × L)} {x y : L}
  [inst_1 : MetricSpace L],
  GP.MST.Spanning v E →
    GP.MST.length E = GP.MST.minimum v → x ∈ v → y ∈ v → GP.MST.bottleneck E x y = GP.MST.bottleneck (v ×ˢ v) x y
'GP.MST.Spanning.bottleneck_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Route.mst_max : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L} {E : Finset (L × L)} {x y : L}
  [inst_1 : MetricSpace L] {V : Finset L} {w : ℝ},
  GP.MST.Route E x y V w →
    GP.MST.Spanning v E → GP.MST.length E = GP.MST.minimum v → x ∈ v → y ∈ v → w = GP.MST.bottleneck (v ×ˢ v) x y
'GP.MST.Route.mst_max' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Spanning.edge_eq : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L} {E : Finset (L × L)} {e : L × L}
  [inst_1 : MetricSpace L],
  GP.MST.Spanning v E →
    GP.MST.length E = GP.MST.minimum v → e ∈ E → GP.MST.weight e = GP.MST.bottleneck (v ×ˢ v) e.1 e.2
'GP.MST.Spanning.edge_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Adj.ends : ∀ {L : Type} {v : Finset L} {E : Finset (L × L)} {a b : L},
  GP.MST.Adj E a b → E ⊆ v ×ˢ v → a ∈ v ∧ b ∈ v
'GP.MST.Adj.ends' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.extract : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L} {E : Finset (L × L)},
  v.Nonempty → E ⊆ v ×ˢ v → GP.MST.Connected v E → ∃ F, GP.GTree v F ∧ GP.MST.Subedges F E
'GP.MST.extract' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.orient : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L} {E F : Finset (L × L)},
  GP.GTree v F →
    GP.MST.Subedges F E → ∃ j, Set.InjOn j ↑F ∧ Finset.image j F ⊆ E ∧ ∀ (f : L × L), j f = f ∨ j f = f.swap
'GP.MST.orient' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.connected_size : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L} {E : Finset (L × L)},
  v.Nonempty → E ⊆ v ×ˢ v → GP.MST.Connected v E → v.card ≤ E.card + 1
'GP.MST.connected_size' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.spanning_of_card : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L} {E : Finset (L × L)},
  E ⊆ v ×ˢ v → GP.MST.Connected v E → E.card + 1 = v.card → GP.MST.Spanning v E
'GP.MST.spanning_of_card' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Spanning.rooted : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L} {E : Finset (L × L)},
  GP.MST.Spanning v E →
    v.Nonempty → ∃ F, GP.GTree v F ∧ ∃ j, Set.InjOn j ↑F ∧ Finset.image j F = E ∧ ∀ (f : L × L), j f = f ∨ j f = f.swap
'GP.MST.Spanning.rooted' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Spanning.card : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L} {E : Finset (L × L)},
  GP.MST.Spanning v E → v.Nonempty → E.card + 1 = v.card
'GP.MST.Spanning.card' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Spanning.simple : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L} {E : Finset (L × L)} {e : L × L},
  GP.MST.Spanning v E → e ∈ E → e.swap ∉ E
'GP.MST.Spanning.simple' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.GTree.spanning : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L} {E : Finset (L × L)},
  GP.GTree v E → GP.MST.Spanning v E
'GP.GTree.spanning' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.mem_trees : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L} {E : Finset (L × L)},
  E ∈ GP.MST.trees v ↔ GP.MST.Spanning v E
'GP.MST.mem_trees' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.trees_nonempty : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L}, v.Nonempty → (GP.MST.trees v).Nonempty
'GP.MST.trees_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.length_nonneg : ∀ {L : Type} [inst : MetricSpace L] (E : Finset (L × L)), 0 ≤ GP.MST.length E
'GP.MST.length_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.minimum_nonneg : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : MetricSpace L] (v : Finset L),
  0 ≤ GP.MST.minimum v
'GP.MST.minimum_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.minimum_le : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L} {E : Finset (L × L)} [inst_1 : MetricSpace L],
  GP.MST.Spanning v E → GP.MST.minimum v ≤ GP.MST.length E
'GP.MST.minimum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.exists_minimum : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L} [inst_1 : MetricSpace L],
  v.Nonempty → ∃ E, GP.MST.Spanning v E ∧ GP.MST.length E = GP.MST.minimum v
'GP.MST.exists_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.reorient_length : ∀ {L : Type} [inst : DecidableEq L] {F : Finset (L × L)} [inst_1 : MetricSpace L]
  (j : L × L → L × L),
  Set.InjOn j ↑F → (∀ (f : L × L), j f = f ∨ j f = f.swap) → GP.MST.length (Finset.image j F) = GP.MST.length F
'GP.MST.reorient_length' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.exists_rooted_minimum : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L} [inst_1 : MetricSpace L],
  v.Nonempty → ∃ E, GP.GTree v E ∧ GP.MST.length E = GP.MST.minimum v
'GP.MST.exists_rooted_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.minimum_le_connected : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L} {E : Finset (L × L)}
  [inst_1 : MetricSpace L], v.Nonempty → E ⊆ v ×ˢ v → GP.MST.Connected v E → GP.MST.minimum v ≤ GP.MST.length E
'GP.MST.minimum_le_connected' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.M_nonneg : ∀ (X : Finset GP135.Plane), 0 ≤ GP.M X
'GP.M_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.M_attained : ∀ {X : Finset GP135.Plane}, X.Nonempty → ∃ E, GP.GTree X E ∧ ∑ e ∈ E, dist e.1 e.2 = GP.M X
'GP.M_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.M_le : ∀ {X : Finset GP135.Plane} {E : Finset (GP135.Plane × GP135.Plane)},
  GP.MST.Spanning X E → GP.M X ≤ ∑ e ∈ E, dist e.1 e.2
'GP.M_le' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.M_isLeast : ∀ {X : Finset GP135.Plane},
  X.Nonempty → IsLeast {r | ∃ E, GP.MST.Spanning X E ∧ ∑ e ∈ E, dist e.1 e.2 = r} (GP.M X)
'GP.M_isLeast' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.candidates_nonempty : ∀ (X : Finset GP135.Plane), (GP.candidates X).Nonempty
'GP.candidates_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.candidates_bddBelow : ∀ (X : Finset GP135.Plane), BddBelow (GP.candidates X)
'GP.candidates_bddBelow' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.S_le : ∀ {X Y : Finset GP135.Plane}, X ⊆ Y → GP.S X ≤ GP.M Y
'GP.S_le' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.le_S : ∀ {X : Finset GP135.Plane} {a : ℝ}, (∀ (Y : Finset GP135.Plane), X ⊆ Y → a ≤ GP.M Y) → a ≤ GP.S X
'GP.le_S' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.adj_thin : ∀ {L : Type} [inst : MetricSpace L] {E : Finset (L × L)} {x y : L} {h : ℝ},
  GP.MST.Adj (GP.MST.thin E h) x y ↔ GP.MST.Adj E x y ∧ dist x y ≤ h
'GP.MST.adj_thin' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.thin_mono : ∀ {L : Type} [inst : MetricSpace L] (E : Finset (L × L)) {h k : ℝ},
  h ≤ k → GP.MST.thin E h ⊆ GP.MST.thin E k
'GP.MST.thin_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Route.start : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : MetricSpace L] {E : Finset (L × L)} {x y : L}
  {V : Finset L} {w : ℝ}, GP.MST.Route E x y V w → x ∈ V
'GP.MST.Route.start' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Route.last : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : MetricSpace L] {E : Finset (L × L)} {x y : L}
  {V : Finset L} {w : ℝ}, GP.MST.Route E x y V w → y ∈ V
'GP.MST.Route.last' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Route.vertices : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : MetricSpace L] {E : Finset (L × L)} {x y : L}
  {V : Finset L} {w : ℝ} {v : Finset L}, GP.MST.Route E x y V w → x ∈ v → E ⊆ v ×ˢ v → V ⊆ v
'GP.MST.Route.vertices' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Route.nonneg : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : MetricSpace L] {E : Finset (L × L)} {x y : L}
  {V : Finset L} {w : ℝ}, GP.MST.Route E x y V w → 0 ≤ w
'GP.MST.Route.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Route.pos : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : MetricSpace L] {E : Finset (L × L)} {x y : L}
  {V : Finset L} {w : ℝ}, GP.MST.Route E x y V w → x ≠ y → 0 < w
'GP.MST.Route.pos' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Route.weight_mem : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : MetricSpace L] {E : Finset (L × L)} {x y : L}
  {V : Finset L} {w : ℝ}, GP.MST.Route E x y V w → w ∈ GP.MST.weights E
'GP.MST.Route.weight_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Route.suffix : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : MetricSpace L] {E : Finset (L × L)} {x y z : L}
  {V : Finset L} {w : ℝ}, GP.MST.Route E x y V w → z ∈ V → ∃ U t, GP.MST.Route E z y U t ∧ t ≤ w
'GP.MST.Route.suffix' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Route.bounded : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : MetricSpace L] {E : Finset (L × L)} {x y : L}
  {V : Finset L} {h w : ℝ}, GP.MST.Route E x y V w → w ≤ h → GP.MST.Reach (GP.MST.thin E h) x y
'GP.MST.Route.bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.simple_of_reach : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : MetricSpace L] {E : Finset (L × L)} {x y : L}
  {h : ℝ}, 0 ≤ h → GP.MST.Reach (GP.MST.thin E h) x y → ∃ V w, GP.MST.Route E x y V w ∧ w ≤ h
'GP.MST.simple_of_reach' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Reach.simple : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : MetricSpace L] {E : Finset (L × L)} {x y : L},
  GP.MST.Reach E x y → ∃ V w, GP.MST.Route E x y V w
'GP.MST.Reach.simple' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.mem_maxima : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : MetricSpace L] {E : Finset (L × L)} {x y : L}
  {w : ℝ}, w ∈ GP.MST.maxima E x y ↔ ∃ V, GP.MST.Route E x y V w
'GP.MST.mem_maxima' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Reach.optimal : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : MetricSpace L] {E : Finset (L × L)} {x y : L},
  GP.MST.Reach E x y → ∃ V, GP.MST.Route E x y V (GP.MST.bottleneck E x y)
'GP.MST.Reach.optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Route.minimal : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : MetricSpace L] {E : Finset (L × L)} {x y : L}
  {V : Finset L} {w : ℝ}, GP.MST.Route E x y V w → GP.MST.bottleneck E x y ≤ w
'GP.MST.Route.minimal' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Reach.bottleneck_nonneg : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : MetricSpace L] {E : Finset (L × L)}
  {x y : L}, GP.MST.Reach E x y → 0 ≤ GP.MST.bottleneck E x y
'GP.MST.Reach.bottleneck_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Reach.bottleneck_pos : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : MetricSpace L] {E : Finset (L × L)}
  {x y : L}, GP.MST.Reach E x y → x ≠ y → 0 < GP.MST.bottleneck E x y
'GP.MST.Reach.bottleneck_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Reach.threshold : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : MetricSpace L] {E : Finset (L × L)} {x y : L}
  {h : ℝ}, GP.MST.Reach E x y → 0 ≤ h → (GP.MST.bottleneck E x y ≤ h ↔ GP.MST.Reach (GP.MST.thin E h) x y)
'GP.MST.Reach.threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.bottleneck_self : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : MetricSpace L] (E : Finset (L × L)) (x : L),
  GP.MST.bottleneck E x x = 0
'GP.MST.bottleneck_self' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Reach.bottleneck_symm : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : MetricSpace L] {E : Finset (L × L)}
  {x y : L}, GP.MST.Reach E x y → GP.MST.bottleneck E x y = GP.MST.bottleneck E y x
'GP.MST.Reach.bottleneck_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Reach.bottleneck_triangle : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : MetricSpace L] {E : Finset (L × L)}
  {x y z : L},
  GP.MST.Reach E x z →
    GP.MST.Reach E z y → GP.MST.bottleneck E x y ≤ max (GP.MST.bottleneck E x z) (GP.MST.bottleneck E z y)
'GP.MST.Reach.bottleneck_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Adj.bottleneck_le : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : MetricSpace L] {E : Finset (L × L)} {x y : L},
  GP.MST.Adj E x y → GP.MST.bottleneck E x y ≤ dist x y
'GP.MST.Adj.bottleneck_le' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.MST.Adj.symm : ∀ {L : Type} {E : Finset (L × L)} {a b : L}, GP.MST.Adj E a b → GP.MST.Adj E b a
'GP.MST.Adj.symm' depends on axioms: [propext, Quot.sound]
@GP.MST.Reach.step : ∀ {L : Type} {E : Finset (L × L)} {a b : L}, GP.MST.Adj E a b → GP.MST.Reach E a b
'GP.MST.Reach.step' depends on axioms: [propext, Quot.sound]
@GP.MST.Reach.trans : ∀ {L : Type} {E : Finset (L × L)} {a b c : L},
  GP.MST.Reach E a b → GP.MST.Reach E b c → GP.MST.Reach E a c
'GP.MST.Reach.trans' depends on axioms: [propext, Quot.sound]
@GP.MST.Reach.symm : ∀ {L : Type} {E : Finset (L × L)} {a b : L}, GP.MST.Reach E a b → GP.MST.Reach E b a
'GP.MST.Reach.symm' depends on axioms: [propext, Quot.sound]
@GP.MST.Reach.map : ∀ {L : Type} {E F : Finset (L × L)} {a b : L},
  GP.MST.Reach E a b → (∀ e ∈ E, GP.MST.Reach F e.1 e.2) → GP.MST.Reach F a b
'GP.MST.Reach.map' depends on axioms: [propext, Quot.sound]
@GP.MST.Reach.mono : ∀ {L : Type} {E F : Finset (L × L)} {a b : L}, GP.MST.Reach E a b → E ⊆ F → GP.MST.Reach F a b
'GP.MST.Reach.mono' depends on axioms: [propext, Quot.sound]
@GP.MST.Reach.closed : ∀ {L : Type} {E : Finset (L × L)} {a b : L} {P : L → Prop},
  GP.MST.Reach E a b → P a → (∀ (i j : L), GP.MST.Adj E i j → P i → P j) → P b
'GP.MST.Reach.closed' depends on axioms: [propext, Quot.sound]
@GP.MST.connected_complete : ∀ {L : Type} (v : Finset L), GP.MST.Connected v (v ×ˢ v)
'GP.MST.connected_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.GTree.nonempty : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L} {E : Finset (L × L)}, GP.GTree v E → v.Nonempty
'GP.GTree.nonempty' depends on axioms: [propext, Quot.sound]
@GP.GTree.ends : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L} {E : Finset (L × L)}, GP.GTree v E → E ⊆ v ×ˢ v
'GP.GTree.ends' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.GTree.fresh : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L} {E : Finset (L × L)} {a b : L},
  GP.GTree v E → b ∉ v → (a, b) ∉ E
'GP.GTree.fresh' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.GTree.simple : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L} {E : Finset (L × L)},
  GP.GTree v E → ∀ {e : L × L}, e ∈ E → e.swap ∉ E
'GP.GTree.simple' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.GTree.no_loops : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L} {E : Finset (L × L)} {a : L},
  GP.GTree v E → (a, a) ∉ E
'GP.GTree.no_loops' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.GTree.card : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L} {E : Finset (L × L)},
  GP.GTree v E → E.card + 1 = v.card
'GP.GTree.card' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.GTree.connected : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L} {E : Finset (L × L)},
  GP.GTree v E → GP.MST.Connected v E
'GP.GTree.connected' depends on axioms: [propext, Quot.sound]
@GP.Motion.twist_apply : ∀ {L : Type} (c : L → Prop) (x : L → GP135.Plane) (a : ℝ × ℝ) (i : L),
  (GP.Motion.twist c x) a i = GP.Motion.coeff c a i • GP.Motion.spin (x i)
'GP.Motion.twist_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.TightSet.tangent : ∀ {L : Type} {u : GP.Ultra L} {s : Finset L} {x : L → GP135.Plane} {e : Finset (L × L)},
  GP.TightSet u s x e → ∀ {W : L → GP135.Plane}, (GP.Motion.edgeRows x e) W = 0 → GP.Motion.Tangent u s x W
'GP.TightSet.tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Ready.connected : ∀ {L : Type} {u : GP.Ultra L} [inst : Fintype L] [inst_1 : DecidableEq L] {f : GP.Fees u}
  {r : GP.Trial L},
  r.Ready f →
    ∀ (c : L → Prop),
      (∀ i ∈ r.s, ∀ j ∈ r.s, dist (r.x i) (r.x j) = u.d i j → (c i ↔ c j)) → ∀ i ∈ r.s, ∀ j ∈ r.s, c i ↔ c j
'GP.Trial.Ready.connected' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Ready.linked : ∀ {L : Type} {u : GP.Ultra L} {e : Finset (L × L)} [inst : Fintype L] [inst_1 : DecidableEq L]
  {f : GP.Fees u} {r : GP.Trial L}, r.Ready f → GP.TightSet u r.s r.x e → GP.Linked r.s e
'GP.Trial.Ready.linked' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Ready.constant : ∀ {L : Type} {u : GP.Ultra L} [inst : Fintype L] [inst_1 : DecidableEq L] {f : GP.Fees u}
  {r : GP.Trial L},
  r.Ready f →
    ∀ {W : L → GP135.Plane} {σ : ℕ → ℝ} {v : ℕ → GP135.Plane},
      GP.Motion.Tangent u r.s r.x W →
        r.FixedBases W → r.SlideRate σ → r.Fit W σ v → GP.Motion.Parallel r.z v r.E → ∀ i ∈ r.s, ∀ j ∈ r.s, W i = W j
'GP.Trial.Ready.constant' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Ready.edge_lower : ∀ {L : Type} {u : GP.Ultra L} {e : Finset (L × L)} [inst : Fintype L]
  [inst_1 : DecidableEq L] {f : GP.Fees u} {r : GP.Trial L},
  r.Ready f → GP.TightSet u r.s r.x e → 2 * r.s.card ≤ e.card + 3
'GP.Trial.Ready.edge_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.Motion.cross_inner : ∀ (a b : GP135.Plane), GP.Motion.cross a b = inner (GP.Motion.spin a) b
'GP.Motion.cross_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.Motion.pythagoras : ∀ (a b : GP135.Plane), GP.Motion.cross a b ^ 2 + inner a b ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2
'GP.Motion.pythagoras' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Motion.two_fixed : ∀ {a b c v : GP135.Plane},
  ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 → a + b + c = 0 → GP.Motion.cross a v = 0 → GP.Motion.cross b v = 0 → v = 0
'GP.Motion.two_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Motion.Parallel.fixed : ∀ {E : Finset (ℕ × ℕ)} {z v : ℕ → GP135.Plane},
  GP.Motion.Parallel z v E →
    ∀ {i j : ℕ}, j ∈ GP.neighbors E i → v j = 0 → GP.Motion.cross (GP.arm (z i) (z j)) (v i) = 0
'GP.Motion.Parallel.fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Motion.peel : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)},
  GP.GTree V E →
    ∀ (bad : ℕ → Prop),
      (∀ i ∈ V, bad i → ∃ j k, j ≠ k ∧ GP.MST.Adj E i j ∧ GP.MST.Adj E i k ∧ bad j ∧ bad k) → ∀ i ∈ V, ¬bad i
'GP.Motion.peel' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Full.pos_adj : ∀ {L : Type} {r : GP.Trial L}, r.Full → ∀ {i j : ℕ}, j ∈ GP.neighbors r.E i → r.z i ≠ r.z j
'GP.Trial.Full.pos_adj' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Balanced.fixed : ∀ {L : Type} {r : GP.Trial L},
  r.Balanced →
    r.Full →
      GP.GTree r.V r.E →
        ∀ {v : ℕ → GP135.Plane}, GP.Motion.Parallel r.z v r.E → (∀ i ∈ r.K, v i = 0) → ∀ i ∈ r.V, v i = 0
'GP.Trial.Balanced.fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.GTree.incident_sum : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)},
  GP.GTree V E → ∀ (F : ℕ → ℕ → ℝ), ∑ i ∈ V, ∑ j ∈ GP.neighbors E i, F i j = ∑ e ∈ E, (F e.1 e.2 + F e.2 e.1)
'GP.GTree.incident_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.tip_eq : ∀ {L : Type} {r : GP.Trial L} {i j : ℕ}, GP.neighbors r.E i = {j} → r.tip i = GP.arm (r.z j) (r.z i)
'GP.Trial.tip_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Balanced.tip : ∀ {L : Type} {r : GP.Trial L}, r.Balanced → ∀ {i : ℕ}, i ∈ r.I → r.tip i = 0
'GP.Trial.Balanced.tip' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.weighted_rows : ∀ {L : Type} (r : GP.Trial L),
  GP.GTree r.V r.E →
    ∀ (v : ℕ → GP135.Plane), r.weighted ((GP.Motion.rows r.z r.E) v) = ∑ i ∈ r.V, GP.Motion.cross (r.tip i) (v i)
'GP.Trial.weighted_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Balanced.flux : ∀ {L : Type} {r : GP.Trial L},
  r.Balanced →
    GP.GTree r.V r.E →
      r.K ⊆ r.V →
        ∀ (v : ℕ → GP135.Plane),
          r.weighted ((GP.Motion.rows r.z r.E) v) = ∑ i ∈ r.K, inner (GP.Motion.spin (r.tip i)) (v i)
'GP.Trial.Balanced.flux' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Full.weighted_surj : ∀ {L : Type} {r : GP.Trial L}, r.Full → r.K ⊆ r.V → Function.Surjective ⇑r.weighted
'GP.Trial.Full.weighted_surj' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Balanced.image : ∀ {L : Type} {r : GP.Trial L},
  r.Balanced → r.Full → GP.GTree r.V r.E → r.K ⊆ r.V → LinearMap.range r.internalRows = LinearMap.ker r.weighted
'GP.Trial.Balanced.image' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Balanced.compatible : ∀ {L : Type} {r : GP.Trial L},
  r.Balanced →
    r.Full →
      GP.GTree r.V r.E →
        r.K ⊆ r.V →
          ∀ (v : ℕ → GP135.Plane),
            (∃ w, (∀ i ∈ r.K, w i = v i) ∧ GP.Motion.Parallel r.z w r.E) ↔
              ∑ i ∈ r.K, inner (GP.Motion.spin (r.tip i)) (v i) = 0
'GP.Trial.Balanced.compatible' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.Motion.cross_add : ∀ (x y z : GP135.Plane), GP.Motion.cross x (y + z) = GP.Motion.cross x y + GP.Motion.cross x z
'GP.Motion.cross_add' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.Motion.cross_smul : ∀ (x y : GP135.Plane) (a : ℝ), GP.Motion.cross x (a • y) = a * GP.Motion.cross x y
'GP.Motion.cross_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.Motion.smul_cross : ∀ (x y : GP135.Plane) (a : ℝ), GP.Motion.cross (a • x) y = a * GP.Motion.cross x y
'GP.Motion.smul_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Motion.of_cross_zero : ∀ {d v : GP135.Plane}, d ≠ 0 → GP.Motion.cross d v = 0 → ∃ c, v = c • d
'GP.Motion.of_cross_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.Motion.spin_orthog : ∀ (x : GP135.Plane), inner x (GP.Motion.spin x) = 0
'GP.Motion.spin_orthog' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.Motion.spin_sub : ∀ (x y : GP135.Plane), GP.Motion.spin (x - y) = GP.Motion.spin x - GP.Motion.spin y
'GP.Motion.spin_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.Motion.spin_inj : Function.Injective GP.Motion.spin
'GP.Motion.spin_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Motion.positive_small : ∀ {p : ℝ → Prop}, (∀ᶠ (t : ℝ) in nhds 0, p t) → ∃ t, 0 < t ∧ t < 1 ∧ p t ∧ p (-t)
'GP.Motion.positive_small' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Motion.move_zero : ∀ {ι : Type} (x w : ι → GP135.Plane) (i : ι), GP.Motion.move x w 0 i = x i
'GP.Motion.move_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Motion.move_cont : ∀ {ι : Type} (x w : ι → GP135.Plane) (i : ι), Continuous fun t => GP.Motion.move x w t i
'GP.Motion.move_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Motion.move_sub : ∀ {ι : Type} (x w : ι → GP135.Plane) (t : ℝ) (i j : ι),
  GP.Motion.move x w t i - GP.Motion.move x w t j = x i - x j + t • (w i - w j)
'GP.Motion.move_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Motion.move_sq : ∀ {ι : Type} (x w : ι → GP135.Plane) (t : ℝ) (i j : ι),
  dist (GP.Motion.move x w t i) (GP.Motion.move x w t j) ^ 2 =
    dist (x i) (x j) ^ 2 + 2 * t * inner (x i - x j) (w i - w j) + (t * dist (w i) (w j)) ^ 2
'GP.Motion.move_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Motion.move_inj : ∀ {ι : Type} {x : ι → GP135.Plane} {a : Finset ι},
  Set.InjOn x ↑a → ∀ (w : ι → GP135.Plane), ∀ᶠ (t : ℝ) in nhds 0, Set.InjOn (GP.Motion.move x w t) ↑a
'GP.Motion.move_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Motion.Along.pull : ∀ {ι : Type} {z z' v : ι → GP135.Plane} {E : Finset (ι × ι)},
  GP.Motion.Along z z' E → GP.Motion.Parallel z' v E → GP.Motion.Parallel z v E
'GP.Motion.Along.pull' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Motion.Along.pos : ∀ {ι : Type} {z z' : ι → GP135.Plane} {E : Finset (ι × ι)},
  GP.Motion.Along z z' E → (∀ e ∈ E, z e.1 ≠ z e.2) → ∀ e ∈ E, z' e.1 ≠ z' e.2
'GP.Motion.Along.pos' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Motion.Parallel.small : ∀ {ι : Type} {x w : ι → GP135.Plane} {E : Finset (ι × ι)},
  GP.Motion.Parallel x w E → (∀ e ∈ E, x e.1 ≠ x e.2) → ∀ᶠ (t : ℝ) in nhds 0, GP.Motion.Along x (GP.Motion.move x w t) E
'GP.Motion.Parallel.small' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Motion.total_mid : ∀ {ι : Type} {x w : ι → GP135.Plane} {E : Finset (ι × ι)} {t : ℝ},
  GP.Motion.Along x (GP.Motion.move x w t) E →
    GP.Motion.Along x (GP.Motion.move x w (-t)) E →
      (∀ e ∈ E, x e.1 ≠ x e.2) →
        GP.total E (GP.Motion.move x w t) + GP.total E (GP.Motion.move x w (-t)) = 2 * GP.total E x
'GP.Motion.total_mid' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Motion.Tangent.small : ∀ {ι : Type} {x w : ι → GP135.Plane} {u : GP.Ultra ι} {s : Finset ι},
  GP.Motion.Tangent u s x w →
    GP.Spaced u s x → ∀ᶠ (t : ℝ) in nhds 0, GP.Spaced u s (GP.Motion.move x w t) ∧ GP.Motion.Survives u s x w t
'GP.Motion.Tangent.small' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.shorter_leaf : ∀ {L : Type} {r : GP.Trial L} {i j : ℕ},
  GP.neighbors r.E i = {j} →
    ∀ {z' : ℕ → GP135.Plane},
      (∀ (b : ℕ), b ≠ i → z' b = r.z b) → dist (z' i) (z' j) < dist (r.z i) (r.z j) → GP.total r.E z' < r.T
'GP.Trial.shorter_leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Ready.small : ∀ {L : Type} {r : GP.Trial L} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L}
  {f : GP.Fees u} {W : L → GP135.Plane} {σ : ℕ → ℝ} {v : ℕ → GP135.Plane},
  r.Ready f →
    GP.Motion.Tangent u r.s r.x W →
      r.FixedBases W →
        r.SlideRate σ →
          r.Fit W σ v →
            GP.Motion.Parallel r.z v r.E →
              ∀ᶠ (t : ℝ) in nhds 0,
                (r.act W σ v t).Ready f ∧ GP.Motion.Survives u r.s r.x W t ∧ (r.act W σ v t).D f = r.D f
'GP.Trial.Ready.small' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Ready.neighbor : ∀ {L : Type} {r : GP.Trial L} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L}
  {f : GP.Fees u}, r.Ready f → ∀ a ∈ r.s, ∃ b ∈ r.s, a ≠ b ∧ dist (r.x a) (r.x b) = u.d a b
'GP.Trial.Ready.neighbor' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Ready.same_rate_neighbor : ∀ {L : Type} {r : GP.Trial L} [inst : Fintype L] [inst_1 : DecidableEq L]
  {u : GP.Ultra L} {f : GP.Fees u} {W : L → GP135.Plane} {σ : ℕ → ℝ} {v : ℕ → GP135.Plane},
  r.Ready f →
    GP.Motion.Tangent u r.s r.x W →
      r.FixedBases W →
        r.SlideRate σ →
          r.Fit W σ v →
            GP.Motion.Parallel r.z v r.E → ∀ a ∈ r.s, ∃ b ∈ r.s, a ≠ b ∧ dist (r.x a) (r.x b) = u.d a b ∧ W a = W b
'GP.Trial.Ready.same_rate_neighbor' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Motion.touch : ∀ {p z d : GP135.Plane} {b : ℝ},
  z ≠ p → (∀ᶠ (t : ℝ) in nhds 0, dist p z + t * b ≤ dist (p + t • d) z) → inner (GP.arm z p) d = b
'GP.Motion.touch' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.T_leaf : ∀ {L : Type} {r : GP.Trial L} {i j : ℕ},
  GP.GTree r.V r.E →
    GP.neighbors r.E i = {j} →
      ∀ (d : GP135.Plane) (t : ℝ),
        (r.act 0 (GP.Trial.unitAt i) (GP.Trial.moveAt i d) t).T - r.T =
          dist (r.z i + t • d) (r.z j) - dist (r.z i) (r.z j)
'GP.Trial.T_leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.R_leaf : ∀ {L : Type} {r : GP.Trial L} {i : ℕ} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L},
  i ∈ r.K →
    ∀ (f : GP.Fees u) (d : GP135.Plane) (t : ℝ),
      (r.act 0 (GP.Trial.unitAt i) (GP.Trial.moveAt i d) t).R f - r.R f = t * r.baseCost f i
'GP.Trial.R_leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.TopD.stationary : ∀ {L : Type} {r : GP.Trial L} {i : ℕ} [inst : Fintype L] [inst_1 : DecidableEq L]
  {u : GP.Ultra L} {f : GP.Fees u},
  r.TopD f →
    r.Valid u →
      r.Trim →
        r.Full → GP.GTree r.V r.E → i ∈ r.K → (r.P i).Open → inner (r.tip i) (r.baseVec i) = GP135.q * r.baseCost f i
'GP.Trial.TopD.stationary' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.TopD.slope : ∀ {L : Type} {r : GP.Trial L} {i : ℕ} [inst : Fintype L] [inst_1 : DecidableEq L]
  {u : GP.Ultra L} {f : GP.Fees u},
  r.TopD f →
    r.Valid u →
      r.Trim →
        r.Full →
          GP.GTree r.V r.E →
            i ∈ r.K →
              (r.P i).Open →
                inner (r.tip i) (r.baseDir i) = GP135.q * (r.baseCost f i / u.d (r.P i).a (r.P i).b) ∧
                  |inner (r.tip i) (r.baseDir i)| ≤ GP135.q ∧ 1 / 2 ≤ |inner (GP.Motion.spin (r.tip i)) (r.baseDir i)|
'GP.Trial.TopD.slope' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.TopD.locked : ∀ {L : Type} {r : GP.Trial L} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L}
  {f : GP.Fees u},
  r.TopD f →
    r.Valid u →
      r.Trim →
        r.Full → GP.GTree r.V r.E → r.Balanced → (∀ i ∈ r.K, ∀ j ∈ r.K, (r.P i).Open → (r.P j).Open → i = j) → r.Locked
'GP.Trial.TopD.locked' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.TopD.edge_lemma : ∀ {L : Type} {r : GP.Trial L} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L}
  {f : GP.Fees u},
  r.TopD f →
    r.Valid u →
      r.Trim →
        r.Full →
          GP.GTree r.V r.E →
            r.Balanced →
              Set.InjOn r.z ↑r.K →
                (∀ i ∈ r.K, ∀ j ∈ r.K, (r.P i).Open → (r.P j).Open → i = j) →
                  ∀ {e : Finset (L × L)}, GP.TightSet u r.s r.x e → 2 * r.s.card ≤ e.card + 3 ∧ GP.Linked r.s e
'GP.Trial.TopD.edge_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Best.locked : ∀ {L : Type} {r : GP.Trial L} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L}
  {f : GP.Fees u}, r.Best f → r.Trim → r.Full → GP.GTree r.V r.E → r.Balanced → r.Locked
'GP.Trial.Best.locked' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Best.motion_balanced : ∀ {L : Type} {r : GP.Trial L} [inst : Fintype L] [inst_1 : DecidableEq L]
  {u : GP.Ultra L} {f : GP.Fees u},
  r.Best f →
    r.Trim →
      r.Full →
        GP.GTree r.V r.E →
          r.Balanced →
            Set.InjOn r.z ↑r.K →
              ∀ {e : Finset (L × L)},
                GP.TightSet u r.s r.x e →
                  (2 * r.s.card ≤ e.card + 3 ∧ GP.Linked r.s e) ∧
                    ∀ i ∈ r.K, ∀ j ∈ r.K, (r.P i).Open → (r.P j).Open → i = j
'GP.Trial.Best.motion_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Pin.slide_a : ∀ {L : Type} (p : GP.Pin L) (s t : ℝ), (p.slide s t).a = p.a
'GP.Pin.slide_a' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Pin.slide_b : ∀ {L : Type} (p : GP.Pin L) (s t : ℝ), (p.slide s t).b = p.b
'GP.Pin.slide_b' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Pin.slide_t : ∀ {L : Type} (p : GP.Pin L) (s t : ℝ), (p.slide s t).t = p.t + t * s
'GP.Pin.slide_t' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Pin.slide_zero : ∀ {L : Type} (p : GP.Pin L) (t : ℝ), p.slide 0 t = p
'GP.Pin.slide_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Pin.vertex_not_open : ∀ {L : Type} (a : L), ¬(GP.Pin.vertex a).Open
'GP.Pin.vertex_not_open' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Pin.small_slide : ∀ {L : Type} {p : GP.Pin L}, p.Open → ∀ (s : ℝ), ∀ᶠ (t : ℝ) in nhds 0, (p.slide s t).Open
'GP.Pin.small_slide' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Pin.slide_pt : ∀ {L : Type} (p : GP.Pin L) {x W : L → GP135.Plane},
  W p.a = 0 →
    W p.b = 0 → ∀ (s t : ℝ), (p.slide s t).pt (GP.Motion.move x W t) = p.pt x + t • (W p.a + s • (x p.b - x p.a))
'GP.Pin.slide_pt' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.zero_fixed : ∀ {L : Type} (r : GP.Trial L), r.FixedBases 0
'GP.Trial.zero_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.zero_slide : ∀ {L : Type} (r : GP.Trial L), r.SlideRate 0
'GP.Trial.zero_slide' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Trim.small_open : ∀ {L : Type} {r : GP.Trial L} {σ : ℕ → ℝ},
  r.Trim →
    r.SlideRate σ → ∀ (W : L → GP135.Plane) (v : ℕ → GP135.Plane), ∀ᶠ (t : ℝ) in nhds 0, r.SameOpen (r.act W σ v t)
'GP.Trial.Trim.small_open' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Trim.acted : ∀ {L : Type} {r : GP.Trial L} {W : L → GP135.Plane} {σ : ℕ → ℝ} {v : ℕ → GP135.Plane} {t : ℝ},
  r.Trim → r.SlideRate σ → r.SameOpen (r.act W σ v t) → (r.act W σ v t).Trim
'GP.Trial.Trim.acted' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.SameOpen.slide_pull : ∀ {L : Type} {r : GP.Trial L} {W : L → GP135.Plane} {σ : ℕ → ℝ} {v : ℕ → GP135.Plane}
  {t : ℝ}, r.SameOpen (r.act W σ v t) → ∀ {τ : ℕ → ℝ}, (r.act W σ v t).SlideRate τ → r.SlideRate τ
'GP.Trial.SameOpen.slide_pull' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Fit.zero_pull : ∀ {L : Type} {r : GP.Trial L} {W : L → GP135.Plane} {σ : ℕ → ℝ} {v : ℕ → GP135.Plane} {t : ℝ},
  r.FixedBases W →
    r.SameOpen (r.act W σ v t) →
      ∀ {τ : ℕ → ℝ} {w : ℕ → GP135.Plane}, (r.act W σ v t).SlideRate τ → (r.act W σ v t).Fit 0 τ w → r.Fit 0 τ w
'GP.Trial.Fit.zero_pull' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.acted : ∀ {L : Type} {r : GP.Trial L} {W : L → GP135.Plane} {σ : ℕ → ℝ} {v : ℕ → GP135.Plane} {t : ℝ}
  [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L},
  r.Valid u →
    r.Trim →
      r.FixedBases W →
        r.SlideRate σ →
          r.Fit W σ v → GP.Spaced u r.s (GP.Motion.move r.x W t) → r.SameOpen (r.act W σ v t) → (r.act W σ v t).Valid u
'GP.Trial.Valid.acted' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.small : ∀ {L : Type} {r : GP.Trial L} {W : L → GP135.Plane} {σ : ℕ → ℝ} {v : ℕ → GP135.Plane}
  [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L},
  r.Valid u →
    r.Trim →
      GP.Motion.Tangent u r.s r.x W →
        r.FixedBases W →
          r.SlideRate σ →
            r.Fit W σ v →
              ∀ᶠ (t : ℝ) in nhds 0,
                (r.act W σ v t).Valid u ∧
                  (r.act W σ v t).Trim ∧ r.SameOpen (r.act W σ v t) ∧ GP.Motion.Survives u r.s r.x W t
'GP.Trial.Valid.small' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.R_mid : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} (r : GP.Trial L)
  (f : GP.Fees u) (W : L → GP135.Plane) (σ : ℕ → ℝ) (v : ℕ → GP135.Plane) (t : ℝ),
  (r.act W σ v t).R f + (r.act W σ v (-t)).R f = 2 * r.R f
'GP.Trial.R_mid' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.R_still : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} (r : GP.Trial L)
  (f : GP.Fees u) (W : L → GP135.Plane) (v : ℕ → GP135.Plane) (t : ℝ), (r.act W 0 v t).R f = r.R f
'GP.Trial.R_still' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.T_mid : ∀ {L : Type} {r : GP.Trial L} {v : ℕ → GP135.Plane} {t : ℝ},
  r.Full →
    ∀ (W : L → GP135.Plane) (σ : ℕ → ℝ),
      GP.Motion.Along r.z (GP.Motion.move r.z v t) r.E →
        GP.Motion.Along r.z (GP.Motion.move r.z v (-t)) r.E → (r.act W σ v t).T + (r.act W σ v (-t)).T = 2 * r.T
'GP.Trial.T_mid' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.D_mid : ∀ {L : Type} {r : GP.Trial L} {v : ℕ → GP135.Plane} {t : ℝ} [inst : Fintype L]
  [inst_1 : DecidableEq L] {u : GP.Ultra L},
  r.Full →
    ∀ (f : GP.Fees u) (W : L → GP135.Plane) (σ : ℕ → ℝ),
      GP.Motion.Along r.z (GP.Motion.move r.z v t) r.E →
        GP.Motion.Along r.z (GP.Motion.move r.z v (-t)) r.E → (r.act W σ v t).D f + (r.act W σ v (-t)).D f = 2 * r.D f
'GP.Trial.D_mid' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.A_mid : ∀ {L : Type} (r : GP.Trial L) (u : GP.Ultra L) (W : L → GP135.Plane) (σ : ℕ → ℝ) (v : ℕ → GP135.Plane)
  (t : ℝ),
  2 * r.A u - ((r.act W σ v t).A u + (r.act W σ v (-t)).A u) = ∑ i ∈ r.K, 2 * (u.d (r.P i).a (r.P i).b * t * σ i) ^ 2
'GP.Trial.A_mid' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Locked.acted : ∀ {L : Type} {r : GP.Trial L} {W : L → GP135.Plane} {σ : ℕ → ℝ} {v : ℕ → GP135.Plane} {t : ℝ},
  r.Locked →
    r.FixedBases W →
      r.SameOpen (r.act W σ v t) → GP.Motion.Along r.z (GP.Motion.move r.z v t) r.E → (r.act W σ v t).Locked
'GP.Trial.Locked.acted' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.TopD.mid : ∀ {L : Type} {r : GP.Trial L} {W : L → GP135.Plane} {σ : ℕ → ℝ} {v : ℕ → GP135.Plane} {t : ℝ}
  [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {f : GP.Fees u},
  r.TopD f →
    r.Full →
      GP.Motion.Along r.z (GP.Motion.move r.z v t) r.E →
        GP.Motion.Along r.z (GP.Motion.move r.z v (-t)) r.E →
          (r.act W σ v t).Valid u →
            (r.act W σ v (-t)).Valid u → (r.act W σ v t).D f = r.D f ∧ (r.act W σ v (-t)).D f = r.D f
'GP.Trial.TopD.mid' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Best.no_slide : ∀ {L : Type} {r : GP.Trial L} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L}
  {f : GP.Fees u},
  r.Best f →
    r.Trim →
      r.Full →
        ∀ (σ : ℕ → ℝ) (v : ℕ → GP135.Plane),
          r.SlideRate σ → r.Fit 0 σ v → GP.Motion.Parallel r.z v r.E → ∀ i ∈ r.K, σ i = 0
'GP.Trial.Best.no_slide' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.tight_exists : ∀ {L : Type} [inst : Fintype L] (u : GP.Ultra L) (s : Finset L) (x : L → GP135.Plane),
  ∃ E, GP.TightSet u s x E
'GP.tight_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Best.full_balanced : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {f : GP.Fees u}
  {r : GP.Trial L},
  r.Best f →
    GP.GTree r.V r.E →
      r.Full ∧
        (∀ i ∈ r.I, ∑ j ∈ GP.neighbors r.E i, GP.arm (r.z i) (r.z j) = 0) ∧
          ∀ i ∈ r.I, ∀ (l : GP135.Plane →ₗ[ℝ] ℝ), l ≠ 0 → ∃ j ∈ GP.neighbors r.E i, l (r.z i) < l (r.z j)
'GP.Trial.Best.full_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.triangle : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L},
  r.Valid u →
    ∀ (f : GP.Fees u),
      r.Full →
        GP.GTree r.V r.E →
          ∀ {b : GP135.Tri} {v : Fin 3 → L},
            (∀ (i : Fin 3), v i ∈ r.s) →
              (∀ i ∈ r.s, ∃ j, v j = i) →
                (∀ (i : Fin 3), b i = r.x (v i)) →
                  (∀ (i j : Fin 3), dist (b i) (b j) = u.d (v i) (v j)) →
                    (∀ i ∈ r.I, GP.Hull.InsideAll r.s r.x (r.z i)) → GP135.q * r.R f ≤ r.T
'GP.Trial.Valid.triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Best.impossible : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {f : GP.Fees u}
  {r : GP.Trial L}, r.Best f → r.Trim → GP.GTree r.V r.E → False
'GP.Trial.Best.impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.network : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} (f : GP.Fees u)
  (r : GP.Trial L), r.Valid u → GP135.q * r.R f ≤ r.T
'GP.network' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Spaced.injOn : ∀ {L : Type} {u : GP.Ultra L} {s : Finset L} {x : L → GP135.Plane}, GP.Spaced u s x → Set.InjOn x ↑s
'GP.Spaced.injOn' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Spaced.two_step : ∀ {L : Type} {u : GP.Ultra L} {s : Finset L} {x : L → GP135.Plane},
  GP.Spaced u s x →
    ∀ {i j k : L},
      i ∈ s →
        j ∈ s →
          k ∈ s → dist (x i) (x j) = u.d i j → dist (x i) (x j) ≤ dist (x k) (x i) ∨ dist (x i) (x j) ≤ dist (x k) (x j)
'GP.Spaced.two_step' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.dist_line_sq : ∀ (X A B : GP135.Plane) (t : ℝ),
  dist X ((AffineMap.lineMap A B) t) ^ 2 = (1 - t) * dist X A ^ 2 + t * dist X B ^ 2 - t * (1 - t) * dist A B ^ 2
'GP.dist_line_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Pin.rev_a : ∀ {L : Type} (P : GP.Pin L), P.rev.a = P.b
'GP.Pin.rev_a' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Pin.rev_b : ∀ {L : Type} (P : GP.Pin L), P.rev.b = P.a
'GP.Pin.rev_b' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Pin.rev_t : ∀ {L : Type} (P : GP.Pin L), P.rev.t = 1 - P.t
'GP.Pin.rev_t' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Pin.rev_rev : ∀ {L : Type} (P : GP.Pin L), P.rev.rev = P
'GP.Pin.rev_rev' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Pin.rev_pt : ∀ {L : Type} (P : GP.Pin L) (x : L → GP135.Plane), P.rev.pt x = P.pt x
'GP.Pin.rev_pt' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Pin.rev_cost : ∀ {L : Type} {u : GP.Ultra L} [inst : Fintype L] [inst_1 : DecidableEq L] (P : GP.Pin L)
  (f : GP.Fees u) (B : Finset L), P.rev.cost f B = P.cost f B
'GP.Pin.rev_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Pin.Valid.rev : ∀ {L : Type} {u : GP.Ultra L} {s : Finset L} {x : L → GP135.Plane} {P : GP.Pin L},
  P.Valid u s x → P.rev.Valid u s x
'GP.Pin.Valid.rev' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Pin.Open.rev : ∀ {L : Type} {P : GP.Pin L}, P.Open → P.rev.Open
'GP.Pin.Open.rev' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Pin.Valid.dist_a : ∀ {L : Type} {u : GP.Ultra L} {s : Finset L} {x : L → GP135.Plane} {P : GP.Pin L},
  P.Valid u s x → dist (P.pt x) (x P.a) = P.t * dist (x P.a) (x P.b)
'GP.Pin.Valid.dist_a' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Pin.Valid.dist_b : ∀ {L : Type} {u : GP.Ultra L} {s : Finset L} {x : L → GP135.Plane} {P : GP.Pin L},
  P.Valid u s x → dist (P.pt x) (x P.b) = (1 - P.t) * dist (x P.a) (x P.b)
'GP.Pin.Valid.dist_b' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Pin.Valid.endpoint : ∀ {L : Type} {u : GP.Ultra L} {s : Finset L} {x : L → GP135.Plane} {P : GP.Pin L},
  P.Valid u s x → ¬P.Open → P.pt x = x P.a ∨ P.pt x = x P.b
'GP.Pin.Valid.endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.noVertex : ∀ {L : Type} {u : GP.Ultra L} {s : Finset L} {x : L → GP135.Plane},
  GP.Spaced u s x → ∀ {P : GP.Pin L}, P.Valid u s x → P.Open → ∀ {i : L}, i ∈ s → P.pt x ≠ x i
'GP.noVertex' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.nearest_endpoint : ∀ {L : Type} {u : GP.Ultra L} {s : Finset L} {x : L → GP135.Plane},
  GP.Spaced u s x →
    ∀ {P : GP.Pin L},
      P.Valid u s x →
        P.Open →
          ∀ {i : L},
            i ∈ s → dist (P.pt x) (x i) ≤ min (dist (P.pt x) (x P.a)) (dist (P.pt x) (x P.b)) → i = P.a ∨ i = P.b
'GP.nearest_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.planar : ∀ {L : Type} {u : GP.Ultra L} {s : Finset L} {x : L → GP135.Plane},
  GP.Spaced u s x → ∀ {P Q : GP.Pin L}, P.Valid u s x → Q.Valid u s x → P.Open → P.pt x = Q.pt x → P = Q ∨ P = Q.rev
'GP.planar' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Motion.pad_in : ∀ {ι V : Type} [inst : AddCommGroup V] [inst_1 : Module ℝ V] {s : Finset ι} (f : { x // x ∈ s } → V)
  {i : ι} (hi : i ∈ s), (GP.Motion.pad s) f i = f ⟨i, hi⟩
'GP.Motion.pad_in' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Motion.pad_out : ∀ {ι V : Type} [inst : AddCommGroup V] [inst_1 : Module ℝ V] {s : Finset ι}
  (f : { x // x ∈ s } → V) {i : ι}, i ∉ s → (GP.Motion.pad s) f i = 0
'GP.Motion.pad_out' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Motion.dim_plane : ∀ {ι : Type} (s : Finset ι), Module.finrank ℝ ({ x // x ∈ s } → GP135.Plane) = 2 * s.card
'GP.Motion.dim_plane' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Motion.dim_scalar : ∀ {ι : Type} (s : Finset ι), Module.finrank ℝ ({ x // x ∈ s } → ℝ) = s.card
'GP.Motion.dim_scalar' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Motion.rows_zero : ∀ {ι : Type} {z v : ι → GP135.Plane} {E : Finset (ι × ι)},
  (GP.Motion.rows z E) v = 0 ↔ GP.Motion.Parallel z v E
'GP.Motion.rows_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Motion.Parallel.sub : ∀ {ι : Type} {z v w : ι → GP135.Plane} {E : Finset (ι × ι)},
  GP.Motion.Parallel z v E → GP.Motion.Parallel z w E → GP.Motion.Parallel z (v - w) E
'GP.Motion.Parallel.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.mem_sliders : ∀ {L : Type} {r : GP.Trial L} {i : ℕ}, i ∈ r.sliders ↔ i ∈ r.K ∧ (r.P i).Open
'GP.Trial.mem_sliders' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.rates_allowed : ∀ {L : Type} (r : GP.Trial L) (d : r.Aux), r.SlideRate (r.rates d)
'GP.Trial.rates_allowed' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.complete_fit : ∀ {L : Type} (r : GP.Trial L) (W : L → GP135.Plane) (d : r.Aux),
  r.Fit W (r.rates d) (r.complete (W, d))
'GP.Trial.complete_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.dim_aux : ∀ {L : Type} (r : GP.Trial L), Module.finrank ℝ r.Aux = 2 * r.I.card + r.sliders.card
'GP.Trial.dim_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Full.dim_rods : ∀ {L : Type} {r : GP.Trial L},
  r.Full → r.K ⊆ r.V → Module.finrank ℝ ({ x // x ∈ r.E } → ℝ) = 2 * r.I.card + 1
'GP.Trial.Full.dim_rods' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Locked.inj : ∀ {L : Type} {r : GP.Trial L}, r.Locked → Function.Injective ⇑r.pureRows
'GP.Trial.Locked.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Locked.count : ∀ {L : Type} {r : GP.Trial L}, r.Locked → r.Full → r.K ⊆ r.V → r.sliders.card ≤ 1
'GP.Trial.Locked.count' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Locked.one : ∀ {L : Type} {r : GP.Trial L},
  r.Locked → r.Full → r.K ⊆ r.V → ∀ i ∈ r.K, ∀ j ∈ r.K, (r.P i).Open → (r.P j).Open → i = j
'GP.Trial.Locked.one' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Locked.complete_unique : ∀ {L : Type} {r : GP.Trial L},
  r.Locked →
    r.Full →
      r.K ⊆ r.V → r.sliders.Nonempty → ∀ (W : L → GP135.Plane), ∃! d, GP.Motion.Parallel r.z (r.complete (W, d)) r.E
'GP.Trial.Locked.complete_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Locked.unique_slide : ∀ {L : Type} {r : GP.Trial L},
  r.Locked →
    r.Full →
      r.K ⊆ r.V →
        ∀ {i : ℕ},
          i ∈ r.K →
            (r.P i).Open →
              ∀ (W : L → GP135.Plane), ∃! a, ∃ σ v, r.SlideRate σ ∧ σ i = a ∧ r.Fit W σ v ∧ GP.Motion.Parallel r.z v r.E
'GP.Trial.Locked.unique_slide' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Locked.rank : ∀ {L : Type} {r : GP.Trial L} {U Y : Type} [inst : AddCommGroup U] [inst_1 : Module ℝ U]
  [inst_2 : FiniteDimensional ℝ U] [inst_3 : AddCommGroup Y] [inst_4 : Module ℝ Y] [inst_5 : FiniteDimensional ℝ Y],
  r.Locked →
    r.Full →
      r.K ⊆ r.V →
        ∀ (W : U →ₗ[ℝ] L → GP135.Plane) (B : U →ₗ[ℝ] Y),
          (∀ (a : U),
              B a = 0 →
                ∀ (σ : ℕ → ℝ) (v : ℕ → GP135.Plane),
                  r.SlideRate σ → r.Fit (W a) σ v → GP.Motion.Parallel r.z v r.E → a = 0) →
            Module.finrank ℝ U + r.sliders.card ≤ Module.finrank ℝ Y + 1
'GP.Trial.Locked.rank' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.terminal_trial : ∀ {X Y : Finset GP135.Plane} {E : Finset (GP135.Plane × GP135.Plane)},
  X.Nonempty →
    X ⊆ Y →
      GP.GTree Y E →
        ∃ r,
          r.Valid (GP.geoUltra X) ∧
            r.s = Finset.univ ∧
              r.x = Subtype.val ∧
                r.k = X.card ∧
                  (∀ (i : { x // x ∈ X }), ∃ k ∈ r.K, r.P k = GP.Pin.vertex i ∧ r.B k = {i}) ∧
                    r.R (GP.geoUltra X).fees = (GP.geoUltra X).H ∧ r.T = ∑ e ∈ E, dist e.1 e.2
'GP.terminal_trial' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.reduce_rods : ∀ {V K : Finset ℕ} {E : Finset (ℕ × ℕ)},
  K.Nonempty →
    K ⊆ V →
      GP.Ends V E →
        GP.Linked V E →
          ∀ (z : ℕ → GP135.Plane),
            ∃ W F, K ⊆ W ∧ GP.GTree W F ∧ GP.total F z ≤ GP.total E z ∧ W.card ≤ V.card ∧ GP.Irreducible W K F z
'GP.reduce_rods' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Irreducible.degree : ∀ {V K : Finset ℕ} {E : Finset (ℕ × ℕ)} {z : ℕ → GP135.Plane},
  GP.Irreducible V K E z → GP.GTree V E → K.Nonempty → K ⊆ V → ∀ i ∈ V \ K, 3 ≤ (GP.neighbors E i).card
'GP.Irreducible.degree' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Irreducible.injOn : ∀ {V K : Finset ℕ} {E : Finset (ℕ × ℕ)} {z : ℕ → GP135.Plane},
  GP.Irreducible V K E z → GP.GTree V E → K ⊆ V → Set.InjOn z ↑K → Set.InjOn z ↑V
'GP.Irreducible.injOn' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.GTree.count_sides : ∀ {V K : Finset ℕ} {E : Finset (ℕ × ℕ)},
  GP.GTree V E →
    K ⊆ V →
      ∑ i ∈ V \ K, (GP.neighbors E i).card + ∑ i ∈ K, (GP.neighbors E i).card = 2 * E.card ∧
        (V \ K).card + K.card = V.card
'GP.GTree.count_sides' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Irreducible.bound : ∀ {V K : Finset ℕ} {E : Finset (ℕ × ℕ)} {z : ℕ → GP135.Plane},
  GP.Irreducible V K E z → GP.GTree V E → K.Nonempty → K ⊆ V → V.card ≤ 2 * K.card
'GP.Irreducible.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.GTree.trivalent_count : ∀ {V K : Finset ℕ} {E : Finset (ℕ × ℕ)},
  GP.GTree V E →
    K ⊆ V →
      (∀ i ∈ V \ K, (GP.neighbors E i).card = 3) → (∀ i ∈ K, (GP.neighbors E i).card = 1) → (V \ K).card + 2 = K.card
'GP.GTree.trivalent_count' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.regraph : ∀ {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L]
  {u : GP.Ultra L} {r : GP.Trial L},
  r.Valid u →
    r.K ⊆ V →
      GP.Ends V E →
        GP.Linked V E → { V := V, E := E, K := r.K, B := r.B, P := r.P, s := r.s, x := r.x, z := r.z }.Valid u
'GP.Trial.Valid.regraph' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.reduce : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L},
  r.Valid u →
    ∀ (f : GP.Fees u), ∃ w, w.Valid u ∧ w.k = r.k ∧ w.R f = r.R f ∧ w.A u = r.A u ∧ w.T ≤ r.T ∧ w.V.card ≤ 2 * r.k
'GP.Trial.Valid.reduce' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Best.copy : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L}
  {f : GP.Fees u},
  r.Best f →
    ∀ {w : GP.Trial L},
      w.Valid u → w.k = r.k → w.D f = r.D f → w.T = r.T → w.A u = r.A u → w.V.card = r.V.card → w.Best f
'GP.Trial.Best.copy' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Best.shortest : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L}
  {f : GP.Fees u}, r.Best f → ∀ {w : GP.Trial L}, w.Valid u → w.k = r.k → w.R f = r.R f → r.T ≤ w.T
'GP.Trial.Best.shortest' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Best.irreducible : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L}
  {f : GP.Fees u}, r.Best f → GP.Irreducible r.V r.K r.E r.z
'GP.Trial.Best.irreducible' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Best.tree : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L}
  {f : GP.Fees u}, r.Best f → ∃ w, w.Best f ∧ GP.GTree w.V w.E ∧ w.P = r.P ∧ w.K = r.K ∧ w.s = r.s
'GP.Trial.Best.tree' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.finite_numbering : ∀ {ι : Type} [inst : DecidableEq ι] [inst : Inhabited ι] (V : Finset ι),
  ∃ φ ψ, (∀ i ∈ V, ψ (φ i) = i) ∧ Set.InjOn φ ↑V ∧ Finset.image φ V = Finset.range V.card
'GP.finite_numbering' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.rename : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {r : GP.Trial L},
  r.Valid u →
    ∀ (f : GP.Fees u),
      ∃ w, w.Valid u ∧ w.V = Finset.range r.V.card ∧ w.k = r.k ∧ w.T = r.T ∧ w.R f = r.R f ∧ w.A u = r.A u
'GP.Trial.Valid.rename' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Linked.connected : ∀ {ι : Type} {V : Finset ι} {E : Finset (ι × ι)}, GP.Linked V E → GP.MST.Connected V E
'GP.Linked.connected' depends on axioms: [propext, Quot.sound]
@GP.MST.Connected.linked : ∀ {ι : Type} {V : Finset ι} {E : Finset (ι × ι)}, GP.MST.Connected V E → GP.Linked V E
'GP.MST.Connected.linked' depends on axioms: [propext, Quot.sound]
@GP.total_nonneg : ∀ {ι : Type} (E : Finset (ι × ι)) (z : ι → GP135.Plane), 0 ≤ GP.total E z
'GP.total_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ends.subset : ∀ {ι : Type} {V : Finset ι} {E : Finset (ι × ι)}, GP.Ends V E → E ⊆ V ×ˢ V
'GP.Ends.subset' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.GTree.rodEnds : ∀ {ι : Type} {V : Finset ι} {E : Finset (ι × ι)} [inst : DecidableEq ι], GP.GTree V E → GP.Ends V E
'GP.GTree.rodEnds' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.mem_neighbors : ∀ {ι : Type} {E : Finset (ι × ι)} {i j : ι} [inst : DecidableEq ι],
  j ∈ GP.neighbors E i ↔ GP.MST.Adj E i j
'GP.mem_neighbors' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.GTree.neighbor_mem : ∀ {ι : Type} {V : Finset ι} {E : Finset (ι × ι)} {i j : ι} [inst : DecidableEq ι],
  GP.GTree V E → j ∈ GP.neighbors E i → j ∈ V
'GP.GTree.neighbor_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.GTree.not_mem_neighbors : ∀ {ι : Type} {V : Finset ι} {E : Finset (ι × ι)} [inst : DecidableEq ι],
  GP.GTree V E → ∀ (i : ι), i ∉ GP.neighbors E i
'GP.GTree.not_mem_neighbors' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.GTree.degree_pos : ∀ {ι : Type} {V : Finset ι} {E : Finset (ι × ι)} {i : ι} [inst : DecidableEq ι],
  GP.GTree V E → 2 ≤ V.card → i ∈ V → 0 < (GP.neighbors E i).card
'GP.GTree.degree_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.GTree.degree_sum : ∀ {ι : Type} {V : Finset ι} {E : Finset (ι × ι)} [inst : DecidableEq ι],
  GP.GTree V E → ∑ i ∈ V, (GP.neighbors E i).card = 2 * E.card
'GP.GTree.degree_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.GTree.dist_le_total : ∀ {ι : Type} {V : Finset ι} {E : Finset (ι × ι)} [inst : DecidableEq ι],
  GP.GTree V E → ∀ (z : ι → GP135.Plane), ∀ i ∈ V, ∀ j ∈ V, dist (z i) (z j) ≤ GP.total E z
'GP.GTree.dist_le_total' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.GTree.total_le : ∀ {ι : Type} {V : Finset ι} {E F : Finset (ι × ι)} [inst : DecidableEq ι],
  GP.GTree V F → GP.MST.Subedges F E → ∀ (z : ι → GP135.Plane), GP.total F z ≤ GP.total E z
'GP.GTree.total_le' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Linked.dist_le_total : ∀ {ι : Type} {V : Finset ι} {E : Finset (ι × ι)} [inst : DecidableEq ι],
  GP.Linked V E → GP.Ends V E → ∀ (z : ι → GP135.Plane) {i j : ι}, i ∈ V → j ∈ V → dist (z i) (z j) ≤ GP.total E z
'GP.Linked.dist_le_total' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.Scheme.compact_box : ∀ (L : Type) (R : ℝ), IsCompact (GP.Scheme.box L R)
'GP.Scheme.compact_box' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Scheme.cx : ∀ {L : Type} (i : L), Continuous fun y => y.1 i
'GP.Scheme.cx' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Scheme.cz : ∀ {L : Type} (i : ℕ), Continuous fun y => y.2.1 i
'GP.Scheme.cz' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Scheme.ct : ∀ {L : Type} (i : ℕ), Continuous fun y => y.2.2 i
'GP.Scheme.ct' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Scheme.cpt : ∀ {L : Type} {n : ℕ} (d : GP.Scheme L n) (i : ℕ), Continuous fun y => ((d.make y).P i).pt (d.make y).x
'GP.Scheme.cpt' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Scheme.cT : ∀ {L : Type} {n : ℕ} (d : GP.Scheme L n), Continuous fun y => (d.make y).T
'GP.Scheme.cT' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Scheme.cA : ∀ {L : Type} {n : ℕ} (d : GP.Scheme L n) (u : GP.Ultra L), Continuous fun y => (d.make y).A u
'GP.Scheme.cA' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Scheme.cR : ∀ {L : Type} {n : ℕ} (d : GP.Scheme L n) [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L}
  (f : GP.Fees u), Continuous fun y => (d.make y).R f
'GP.Scheme.cR' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Scheme.cD : ∀ {L : Type} {n : ℕ} (d : GP.Scheme L n) [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L}
  (f : GP.Fees u), Continuous fun y => (d.make y).D f
'GP.Scheme.cD' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Scheme.closedAll : ∀ {ι : Sort u_1} {X : Type u_2} [inst : TopologicalSpace X] {F : ι → X → Prop},
  (∀ (i : ι), IsClosed {x | F i x}) → IsClosed {x | ∀ (i : ι), F i x}
'GP.Scheme.closedAll' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Scheme.closedValid : ∀ {L : Type} {n : ℕ} (d : GP.Scheme L n) [inst : Fintype L] [inst_1 : DecidableEq L]
  (u : GP.Ultra L), IsClosed {y | (d.make y).Valid u}
'GP.Scheme.closedValid' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.compact_scores : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} (f : GP.Fees u) (k : ℕ)
  (R : ℝ), IsCompact (GP.scores f k R)
'GP.compact_scores' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.of_mem_scores : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {f : GP.Fees u} {k : ℕ}
  {R : ℝ} {v : GP.Score}, v ∈ GP.scores f k R → ∃ r, r.Valid u ∧ r.k = k ∧ r.score f = v
'GP.of_mem_scores' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.compact_winner : ∀ {S : Set GP.Score}, IsCompact S → S.Nonempty → ∃ a ∈ S, ∀ b ∈ S, GP.Wins a b
'GP.compact_winner' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.score_bound : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {f : GP.Fees u} {k : ℕ}
  {a : GP.Score}, a ∈ GP.scores f k f.radius → a.2.2.2 ≤ 2 * k
'GP.score_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.represent : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {f : GP.Fees u}
  {r : GP.Trial L},
  r.Valid u → 0 < r.D f → ∃ w, w.score f ∈ GP.scores f r.k f.radius ∧ r.D f ≤ w.D f ∧ w.R f = r.R f ∧ w.A u = r.A u
'GP.Trial.Valid.represent' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.compete : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {f : GP.Fees u}
  {a : GP.Score} {k : ℕ},
  a ∈ GP.scores f k f.radius →
    0 < a.1 →
      (∀ b ∈ GP.scores f k f.radius, GP.Wins a b) → ∀ (r : GP.Trial L), r.Valid u → r.k = k → GP.Wins a (r.score f)
'GP.Trial.compete' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.exists_best : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} {f : GP.Fees u}
  (r : GP.Trial L), r.Valid u → 0 < r.D f → ∃ z, z.Best f
'GP.Trial.exists_best' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Standard.weight_mk : ∀ {X : Finset GP135.Plane} (i j : { x // x ∈ X }), GP.Standard.weight s(i, j) = dist ↑i ↑j
'GP.Standard.weight_mk' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Standard.forget_injective : ∀ {X : Finset GP135.Plane} {E : Finset (GP135.Plane × GP135.Plane)}
  (t : GP.MST.Spanning X E), Function.Injective (GP.Standard.forget t)
'GP.Standard.forget_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Standard.graph_edges : ∀ {X : Finset GP135.Plane} {E : Finset (GP135.Plane × GP135.Plane)}
  (t : GP.MST.Spanning X E), Finset.image (GP.Standard.forget t) E.attach = (GP.Standard.graph t).edgeFinset
'GP.Standard.graph_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Standard.graph_card : ∀ {X : Finset GP135.Plane} {E : Finset (GP135.Plane × GP135.Plane)} (t : GP.MST.Spanning X E),
  (GP.Standard.graph t).edgeFinset.card = E.card
'GP.Standard.graph_card' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Standard.graph_length : ∀ {X : Finset GP135.Plane} {E : Finset (GP135.Plane × GP135.Plane)}
  (t : GP.MST.Spanning X E), GP.Standard.length (GP.Standard.graph t) = ∑ e ∈ E, dist e.1 e.2
'GP.Standard.graph_length' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Standard.graph_reachable : ∀ {X : Finset GP135.Plane} {E : Finset (GP135.Plane × GP135.Plane)}
  (t : GP.MST.Spanning X E) {a b : GP135.Plane} (ha : a ∈ X) (hb : b ∈ X),
  GP.MST.Reach E a b → (GP.Standard.graph t).Reachable ⟨a, ha⟩ ⟨b, hb⟩
'GP.Standard.graph_reachable' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Standard.graph_isTree : ∀ {X : Finset GP135.Plane} {E : Finset (GP135.Plane × GP135.Plane)},
  X.Nonempty → ∀ (t : GP.MST.Spanning X E), (GP.Standard.graph t).IsTree
'GP.Standard.graph_isTree' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Standard.directions_adj : ∀ {X : Finset GP135.Plane} (G : SimpleGraph { x // x ∈ X }) (i j : { x // x ∈ X }),
  GP.MST.Adj (GP.Standard.directions G) ↑i ↑j ↔ G.Adj i j
'GP.Standard.directions_adj' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Standard.directions_connected : ∀ {X : Finset GP135.Plane} {G : SimpleGraph { x // x ∈ X }},
  G.Connected → GP.MST.Connected X (GP.Standard.directions G)
'GP.Standard.directions_connected' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Standard.represent : ∀ {X : Finset GP135.Plane} {G : SimpleGraph { x // x ∈ X }},
  G.IsTree → ∃ E, ∃ (t : GP.MST.Spanning X E), GP.Standard.graph t = G
'GP.Standard.represent' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Standard.lengths_eq : ∀ {X : Finset GP135.Plane},
  X.Nonempty →
    {r | ∃ G, G.IsTree ∧ GP.Standard.length G = r} = {r | ∃ E, GP.MST.Spanning X E ∧ ∑ e ∈ E, dist e.1 e.2 = r}
'GP.Standard.lengths_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Standard.M_isLeast : ∀ {X : Finset GP135.Plane},
  X.Nonempty → IsLeast {r | ∃ G, G.IsTree ∧ GP.Standard.length G = r} (GP.M X)
'GP.Standard.M_isLeast' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.arm_norm : ∀ {p z : GP135.Plane}, p ≠ z → ‖GP.arm p z‖ = 1
'GP.arm_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.arm_smul : ∀ {p z : GP135.Plane}, p ≠ z → dist p z • GP.arm p z = z - p
'GP.arm_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.arm_step : ∀ {p z w : GP135.Plane} {t ε : ℝ},
  p ≠ z → 0 < t → ‖w‖ ^ 2 * t < ε * dist p z → dist (p + t • w) z < dist p z - t * inner (GP.arm p z) w + t * ε / 2
'GP.arm_step' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.arms_obtuse : ∀ {p y z : GP135.Plane},
  p ≠ y →
    p ≠ z →
      (∀ (w : GP135.Plane), dist p y + dist p z ≤ dist p w + dist w y + dist w z) →
        inner (GP.arm p y) (GP.arm p z) ≤ -1 / 2
'GP.arms_obtuse' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.unit_triple_balance : ∀ {a b c : GP135.Plane},
  ‖a‖ = 1 →
    ‖b‖ = 1 →
      ‖c‖ = 1 → inner a b ≤ -1 / 2 → inner a c ≤ -1 / 2 → inner b c ≤ -1 / 2 → a + b + c = 0 ∧ inner a b = -1 / 2
'GP.unit_triple_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.arm_pair_independent : ∀ {a b : GP135.Plane}, ‖a‖ = 1 → ‖b‖ = 1 → inner a b = -1 / 2 → LinearIndependent ℝ ![a, b]
'GP.arm_pair_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.star : ∀ {N : Finset ℕ} {z : ℕ → GP135.Plane} {p : GP135.Plane},
  (∀ j ∈ N, p ≠ z j) →
    (∀ a ∈ N,
        ∀ b ∈ N, a ≠ b → ∀ (y : GP135.Plane), dist p (z a) + dist p (z b) ≤ dist p y + dist y (z a) + dist y (z b)) →
      3 ≤ N.card →
        N.card = 3 ∧ ∑ j ∈ N, GP.arm p (z j) = 0 ∧ ∀ (l : GP135.Plane →ₗ[ℝ] ℝ), l ≠ 0 → ∃ j ∈ N, l p < l (z j)
'GP.star' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Ends.remap : ∀ {ι κ : Type} [inst : DecidableEq κ] {V : Finset ι} {E : Finset (ι × ι)},
  GP.Ends V E → ∀ (φ : ι → κ), GP.Ends (Finset.image φ V) (GP.remap φ E)
'GP.Ends.remap' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Linked.remap : ∀ {ι κ : Type} [inst : DecidableEq κ] {V : Finset ι} {E : Finset (ι × ι)},
  GP.Linked V E → ∀ (φ : ι → κ), GP.Linked (Finset.image φ V) (GP.remap φ E)
'GP.Linked.remap' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.total_remap_le : ∀ {ι κ : Type} [inst : DecidableEq κ] (E : Finset (ι × ι)) (φ : ι → κ) (z : κ → GP135.Plane),
  GP.total (GP.remap φ E) z ≤ GP.total E (z ∘ φ)
'GP.total_remap_le' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.total_remap : ∀ {ι κ : Type} [inst : DecidableEq κ] {V : Finset ι} {E : Finset (ι × ι)},
  GP.Ends V E → ∀ {φ : ι → κ}, Set.InjOn φ ↑V → ∀ (z : κ → GP135.Plane), GP.total (GP.remap φ E) z = GP.total E (z ∘ φ)
'GP.total_remap' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.GTree.star : ∀ {ι : Type} [inst : DecidableEq ι] {V : Finset ι} {E : Finset (ι × ι)},
  GP.GTree V E →
    ∀ (i : ι) (z : ι → GP135.Plane), GP.total E z = ∑ j ∈ GP.neighbors E i, dist (z i) (z j) + GP.total (GP.rest E i) z
'GP.GTree.star' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.crush_image : ∀ {ι : Type} [inst : DecidableEq ι] {V : Finset ι} {i a : ι},
  a ∈ V → a ≠ i → Finset.image (GP.crush i a) V = V.erase i
'GP.crush_image' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.collapse : ∀ {ι : Type} [inst : DecidableEq ι] {V : Finset ι} {E : Finset (ι × ι)} {i a : ι},
  GP.GTree V E →
    a ∈ V →
      a ≠ i →
        ∀ (z : ι → GP135.Plane),
          GP.total E (z ∘ GP.crush i a) ≤ GP.total E z →
            ∃ F, GP.Ends (V.erase i) F ∧ GP.Linked (V.erase i) F ∧ GP.total F z ≤ GP.total E z
'GP.collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.collapse_coincident : ∀ {ι : Type} [inst : DecidableEq ι] {V : Finset ι} {E : Finset (ι × ι)} {i a : ι},
  GP.GTree V E →
    a ∈ V →
      a ≠ i →
        ∀ (z : ι → GP135.Plane),
          z i = z a → ∃ F, GP.Ends (V.erase i) F ∧ GP.Linked (V.erase i) F ∧ GP.total F z ≤ GP.total E z
'GP.collapse_coincident' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.collapse_small : ∀ {ι : Type} [inst : DecidableEq ι] {V : Finset ι} {E : Finset (ι × ι)} {i : ι},
  GP.GTree V E →
    i ∈ V →
      2 ≤ V.card →
        (GP.neighbors E i).card ≤ 2 →
          ∀ (z : ι → GP135.Plane), ∃ F, GP.Ends (V.erase i) F ∧ GP.Linked (V.erase i) F ∧ GP.total F z ≤ GP.total E z
'GP.collapse_small' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.tight_iff_mst : ∀ {X : Finset GP135.Plane} (i j : { x // x ∈ X }),
  i ≠ j →
    (dist ↑i ↑j = (GP.geoUltra X).d i j ↔ ∃ E, GP.MST.Spanning X E ∧ GP.MST.length E = GP.M X ∧ GP.MST.Adj E ↑i ↑j)
'GP.tight_iff_mst' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.tight_iff_standard : ∀ {X : Finset GP135.Plane} (i j : { x // x ∈ X }),
  i ≠ j → (dist ↑i ↑j = (GP.geoUltra X).d i j ↔ ∃ G, G.IsTree ∧ GP.Standard.length G = GP.M X ∧ G.Adj i j)
'GP.tight_iff_standard' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Pin.Valid.normPin : ∀ {L : Type} [inst : DecidableEq L] {u : GP.Ultra L} {s : Finset L} {x : L → GP135.Plane}
  {p : GP.Pin L},
  p.Valid u s x →
    p.normPin.Valid u s x ∧
      p.normPin.pt x = p.pt x ∧
        ((∃ a, p.normPin = GP.Pin.vertex a) ∨ p.normPin.Open) ∧
          u.d p.normPin.a p.normPin.b ^ 2 * p.normPin.t * (1 - p.normPin.t) = u.d p.a p.b ^ 2 * p.t * (1 - p.t)
'GP.Pin.Valid.normPin' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Best.trim : ∀ {L : Type} [inst : DecidableEq L] {u : GP.Ultra L} [inst_1 : Fintype L] {r : GP.Trial L}
  {f : GP.Fees u}, r.Best f → GP.GTree r.V r.E → ∃ w, w.Best f ∧ w.Trim ∧ GP.GTree w.V w.E
'GP.Trial.Best.trim' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.one_R : ∀ {L : Type} [inst : DecidableEq L] {u : GP.Ultra L} [inst_1 : Fintype L] {r : GP.Trial L},
  r.Valid u → ∀ (f : GP.Fees u), r.k = 1 → r.R f = 0
'GP.Trial.Valid.one_R' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.two_R : ∀ {L : Type} [inst : DecidableEq L] {u : GP.Ultra L} [inst_1 : Fintype L] {r : GP.Trial L},
  r.Valid u →
    ∀ (f : GP.Fees u) {i j : ℕ}, i ≠ j → r.K = {i, j} → r.R f = (r.P i).cost f (r.B i) - (r.P j).cost f (r.B i)
'GP.Trial.Valid.two_R' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Valid.few : ∀ {L : Type} [inst : DecidableEq L] {u : GP.Ultra L} [inst_1 : Fintype L] {r : GP.Trial L},
  r.Valid u → ∀ (f : GP.Fees u), r.k ≤ 2 → r.D f ≤ 0
'GP.Trial.Valid.few' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Trial.Best.many : ∀ {L : Type} [inst : DecidableEq L] {u : GP.Ultra L} [inst_1 : Fintype L] {r : GP.Trial L}
  {f : GP.Fees u}, r.Best f → 3 ≤ r.k
'GP.Trial.Best.many' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.div_add : ∀ {L : Type} {E : Finset (L × L)} (f g : { x // x ∈ E } → ℝ) (i : L),
  GP.Wind.div E (f + g) i = GP.Wind.div E f i + GP.Wind.div E g i
'GP.Wind.div_add' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.div_smul : ∀ {L : Type} {E : Finset (L × L)} (f : { x // x ∈ E } → ℝ) (r : ℝ) (i : L),
  GP.Wind.div E (r • f) i = r * GP.Wind.div E f i
'GP.Wind.div_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.div_sum : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane},
  GP.Drawing s E x →
    ∀ (f : { x // x ∈ E } → ℝ) (b : L → ℝ), ∑ i ∈ s, b i * GP.Wind.div E f i = ∑ e, (b (↑e).1 - b (↑e).2) * f e
'GP.Wind.div_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.div_total : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane},
  GP.Drawing s E x → ∀ (f : { x // x ∈ E } → ℝ), ∑ i ∈ s, GP.Wind.div E f i = 0
'GP.Wind.div_total' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.weight_add : ∀ {L : Type} {E : Finset (L × L)} {x : L → GP135.Plane} (c : ℝ) (z : GP135.Plane)
  (f g : { x // x ∈ E } → ℝ), GP.Wind.weight E x c z (f + g) = GP.Wind.weight E x c z f + GP.Wind.weight E x c z g
'GP.Wind.weight_add' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.weight_smul : ∀ {L : Type} {E : Finset (L × L)} {x : L → GP135.Plane} (c : ℝ) (z : GP135.Plane)
  (f : { x // x ∈ E } → ℝ) (r : ℝ), GP.Wind.weight E x c z (r • f) = r * GP.Wind.weight E x c z f
'GP.Wind.weight_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.weight_adjust : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane},
  GP.Drawing s E x →
    ∀ (c : ℝ) (p z : GP135.Plane) (f : GP.Wind.Flow s E),
      GP.Wind.weight E x c z ↑f = ∑ e, GP.Wind.adjusted c p (x (↑e).1) (x (↑e).2) z * ↑f e
'GP.Wind.weight_adjust' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.joins_drawing : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane},
  GP.Drawing s E x → ∀ {z : GP135.Plane} {e : L × L}, e ∈ E → GP.Wind.Joins (x e.1) (x e.2) z → GP.OnDrawing s E x z
'GP.Wind.joins_drawing' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.joins_other : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane},
  GP.Drawing s E x →
    ∀ {e d : L × L},
      e ∈ E →
        d ∈ E →
          ∀ {t : ℝ}, t ∈ Set.Ioo 0 1 → GP.Wind.Joins (x d.1) (x d.2) ((AffineMap.lineMap (x e.1) (x e.2)) t) → e = d
'GP.Wind.joins_other' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.const_of_preconnected : ∀ {A B : Type} [inst : TopologicalSpace A] {S : Set A} {g : A → B},
  IsPreconnected S → (∀ z ∈ S, ∀ᶠ (w : A) in nhds z, g w = g z) → ∀ {p q : A}, p ∈ S → q ∈ S → g p = g q
'GP.Wind.const_of_preconnected' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.vertical_pair : ∀ {P : GP135.Plane → Prop} {c : ℝ} {a b z : GP135.Plane},
  GP.Wind.height c a b z = 0 →
    (∀ᶠ (w : GP135.Plane) in nhds z, P w) →
      ∃ u v,
        P u ∧
          P v ∧
            (GP.Wind.X c) u = (GP.Wind.X c) z ∧
              (GP.Wind.X c) v = (GP.Wind.X c) z ∧ 0 < GP.Wind.height c a b u ∧ GP.Wind.height c a b v < 0
'GP.Wind.vertical_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.tag_const : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane}
  (D : GP.Wind.Chart s E x) {z : GP135.Plane}, ¬GP.OnDrawing s E x z → ∀ᶠ (w : GP135.Plane) in nhds z, D.tag w = D.tag z
'GP.Wind.Chart.tag_const' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.Chart.jump : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane} (D : GP.Wind.Chart s E x)
  (e : { x // x ∈ E }) {t : ℝ},
  t ∈ Set.Ioo 0 1 →
    ∀ {A B : GP.Wind.Tag s E},
      (∀ᶠ (w : GP135.Plane) in nhds ((AffineMap.lineMap (x (↑e).1) (x (↑e).2)) t),
          (0 < GP.Wind.height D.c (x (↑e).1) (x (↑e).2) w → D.tag w = A) ∧
            (GP.Wind.height D.c (x (↑e).1) (x (↑e).2) w < 0 → D.tag w = B)) →
        ∀ (f : GP.Wind.Flow s E), A.1 f = B.1 f → ↑f e = 0
'GP.Wind.Chart.jump' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.Wind.X_apply : ∀ (c : ℝ) (p : GP135.Plane), (GP.Wind.X c) p = p 0 + c * p 1
'GP.Wind.X_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.Wind.Y_apply : ∀ (p : GP135.Plane), GP.Wind.Y p = p 1
'GP.Wind.Y_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.ext : ∀ {c : ℝ} {p q : GP135.Plane}, (GP.Wind.X c) p = (GP.Wind.X c) q → GP.Wind.Y p = GP.Wind.Y q → p = q
'GP.Wind.ext' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.shear : ∀ {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane},
  GP.Drawing s E x → ∃ c, ∀ e ∈ E, (GP.Wind.X c) (x e.1) ≠ (GP.Wind.X c) (x e.2)
'GP.Wind.shear' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.Wind.X_vertical : ∀ (c : ℝ), (GP.Wind.X c) (GP.Wind.vertical c) = 0
'GP.Wind.X_vertical' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.Wind.Y_vertical : ∀ (c : ℝ), GP.Wind.Y (GP.Wind.vertical c) = 1
'GP.Wind.Y_vertical' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.Wind.par_cont : ∀ (c : ℝ) (a b : GP135.Plane), Continuous (GP.Wind.par c a b)
'GP.Wind.par_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.Wind.height_cont : ∀ (c : ℝ) (a b : GP135.Plane), Continuous (GP.Wind.height c a b)
'GP.Wind.height_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.Wind.line_X : ∀ (c : ℝ) (a b : GP135.Plane) (t : ℝ),
  (GP.Wind.X c) ((AffineMap.lineMap a b) t) = (GP.Wind.X c) a + t * ((GP.Wind.X c) b - (GP.Wind.X c) a)
'GP.Wind.line_X' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.Wind.line_Y : ∀ (a b : GP135.Plane) (t : ℝ),
  GP.Wind.Y ((AffineMap.lineMap a b) t) = GP.Wind.Y a + t * (GP.Wind.Y b - GP.Wind.Y a)
'GP.Wind.line_Y' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.par_line : ∀ {c : ℝ} {a b : GP135.Plane},
  (GP.Wind.X c) a ≠ (GP.Wind.X c) b → ∀ (t : ℝ), GP.Wind.par c a b ((AffineMap.lineMap a b) t) = t
'GP.Wind.par_line' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.height_line : ∀ {c : ℝ} {a b : GP135.Plane},
  (GP.Wind.X c) a ≠ (GP.Wind.X c) b → ∀ (t : ℝ), GP.Wind.height c a b ((AffineMap.lineMap a b) t) = 0
'GP.Wind.height_line' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.line_of_height : ∀ {c : ℝ} {a b z : GP135.Plane},
  (GP.Wind.X c) a ≠ (GP.Wind.X c) b → GP.Wind.height c a b z = 0 → (AffineMap.lineMap a b) (GP.Wind.par c a b z) = z
'GP.Wind.line_of_height' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.Wind.height_push : ∀ (c : ℝ) (a b z : GP135.Plane) (t : ℝ),
  GP.Wind.height c a b (z + t • GP.Wind.vertical c) = GP.Wind.height c a b z + t
'GP.Wind.height_push' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.Wind.height_affine : ∀ (c : ℝ) (a b p q : GP135.Plane) (t : ℝ),
  GP.Wind.height c a b ((AffineMap.lineMap p q) t) = (1 - t) * GP.Wind.height c a b p + t * GP.Wind.height c a b q
'GP.Wind.height_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.par_endpoint_a : ∀ {c : ℝ} {a z : GP135.Plane},
  (GP.Wind.X c) z = (GP.Wind.X c) a → ∀ (b : GP135.Plane), GP.Wind.par c a b z = 0
'GP.Wind.par_endpoint_a' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.par_endpoint_b : ∀ {c : ℝ} {a b z : GP135.Plane},
  (GP.Wind.X c) a ≠ (GP.Wind.X c) b → (GP.Wind.X c) z = (GP.Wind.X c) b → GP.Wind.par c a b z = 1
'GP.Wind.par_endpoint_b' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.par_interior_x : ∀ {c : ℝ} {a b z : GP135.Plane},
  (GP.Wind.X c) a ≠ (GP.Wind.X c) b →
    GP.Wind.par c a b z ∈ Set.Ioo 0 1 →
      (GP.Wind.X c) a < (GP.Wind.X c) z ∧ (GP.Wind.X c) z < (GP.Wind.X c) b ∨
        (GP.Wind.X c) b < (GP.Wind.X c) z ∧ (GP.Wind.X c) z < (GP.Wind.X c) a
'GP.Wind.par_interior_x' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.par_exterior_x : ∀ {c : ℝ} {a b z : GP135.Plane},
  (GP.Wind.X c) a ≠ (GP.Wind.X c) b →
    GP.Wind.par c a b z ∉ Set.Icc 0 1 →
      (GP.Wind.X c) z < (GP.Wind.X c) a ∧ (GP.Wind.X c) z < (GP.Wind.X c) b ∨
        (GP.Wind.X c) a < (GP.Wind.X c) z ∧ (GP.Wind.X c) b < (GP.Wind.X c) z
'GP.Wind.par_exterior_x' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.cut_const : ∀ {c : ℝ} {a z : GP135.Plane},
  (GP.Wind.X c) z ≠ (GP.Wind.X c) a → ∀ᶠ (w : GP135.Plane) in nhds z, GP.Wind.cut c a w = GP.Wind.cut c a z
'GP.Wind.cut_const' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.above_const : ∀ {c : ℝ} {a b z : GP135.Plane},
  GP.Wind.height c a b z ≠ 0 → ∀ᶠ (w : GP135.Plane) in nhds z, GP.Wind.above c a b w = GP.Wind.above c a b z
'GP.Wind.above_const' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.corrected_term_const : ∀ {c : ℝ} {a z : GP135.Plane} (r : ℝ),
  ((GP.Wind.X c) z = (GP.Wind.X c) a → r = if GP.Wind.Y a < GP.Wind.Y z then 1 else 0) →
    ∀ᶠ (w : GP135.Plane) in nhds z,
      r * GP.Wind.cut c a w - GP.Wind.correct c z a w = r * GP.Wind.cut c a z - GP.Wind.correct c z a z
'GP.Wind.corrected_term_const' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.adjusted_const : ∀ {c : ℝ} {a b z : GP135.Plane},
  (GP.Wind.X c) a ≠ (GP.Wind.X c) b →
    ¬GP.Wind.Joins a b z → ∀ᶠ (w : GP135.Plane) in nhds z, GP.Wind.adjusted c z a b w = GP.Wind.adjusted c z a b z
'GP.Wind.adjusted_const' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.step_ne : ∀ {c : ℝ} {a b z : GP135.Plane},
  (GP.Wind.X c) a ≠ (GP.Wind.X c) b → GP.Wind.par c a b z ∈ Set.Ioo 0 1 → GP.Wind.cut c a z - GP.Wind.cut c b z ≠ 0
'GP.Wind.step_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.crosses_ne : ∀ {c : ℝ} {a b z : GP135.Plane},
  (GP.Wind.X c) a ≠ (GP.Wind.X c) b →
    GP.Wind.par c a b z ∈ Set.Ioo 0 1 →
      ∀ {u v : GP135.Plane},
        (GP.Wind.X c) u = (GP.Wind.X c) z →
          0 < GP.Wind.height c a b u → GP.Wind.height c a b v < 0 → GP.Wind.crosses c a b u ≠ GP.Wind.crosses c a b v
'GP.Wind.crosses_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.Wind.adjusted_jump : ∀ {c : ℝ} {a b z : GP135.Plane},
  (GP.Wind.X c) a ≠ (GP.Wind.X c) b →
    GP.Wind.par c a b z ∈ Set.Ioo 0 1 →
      ∀ {u v : GP135.Plane},
        (GP.Wind.X c) u = (GP.Wind.X c) z →
          (GP.Wind.X c) v = (GP.Wind.X c) z →
            0 < GP.Wind.height c a b u →
              GP.Wind.height c a b v < 0 → GP.Wind.adjusted c z a b u ≠ GP.Wind.adjusted c z a b v
'GP.Wind.adjusted_jump' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP.finite_superset : ∀ {X Y : Finset (EuclideanSpace ℝ (Fin 2))}, X.Nonempty → X ⊆ Y → √3 / 2 * GP.M X ≤ GP.M Y
'GP.finite_superset' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.gilbert_pollak : ∀ (X : Finset (EuclideanSpace ℝ (Fin 2))), 2 ≤ X.card → GP.S X ≥ √3 / 2 * GP.M X
'GP.gilbert_pollak' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.plane_distance : ∀ (x y : EuclideanSpace ℝ (Fin 2)), dist x y = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)
'GP.plane_distance' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.standard_candidates : ∀ (X : Finset (EuclideanSpace ℝ (Fin 2))),
  X.Nonempty → {m | ∃ Y, X ⊆ Y ∧ IsLeast {r | ∃ G, G.IsTree ∧ GP.Standard.length G = r} m} = GP.candidates X
'GP.standard_candidates' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.gilbert_pollak_standard : ∀ (X : Finset (EuclideanSpace ℝ (Fin 2))),
  2 ≤ X.card →
    sInf {m | ∃ Y, X ⊆ Y ∧ IsLeast {r | ∃ G, G.IsTree ∧ GP.Standard.length G = r} m} ≥
      √3 / 2 * sInf {r | ∃ G, G.IsTree ∧ GP.Standard.length G = r}
'GP.gilbert_pollak_standard' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.gilbert_pollak_library : OrdinaryGilbertPollak
'GP.gilbert_pollak_library' depends on axioms: [propext, Classical.choice, Quot.sound]
GP135.q_pos : 0 < GP135.q
'GP135.q_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
GP135.triangle_exists : Nonempty GP135.Tri
'GP135.triangle_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP135.side_inside : ∀ {b : GP135.Tri} {x : GP135.Plane}, GP135.OnSide b x → GP135.Inside b x
'GP135.side_inside' depends on axioms: [propext, Classical.choice, Quot.sound]
GP135.onSide_of_zero : ∀ (b : GP135.Tri) (w : Fin 3 → ℝ),
  (∀ (i : Fin 3), 0 ≤ w i) → ∑ i, w i = 1 → (∃ i, w i = 0) → GP135.OnSide b (∑ i, w i • b i)
'GP135.onSide_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
GP135.normalize_side : ∀ (b : GP135.Tri) (u : Fin 3 → ℝ) (s : ℝ),
  0 < s → (∀ (i : Fin 3), 0 ≤ u i) → ∑ i, u i = s → (∃ i, u i = 0) → ∃ P, GP135.OnSide b P ∧ s • P = ∑ i, u i • b i
'GP135.normalize_side' depends on axioms: [propext, Classical.choice, Quot.sound]
GP135.parallel_chord : ∀ (b : GP135.Tri) (x y : GP135.Plane),
  x ≠ y → ∃ P Q, GP135.OnSide b P ∧ GP135.OnSide b Q ∧ ∃ s, 0 < s ∧ x - y = s • (P - Q)
'GP135.parallel_chord' depends on axioms: [propext, Classical.choice, Quot.sound]
GP135.affine_chord : ∀ (b : GP135.Tri) (f : GP135.Plane →ᵃ[ℝ] ℝ),
  (∀ (P Q : GP135.Plane), GP135.OnSide b P → GP135.OnSide b Q → GP135.q * |f P - f Q| ≤ dist P Q) →
    ∀ (x y : GP135.Plane), GP135.q * |f x - f y| ≤ dist x y
'GP135.affine_chord' depends on axioms: [propext, Classical.choice, Quot.sound]
GP135.extend_apply : ∀ (b : GP135.Tri) (a : Fin 3 → ℝ) (x : GP135.Plane),
  (GP135.extend b a) x = ∑ i, (AffineBasis.coord b i) x * a i
'GP135.extend_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
GP135.extend_vertex : ∀ (b : GP135.Tri) (a : Fin 3 → ℝ) (i : Fin 3), (GP135.extend b a) (b i) = a i
'GP135.extend_vertex' depends on axioms: [propext, Classical.choice, Quot.sound]
GP135.extend_edge : ∀ (b : GP135.Tri) (a : Fin 3 → ℝ) (i j : Fin 3) (t : ℝ),
  (GP135.extend b a) (GP135.edge b i j t) = GP135.interp a i j t
'GP135.extend_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP135.interior_chord : ∀ {b : GP135.Tri} {a : Fin 3 → ℝ},
  GP135.BoundaryChord b a → ∀ (x y : GP135.Plane), GP135.q * |(GP135.extend b a) x - (GP135.extend b a) y| ≤ dist x y
'GP135.interior_chord' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP135.Rules.biUnion : ∀ {L : Type u_1} [inst : Fintype L] [inst_1 : DecidableEq L] {H : ℝ} {p : Finset L → ℝ},
  GP135.Rules H p →
    ∀ {ι : Type u_2} (s : Finset ι) (A : ι → Finset L),
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (A i) (A j)) → ∑ i ∈ s, p (A i) ≤ p (s.biUnion A)
'GP135.Rules.biUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP135.extend_rules : ∀ {L : Type u_1} [inst : Fintype L] [inst_1 : DecidableEq L] {b : GP135.Tri}
  {a : GP135.DataAtVertices L} {H : ℝ},
  (∀ (i : Fin 3), GP135.Rules H fun A => a A i) →
    ∀ {x : GP135.Plane}, GP135.Inside b x → GP135.Rules H fun A => GP135.potential b a A x
'GP135.extend_rules' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP135.extend_biUnion : ∀ {L : Type u_1} [inst : Fintype L] [inst_1 : DecidableEq L] {b : GP135.Tri}
  {a : GP135.DataAtVertices L} {H : ℝ},
  (∀ (i : Fin 3), GP135.Rules H fun A => a A i) →
    ∀ {x : GP135.Plane},
      GP135.Inside b x →
        ∀ {ι : Type u_2} [inst : Fintype ι] (A : ι → Finset L),
          (Pairwise fun i j => Disjoint (A i) (A j)) →
            ∑ i, GP135.potential b a (A i) x ≤ GP135.potential b a (Finset.univ.biUnion A) x
'GP135.extend_biUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP135.Tree.occurrences_labels : ∀ {L : Type u_1} [inst : DecidableEq L] (t : GP135.Tree L),
  t.Separated → ∀ (l : L), GP135.Tree.occurrences l t = if l ∈ t.labels then 1 else 0
'GP135.Tree.occurrences_labels' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP135.Tree.exactly_once : ∀ {L : Type u_1} [inst : Fintype L] [inst_1 : DecidableEq L] (t : GP135.Tree L),
  t.Partition → ∀ (l : L), GP135.Tree.occurrences l t = 1
'GP135.Tree.exactly_once' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP135.Tree.point_inside : ∀ {L : Type u_1} {b : GP135.Tri} {t : GP135.Tree L},
  GP135.Tree.Placed b t → GP135.Inside b t.point
'GP135.Tree.point_inside' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP135.Tree.edge_balance : ∀ {L : Type u_1} [inst : DecidableEq L] (p : GP135.Pot L) (t : GP135.Tree L),
  t.length / GP135.q - GP135.Tree.edgeSum (GP135.Tree.gain p) t = GP135.Tree.edgeSum (GP135.Tree.delta p) t
'GP135.Tree.edge_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP135.Tree.node_balance : ∀ {L : Type u_1} [inst : DecidableEq L] (p : GP135.Pot L) (t : GP135.Tree L),
  GP135.Tree.edgeSum (GP135.Tree.gain p) t - (GP135.Tree.leafSum p t - p t.labels t.point) = GP135.Tree.nodeSum p t
'GP135.Tree.node_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP135.Tree.delta_nonneg : ∀ {L : Type u_1} [inst : DecidableEq L] {b : GP135.Tri} {a : GP135.DataAtVertices L},
  (∀ (A : Finset L), GP135.BoundaryChord b (a A)) →
    ∀ (x : GP135.Plane) (u : GP135.Tree L), 0 ≤ GP135.Tree.delta (GP135.potential b a) x u
'GP135.Tree.delta_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP135.Tree.edgeSum_nonneg : ∀ {L : Type u_1} [inst : DecidableEq L] {b : GP135.Tri} {a : GP135.DataAtVertices L},
  (∀ (A : Finset L), GP135.BoundaryChord b (a A)) →
    ∀ (t : GP135.Tree L), 0 ≤ GP135.Tree.edgeSum (GP135.Tree.delta (GP135.potential b a)) t
'GP135.Tree.edgeSum_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP135.Tree.Delta_nonneg : ∀ {L : Type u_1} [inst : DecidableEq L] [inst_1 : Fintype L] {b : GP135.Tri}
  {a : GP135.DataAtVertices L} {H : ℝ},
  (∀ (i : Fin 3), GP135.Rules H fun A => a A i) →
    ∀ {n : ℕ} {x : GP135.Plane},
      GP135.Inside b x →
        ∀ (c : Fin (n + 1) → GP135.Tree L),
          (Pairwise fun i j => Disjoint (c i).labels (c j).labels) → 0 ≤ GP135.Tree.Delta (GP135.potential b a) x c
'GP135.Tree.Delta_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP135.Tree.nodeSum_nonneg : ∀ {L : Type u_1} [inst : DecidableEq L] [inst_1 : Fintype L] {b : GP135.Tri}
  {a : GP135.DataAtVertices L} {H : ℝ},
  (∀ (i : Fin 3), GP135.Rules H fun A => a A i) →
    ∀ (t : GP135.Tree L), t.Separated → GP135.Tree.Placed b t → 0 ≤ GP135.Tree.nodeSum (GP135.potential b a) t
'GP135.Tree.nodeSum_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP135.Tree.section5 : ∀ {L : Type u_1} [inst : DecidableEq L] [inst_1 : Fintype L] {b : GP135.Tri}
  {a : GP135.DataAtVertices L} {H : ℝ},
  (∀ (i : Fin 3), GP135.Rules H fun A => a A i) →
    (∀ (A : Finset L), GP135.BoundaryChord b (a A)) →
      ∀ (t : GP135.Tree L),
        t.Partition →
          GP135.Tree.Placed b t →
            let p := GP135.potential b a;
            t.length / GP135.q - GP135.Tree.R H p t =
                GP135.Tree.edgeSum (GP135.Tree.delta p) t + GP135.Tree.nodeSum p t ∧
              0 ≤ GP135.Tree.edgeSum (GP135.Tree.delta p) t ∧
                0 ≤ GP135.Tree.nodeSum p t ∧ 0 ≤ t.length / GP135.q - GP135.Tree.R H p t
'GP135.Tree.section5' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP135.Tree.contact_bound : ∀ {L : Type u_1} [inst : DecidableEq L] [inst_1 : Fintype L] {b : GP135.Tri}
  {a : GP135.DataAtVertices L} {H : ℝ},
  (∀ (i : Fin 3), GP135.Rules H fun A => a A i) →
    (∀ (A : Finset L), GP135.BoundaryChord b (a A)) →
      ∀ (t : GP135.Tree L),
        t.Partition → GP135.Tree.Placed b t → GP135.q * (H + GP135.Tree.leafSum (GP135.potential b a) t) ≤ t.length
'GP135.Tree.contact_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP135.Tree.leaf_interpolation : ∀ {L : Type u_1} {b : GP135.Tri} {a : GP135.DataAtVertices L} (g : GP135.Pot L),
  (∀ (A : Finset L) (i j : Fin 3), i ≠ j → ∀ t ∈ Set.Icc 0 1, g A (GP135.edge b i j t) = GP135.interp (a A) i j t) →
    ∀ (t : GP135.Tree L), GP135.Tree.Placed b t → GP135.Tree.leafSum g t = GP135.Tree.leafSum (GP135.potential b a) t
'GP135.Tree.leaf_interpolation' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP135.Tree.section5_boundary : ∀ {L : Type u_1} [inst : DecidableEq L] [inst_1 : Fintype L] {b : GP135.Tri}
  {a : GP135.DataAtVertices L} {H : ℝ},
  (∀ (i : Fin 3), GP135.Rules H fun A => a A i) →
    (∀ (A : Finset L), GP135.BoundaryChord b (a A)) →
      ∀ (g : GP135.Pot L),
        (∀ (A : Finset L) (i j : Fin 3),
            i ≠ j → ∀ t ∈ Set.Icc 0 1, g A (GP135.edge b i j t) = GP135.interp (a A) i j t) →
          ∀ (t : GP135.Tree L),
            t.Partition →
              GP135.Tree.Placed b t →
                let p := GP135.potential b a;
                t.length / GP135.q - GP135.Tree.R H g t =
                    GP135.Tree.edgeSum (GP135.Tree.delta p) t + GP135.Tree.nodeSum p t ∧
                  0 ≤ GP135.Tree.edgeSum (GP135.Tree.delta p) t + GP135.Tree.nodeSum p t ∧
                    GP135.Tree.R H g t ≤ GP135.Tree.edgeSum (GP135.Tree.gain p) t ∧
                      GP135.Tree.edgeSum (GP135.Tree.gain p) t ≤ t.length / GP135.q ∧
                        GP135.q * GP135.Tree.R H g t ≤ t.length
'GP135.Tree.section5_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
GP135.Witness.center_coord : ∀ (b : GP135.Tri) (i : Fin 3), (AffineBasis.coord b i) (GP135.Witness.center b) = 1 / 3
'GP135.Witness.center_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
GP135.Witness.vertex_side : ∀ (b : GP135.Tri) (i : Fin 3), GP135.OnSide b (b i)
'GP135.Witness.vertex_side' depends on axioms: [propext, Classical.choice, Quot.sound]
GP135.Witness.star_valid : ∀ (b : GP135.Tri),
  (GP135.Witness.star b).Partition ∧ GP135.Tree.Placed b (GP135.Witness.star b)
'GP135.Witness.star_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
GP135.Witness.K_bound : ∀ (b : GP135.Tri) (k : Fin 2) (i : Fin 3), |b i k| ≤ GP135.Witness.K b k
'GP135.Witness.K_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
@GP135.Witness.atom_union : ∀ {A B : Finset (Fin 3)},
  Disjoint A B → ∀ (i : Fin 3) (r : ℝ), ((if i ∈ A then r else 0) + if i ∈ B then r else 0) = if i ∈ A ∪ B then r else 0
'GP135.Witness.atom_union' depends on axioms: [propext, Classical.choice, Quot.sound]
GP135.Witness.test_rules : ∀ (b : GP135.Tri) (k : Fin 2) (i j l : Fin 3),
  GP135.Rules (2 * GP135.Witness.K b k) fun A => GP135.Witness.test b k i j A l
'GP135.Witness.test_rules' depends on axioms: [propext, Classical.choice, Quot.sound]
GP135.Witness.q_le_one : GP135.q ≤ 1
'GP135.Witness.q_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
GP135.Witness.test_chord : ∀ (b : GP135.Tri) (k : Fin 2) (i j : Fin 3) (A : Finset (Fin 3)),
  GP135.BoundaryChord b (GP135.Witness.test b k i j A)
'GP135.Witness.test_chord' depends on axioms: [propext, Classical.choice, Quot.sound]
GP135.Witness.star_R : ∀ (b : GP135.Tri) (k : Fin 2) (i j : Fin 3),
  GP135.Tree.R (2 * GP135.Witness.K b k) (GP135.potential b (GP135.Witness.test b k i j)) (GP135.Witness.star b) =
    b i k - b j k
'GP135.Witness.star_R' depends on axioms: [propext, Classical.choice, Quot.sound]
GP135.Witness.nonvacuous : ∀ (b : GP135.Tri),
  ∃ H a,
    0 < H ∧
      (∀ (i : Fin 3), GP135.Rules H fun A => a A i) ∧
        (∀ (A : Finset (Fin 3)), GP135.BoundaryChord b (a A)) ∧
          (GP135.Witness.star b).Partition ∧
            GP135.Tree.Placed b (GP135.Witness.star b) ∧ 0 < GP135.Tree.R H (GP135.potential b a) (GP135.Witness.star b)
'GP135.Witness.nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]

end=2026-12-13T05:40:46Z
exit_code=0
```

### `tables/axioms.tsv`

```text
file	line	visibility	kernel_name	in_main	axioms
GP/Attach.lean	10	public	GP.GTree.reindex	0	Classical.choice, Quot.sound, propext
GP/Attach.lean	28	public	GP.add_markers	0	Classical.choice, Quot.sound, propext
GP/Attach.lean	63	public	GP.mark_tree	0	Classical.choice, Quot.sound, propext
GP/Avoid.lean	17	public	GP.Trial.Valid.retarget	1	Classical.choice, Quot.sound, propext
GP/Avoid.lean	34	public	GP.Trial.Valid.retarget_R	1	Classical.choice, Quot.sound, propext
GP/Avoid.lean	52	public	GP.Trial.retarget_T	1	Classical.choice, Quot.sound, propext
GP/Avoid.lean	69	public	GP.Trial.Best.avoid_terminal	1	Classical.choice, Quot.sound, propext
GP/Avoid.lean	86	public	GP.Trial.Best.avoid_open	1	Classical.choice, Quot.sound, propext
GP/Base.lean	16	public	GP.Ultra.nonneg	1	Classical.choice, Quot.sound, propext
GP/Base.lean	68	public	GP.Pin.vertex_pt	1	Classical.choice, Quot.sound, propext
GP/Base.lean	70	public	GP.Pin.vertex_cost	1	Classical.choice, Quot.sound, propext
GP/Base.lean	72	public	GP.Pin.vertex_valid	1	Classical.choice, Quot.sound, propext
GP/Center.lean	24	public	GP.Trial.endsA	1	Classical.choice, Quot.sound, propext
GP/Center.lean	28	public	GP.Trial.endsB	1	Classical.choice, Quot.sound, propext
GP/Center.lean	31	public	GP.Trial.Valid.used_sub	1	Classical.choice, Quot.sound, propext
GP/Center.lean	39	public	GP.Trial.Valid.le_total	1	Classical.choice, Quot.sound, propext
GP/Center.lean	46	public	GP.Trial.Valid.node_bound	1	Classical.choice, Quot.sound, propext
GP/Center.lean	50	public	GP.Trial.Valid.end_bound	1	Classical.choice, Quot.sound, propext
GP/Center.lean	76	public	GP.Trial.Valid.shifted_box	1	Classical.choice, Quot.sound, propext
GP/Center.lean	115	public	GP.Trial.Valid.record_mark	1	Classical.choice, Quot.sound, propext
GP/Center.lean	121	public	GP.Trial.Valid.record_node	1	Classical.choice, Quot.sound, propext
GP/Center.lean	125	public	GP.Trial.Valid.record_end	1	Classical.choice, Quot.sound, propext
GP/Center.lean	129	public	GP.Trial.Valid.record_valid	1	Classical.choice, Quot.sound, propext
GP/Center.lean	158	public	GP.Trial.Valid.record_score	1	Classical.choice, Quot.sound, propext
GP/Center.lean	184	public	GP.Trial.Valid.scores_of_small	1	Classical.choice, Quot.sound, propext
GP/Chord.lean	13	public	GP.pin_cost_unique	1	Classical.choice, Quot.sound, propext
GP/Chord.lean	27	public	GP.graphPot_pin	1	Classical.choice, Quot.sound, propext
GP/Chord.lean	34	public	GP.graphPot_vertex	0	Classical.choice, Quot.sound, propext
GP/Chord.lean	38	public	GP.graphPot_chord	0	Classical.choice, Quot.sound, propext
GP/Chord.lean	46	public	GP.graphPot_edge	1	Classical.choice, Quot.sound, propext
GP/Chord.lean	58	public	GP.triangle_chord	1	Classical.choice, Quot.sound, propext
GP/Chord.lean	72	public	GP.triangle_contact	1	Classical.choice, Quot.sound, propext
GP/ChordCore.lean	12	private	_private.GP.ChordCore.0.GP.parallel_direction	1	Classical.choice, Quot.sound, propext
GP/ChordCore.lean	35	private	_private.GP.ChordCore.0.GP.first_hit	1	Classical.choice, Quot.sound, propext
GP/ChordCore.lean	55	private	_private.GP.ChordCore.0.GP.hit_square	1	Classical.choice, Quot.sound, propext
GP/ChordCore.lean	94	private	_private.GP.ChordCore.0.GP.interp_abs	1	Classical.choice, Quot.sound, propext
GP/ChordCore.lean	107	public	GP.Pin.Valid.as_vertex	1	Classical.choice, Quot.sound, propext
GP/ChordCore.lean	120	private	_private.GP.ChordCore.0.GP.endpoint_left	1	Classical.choice, Quot.sound, propext
GP/ChordCore.lean	127	private	_private.GP.ChordCore.0.GP.endpoint_either	1	Classical.choice, Quot.sound, propext
GP/ChordCore.lean	142	private	_private.GP.ChordCore.0.GP.shifted_pt	1	Classical.choice, Quot.sound, propext
GP/ChordCore.lean	147	private	_private.GP.ChordCore.0.GP.shifted_cost	1	Classical.choice, Quot.sound, propext
GP/ChordCore.lean	152	private	_private.GP.ChordCore.0.GP.ray_estimate	1	Classical.choice, Quot.sound, propext
GP/ChordCore.lean	179	public	GP.chord	1	Classical.choice, Quot.sound, propext
GP/ChordVertex.lean	10	private	_private.GP.ChordVertex.0.GP.interp_sq	1	Classical.choice, Quot.sound, propext
GP/ChordVertex.lean	22	private	_private.GP.ChordVertex.0.GP.vertex_sq	1	Classical.choice, Quot.sound, propext
GP/ChordVertex.lean	49	public	GP.q_sq	1	Classical.choice, Quot.sound, propext
GP/ChordVertex.lean	56	private	_private.GP.ChordVertex.0.GP.vertex_chord_sorted	1	Classical.choice, Quot.sound, propext
GP/ChordVertex.lean	71	public	GP.vertex_chord	1	Classical.choice, Quot.sound, propext
GP/Contact.lean	10	public	GP.geometric_contact	0	Classical.choice, Quot.sound, propext
GP/Cut.lean	18	public	GP.Trial.Best.piece_bound	1	Classical.choice, Quot.sound, propext
GP/Cut.lean	32	public	GP.Trial.Best.limb_bound	1	Classical.choice, Quot.sound, propext
GP/Cut.lean	49	public	GP.Trial.Valid.payable_biUnion	1	Classical.choice, Quot.sound, propext
GP/Cut.lean	61	public	GP.Trial.Best.no_branch_contact	1	Classical.choice, Quot.sound, propext
GP/Cut.lean	84	public	GP.Trial.Best.leaves	1	Classical.choice, Quot.sound, propext
GP/Cut.lean	97	public	GP.Trial.Best.avoid_inner	1	Classical.choice, Quot.sound, propext
GP/Cut.lean	105	public	GP.Trial.Valid.payable_two	1	Classical.choice, Quot.sound, propext
GP/Cut.lean	127	public	GP.Trial.Best.avoid_between	1	Classical.choice, Quot.sound, propext
GP/CutBranches.lean	15	public	GP.Cut.marks_sub	1	Classical.choice, Quot.sound, propext
GP/CutBranches.lean	18	public	GP.Cut.marks_disjoint	1	Classical.choice, Quot.sound, propext
GP/CutBranches.lean	22	public	GP.Cut.marks_cover	1	Classical.choice, Quot.sound, propext
GP/CutBranches.lean	26	public	GP.Cut.marks_card	1	Classical.choice, Quot.sound, propext
GP/CutBranches.lean	30	public	GP.Cut.fan_sides	1	Classical.choice, Quot.sound, propext
GP/CutBranches.lean	43	public	GP.Cut.fan_limbs	1	Classical.choice, Quot.sound, propext
GP/CutBranches.lean	54	public	GP.Cut.fan_marks	1	Classical.choice, Quot.sound, propext
GP/CutBranches.lean	59	public	GP.Cut.disjoint_limbs	1	Classical.choice, Quot.sound, propext
GP/CutBranches.lean	64	public	GP.Cut.disjoint_marks	1	Classical.choice, Quot.sound, propext
GP/CutBranches.lean	69	public	GP.Cut.fan_total	1	Classical.choice, Quot.sound, propext
GP/CutBranches.lean	74	public	GP.Cut.fan_sum	0	Classical.choice, Quot.sound, propext
GP/CutBranches.lean	79	public	GP.Cut.child_marks	1	Classical.choice, Quot.sound, propext
GP/CutBranches.lean	100	public	GP.Cut.child_limbs	1	Classical.choice, Quot.sound, propext
GP/CutBranches.lean	119	public	GP.Cut.marks_nonempty	1	Classical.choice, Quot.sound, propext
GP/CutBranches.lean	139	public	GP.Cut.marks_two	1	Classical.choice, Quot.sound, propext
GP/CutFees.lean	19	public	GP.Trial.Valid.group_disjoint	1	Classical.choice, Quot.sound, propext
GP/CutFees.lean	27	public	GP.Trial.Valid.complement	1	Classical.choice, Quot.sound, propext
GP/CutFees.lean	40	public	GP.Trial.Valid.missing	1	Classical.choice, Quot.sound, propext
GP/CutFees.lean	58	public	GP.Trial.Valid.piece	1	Classical.choice, Quot.sound, propext
GP/CutFees.lean	109	public	GP.Trial.piece_k	1	Classical.choice, Quot.sound, propext
GP/CutFees.lean	113	public	GP.Trial.piece_R	1	Classical.choice, Quot.sound, propext
GP/CutFees.lean	131	public	GP.Trial.Valid.merge_le	1	Classical.choice, Quot.sound, propext
GP/CutFees.lean	151	public	GP.Trial.Best.marks_inj	1	Classical.choice, Quot.sound, propext
GP/CutGraph.lean	27	public	GP.Cut.rod_cases	1	Quot.sound, propext
GP/CutGraph.lean	32	public	GP.Cut.rod_mem	1	Quot.sound, propext
GP/CutGraph.lean	38	public	GP.Cut.rod_swap	1	Classical.choice, Quot.sound, propext
GP/CutGraph.lean	44	public	GP.Cut.adj_ne	1	Classical.choice, Quot.sound, propext
GP/CutGraph.lean	49	public	GP.Cut.sep	1	Classical.choice, Quot.sound, propext
GP/CutGraph.lean	55	public	GP.Cut.mem_side	1	Classical.choice, Quot.sound, propext
GP/CutGraph.lean	60	public	GP.Cut.side_subset	1	Classical.choice, Quot.sound, propext
GP/CutGraph.lean	65	public	GP.Cut.side_self	1	Classical.choice, Quot.sound, propext
GP/CutGraph.lean	68	public	GP.Cut.side_excl	1	Classical.choice, Quot.sound, propext
GP/CutGraph.lean	71	public	GP.Cut.side_other	1	Classical.choice, Quot.sound, propext
GP/CutGraph.lean	80	public	GP.Cut.side_step	1	Classical.choice, Quot.sound, propext
GP/CutGraph.lean	95	public	GP.Cut.side_disjoint	1	Classical.choice, Quot.sound, propext
GP/CutGraph.lean	104	public	GP.Cut.side_cover	1	Classical.choice, Quot.sound, propext
GP/CutGraph.lean	119	public	GP.Cut.mem_side_opp	1	Classical.choice, Quot.sound, propext
GP/CutGraph.lean	126	public	GP.Cut.sibling_disjoint	1	Classical.choice, Quot.sound, propext
GP/CutGraph.lean	149	public	GP.Cut.side_strict	1	Classical.choice, Quot.sound, propext
GP/CutGraph.lean	157	public	GP.Cut.neighbor_of_side	0	Classical.choice, Quot.sound, propext
GP/CutGraph.lean	161	public	GP.Cut.side_exists	1	Classical.choice, Quot.sound, propext
GP/CutGraph.lean	174	public	GP.Cut.mem_limb	1	Classical.choice, Quot.sound, propext
GP/CutGraph.lean	178	public	GP.Cut.limb_subset	1	Classical.choice, Quot.sound, propext
GP/CutGraph.lean	181	public	GP.Cut.rod_limb	1	Classical.choice, Quot.sound, propext
GP/CutGraph.lean	187	public	GP.Cut.limb_ends_aux	1	Classical.choice, Quot.sound, propext
GP/CutGraph.lean	195	public	GP.Cut.limb_ends	1	Classical.choice, Quot.sound, propext
GP/CutGraph.lean	202	public	GP.Cut.limb_link	1	Classical.choice, Quot.sound, propext
GP/CutGraph.lean	225	public	GP.Cut.limb_disjoint	1	Classical.choice, Quot.sound, propext
GP/CutGraph.lean	242	public	GP.Cut.limb_exists	1	Classical.choice, Quot.sound, propext
GP/CutGraph.lean	253	public	GP.Cut.mem_strip	1	Classical.choice, Quot.sound, propext
GP/CutGraph.lean	271	public	GP.Cut.limb_union_strip	1	Classical.choice, Quot.sound, propext
GP/CutGraph.lean	283	public	GP.Cut.limb_disjoint_strip	1	Classical.choice, Quot.sound, propext
GP/CutGraph.lean	293	public	GP.Cut.rod_dist	1	Classical.choice, Quot.sound, propext
GP/CutGraph.lean	298	public	GP.Cut.limb_total	1	Classical.choice, Quot.sound, propext
GP/CutGraph.lean	304	public	GP.Cut.limb_total_update	1	Classical.choice, Quot.sound, propext
GP/CutGraph.lean	316	public	GP.Cut.split_total	1	Classical.choice, Quot.sound, propext
GP/CutTree.lean	15	private	_private.GP.CutTree.0.GP.Trial.reindex_sum	1	Classical.choice, Quot.sound, propext
GP/CutTree.lean	26	public	GP.Trial.Valid.join	1	Classical.choice, Quot.sound, propext
GP/CutTree.lean	71	public	GP.Trial.Valid.as_subtree	1	Classical.choice, Quot.sound, propext
GP/CutTree.lean	112	public	GP.Trial.Valid.as_tree	1	Classical.choice, Quot.sound, propext
GP/Faces.lean	21	public	GP.Wind.outside_off	1	Classical.choice, Quot.sound, propext
GP/Faces.lean	32	public	GP.Wind.far_abscissa	1	Classical.choice, Quot.sound, propext
GP/Faces.lean	59	public	GP.Wind.Chart.outer_tag	1	Classical.choice, Quot.sound, propext
GP/Faces.lean	89	public	GP.Drawing.face_bound	1	Classical.choice, Quot.sound, propext
GP/Faces.lean	102	public	GP.Drawing.two_face_bound	1	Classical.choice, Quot.sound, propext
GP/Faces.lean	121	public	GP.Drawing.exterior_bound	1	Classical.choice, Quot.sound, propext
GP/FacesCount.lean	17	public	GP.Wind.two_ends	1	Classical.choice, Quot.sound, propext
GP/FacesCount.lean	39	public	GP.Wind.Chart.significant_iff	1	Classical.choice, Quot.sound, propext
GP/FacesCount.lean	46	public	GP.Wind.Chart.total_degree	1	Classical.choice, Quot.sound, propext
GP/FacesCount.lean	53	public	GP.Wind.Chart.incidence	1	Classical.choice, Quot.sound, propext
GP/FacesCount.lean	68	public	GP.Wind.Chart.incidence_count	1	Classical.choice, Quot.sound, propext
GP/FacesCount.lean	76	public	GP.Wind.Chart.degree_of_closure	1	Classical.choice, Quot.sound, propext
GP/FacesCount.lean	90	public	GP.Wind.Chart.other_side	1	Classical.choice, Quot.sound, propext
GP/FacesCount.lean	108	public	GP.Wind.Chart.active_significant	1	Classical.choice, Quot.sound, propext
GP/FacesLocal.lean	17	public	GP.Wind.segment_constant	1	Classical.choice, Quot.sound, propext
GP/FacesLocal.lean	28	public	GP.Wind.near_segment	1	Classical.choice, Quot.sound, propext
GP/FacesLocal.lean	37	public	GP.Wind.near_drawing	1	Classical.choice, Quot.sound, propext
GP/FacesLocal.lean	59	public	GP.Wind.Chart.hgt_zero	1	Classical.choice, Quot.sound, propext
GP/FacesLocal.lean	62	public	GP.Wind.Chart.near_interior	1	Classical.choice, Quot.sound, propext
GP/FacesLocal.lean	83	public	GP.Wind.Chart.adjacent_exists	1	Classical.choice, Quot.sound, propext
GP/FacesLocal.lean	121	public	GP.Wind.Chart.adjacent_unique	1	Classical.choice, Quot.sound, propext
GP/FacesLocal.lean	127	public	GP.Wind.Chart.adjacent_all	1	Classical.choice, Quot.sound, propext
GP/FacesLocal.lean	152	public	GP.Wind.Chart.adjacent	1	Classical.choice, Quot.sound, propext
GP/FacesLocal.lean	158	public	GP.Wind.Chart.side_true	0	Classical.choice, Quot.sound, propext
GP/FacesLocal.lean	159	public	GP.Wind.Chart.side_false	0	Classical.choice, Quot.sound, propext
GP/FacesLocal.lean	161	public	GP.Wind.Chart.jump_zero	1	Classical.choice, Quot.sound, propext
GP/FacesLocal.lean	168	public	GP.Wind.Chart.near_sides	1	Classical.choice, Quot.sound, propext
GP/FacesLocal.lean	176	public	GP.Wind.Chart.side_of_closure	1	Classical.choice, Quot.sound, propext
GP/FacesLocal.lean	185	public	GP.Wind.Chart.closure_side_open	1	Classical.choice, Quot.sound, propext
GP/FacesLocal.lean	197	public	GP.Wind.Chart.closure_side	1	Classical.choice, Quot.sound, propext
GP/FacesLocal.lean	206	public	GP.Wind.Chart.carrier_end	1	Classical.choice, Quot.sound, propext
GP/FacesLocal.lean	212	public	GP.Wind.Chart.common_face	1	Classical.choice, Quot.sound, propext
GP/FacesRank.lean	23	public	GP.Wind.Chart.sample_tag	1	Classical.choice, Quot.sound, propext
GP/FacesRank.lean	47	public	GP.Wind.Chart.measurements_injective	1	Classical.choice, Quot.sound, propext
GP/FacesRank.lean	76	public	GP.Wind.Chart.euler_lower	1	Classical.choice, Quot.sound, propext
GP/FacesRank.lean	87	public	GP.Wind.Chart.count_except	1	Classical.choice, Quot.sound, propext
GP/FacesRank.lean	99	public	GP.Wind.Chart.count_except_two	1	Classical.choice, Quot.sound, propext
GP/FacesRank.lean	114	public	GP.Wind.Chart.one_face	1	Classical.choice, Quot.sound, propext
GP/FacesRank.lean	124	public	GP.Wind.Chart.two_faces	1	Classical.choice, Quot.sound, propext
GP/FacesVertex.lean	22	public	GP.Wind.joins_rev	1	Classical.choice, Quot.sound, propext
GP/FacesVertex.lean	27	public	GP.Wind.ray_near	1	Classical.choice, Quot.sound, propext
GP/FacesVertex.lean	35	public	GP.Wind.ray_star	1	Classical.choice, Quot.sound, propext
GP/FacesVertex.lean	58	public	GP.Wind.slit_constant	1	Classical.choice, Quot.sound, propext
GP/FacesVertex.lean	80	public	GP.Wind.vertex_joins	1	Classical.choice, Quot.sound, propext
GP/FacesVertex.lean	89	public	GP.Wind.near_vertex	1	Classical.choice, Quot.sound, propext
GP/FacesVertex.lean	98	public	GP.Wind.near_outside	1	Classical.choice, Quot.sound, propext
GP/FacesVertex.lean	110	public	GP.Wind.Chart.near_not_face	1	Classical.choice, Quot.sound, propext
GP/FacesVertex.lean	119	public	GP.Wind.Chart.face_locally_constant	1	Classical.choice, Quot.sound, propext
GP/FacesVertex.lean	127	public	GP.Wind.Chart.both_sides	1	Classical.choice, Quot.sound, propext
GP/FacesVertex.lean	170	public	GP.Wind.Chart.two_at	1	Classical.choice, Quot.sound, propext
GP/Fees.lean	24	public	GP.fee.of_disjoint	1	Classical.choice, Quot.sound, propext
GP/Fees.lean	26	public	GP.fee.of_subset	1	Classical.choice, Quot.sound, propext
GP/Fees.lean	31	public	GP.fee.nonneg	1	Classical.choice, Quot.sound, propext
GP/Fees.lean	35	public	GP.fee.le_one	1	Classical.choice, Quot.sound, propext
GP/Fees.lean	39	public	GP.fee.half_le	1	Classical.choice, Quot.sound, propext
GP/Fees.lean	43	public	GP.fee.union_of_disjoint	1	Classical.choice, Quot.sound, propext
GP/Fees.lean	54	public	GP.fee.subadd	1	Classical.choice, Quot.sound, propext
GP/Fees.lean	61	public	GP.fee.compl	1	Classical.choice, Quot.sound, propext
GP/Fees.lean	91	public	GP.Ultra.charge_on_interval	0	Classical.choice, Quot.sound, propext
GP/Fees.lean	95	public	GP.Ultra.charge_of_topLevel_le	0	Classical.choice, Quot.sound, propext
GP/Fees.lean	100	public	GP.Ultra.charge_add_fee	1	Classical.choice, Quot.sound, propext
GP/Fees.lean	104	public	GP.Ultra.charge_nonneg	1	Classical.choice, Quot.sound, propext
GP/Fees.lean	107	public	GP.Ultra.charge_empty	1	Classical.choice, Quot.sound, propext
GP/Fees.lean	109	public	GP.Ultra.charge_singleton	1	Classical.choice, Quot.sound, propext
GP/Fees.lean	119	public	GP.Ultra.sum_ones	1	Classical.choice, Quot.sound, propext
GP/Fees.lean	124	public	GP.Ultra.charge_full	1	Classical.choice, Quot.sound, propext
GP/Fees.lean	130	public	GP.Ultra.charge_compl	1	Classical.choice, Quot.sound, propext
GP/Fees.lean	137	public	GP.Ultra.charge_union	1	Classical.choice, Quot.sound, propext
GP/Fees.lean	142	public	GP.Ultra.p_singleton	1	Classical.choice, Quot.sound, propext
GP/Fees.lean	145	public	GP.Ultra.p_rules	1	Classical.choice, Quot.sound, propext
GP/Fees.lean	160	public	GP.Ultra.p_sub	1	Classical.choice, Quot.sound, propext
GP/Fees.lean	168	public	GP.Ultra.fee_diff_le	1	Classical.choice, Quot.sound, propext
GP/Fees.lean	177	public	GP.Ultra.p_diff	1	Classical.choice, Quot.sound, propext
GP/Fees.lean	182	public	GP.Ultra.exists_fee_ne	1	Classical.choice, Quot.sound, propext
GP/Fees.lean	196	public	GP.Ultra.merged_half	1	Classical.choice, Quot.sound, propext
GP/Fees.lean	213	public	GP.Ultra.p_sharp	1	Classical.choice, Quot.sound, propext
GP/Fees.lean	255	public	GP.Pin.cost_rules	1	Classical.choice, Quot.sound, propext
GP/Fork.lean	23	public	GP.Fork.kept	1	Classical.choice, Quot.sound, propext
GP/Fork.lean	25	public	GP.Fork.ends	1	Classical.choice, Quot.sound, propext
GP/Fork.lean	37	public	GP.Fork.link	1	Classical.choice, Quot.sound, propext
GP/Fork.lean	66	public	GP.Fork.original	1	Classical.choice, Quot.sound, propext
GP/Fork.lean	82	public	GP.Fork.new_length	1	Classical.choice, Quot.sound, propext
GP/Fork.lean	112	public	GP.Trial.Valid.add_node	1	Classical.choice, Quot.sound, propext
GP/Fork.lean	123	public	GP.Trial.Best.pair_min	1	Classical.choice, Quot.sound, propext
GP/Geometric.lean	18	public	GP.mem_rodUnion	0	Classical.choice, Quot.sound, propext
GP/Geometric.lean	22	public	GP.closed_rodUnion	0	Classical.choice, Quot.sound, propext
GP/Geometric.lean	37	public	GP.Geometric.along	0	Classical.choice, Quot.sound, propext
GP/Geometric.lean	48	public	GP.Geometric.chain	0	Classical.choice, Quot.sound, propext
GP/Geometric.lean	80	public	GP.Geometric.segment_tree	0	Classical.choice, Quot.sound, propext
GP/Geometric.lean	96	public	GP.Geometric.constant_color	0	Classical.choice, Quot.sound, propext
GP/Geometric.lean	127	public	GP.Geometric.union_total	0	Classical.choice, Quot.sound, propext
GP/Geometric.lean	141	public	GP.Geometric.samples	0	Classical.choice, Quot.sound, propext
GP/Geometric.lean	177	public	GP.Geometric.merge	0	Classical.choice, Quot.sound, propext
GP/Geometric.lean	203	public	GP.geometric_tree	0	Classical.choice, Quot.sound, propext
GP/GeometricInf.lean	23	public	GP.S_le_geometric	0	Classical.choice, Quot.sound, propext
GP/GeometricInf.lean	29	public	GP.rodUnion_insert	0	Classical.choice, Quot.sound, propext
GP/GeometricInf.lean	43	public	GP.GTree.realize	0	Classical.choice, Quot.sound, propext
GP/GeometricInf.lean	81	public	GP.geometric_of_superset	0	Classical.choice, Quot.sound, propext
GP/GeometricInf.lean	87	public	GP.geometricCandidates_nonempty	0	Classical.choice, Quot.sound, propext
GP/GeometricInf.lean	91	public	GP.geometricCandidates_bddBelow	0	Classical.choice, Quot.sound, propext
GP/GeometricInf.lean	96	public	GP.S_eq_geometric_inf	0	Classical.choice, Quot.sound, propext
GP/Hull.lean	18	public	GP.Drawing.tight_triangle	1	Classical.choice, Quot.sound, propext
GP/HullBoundary.lean	19	public	GP.Hull.convex_region	1	Classical.choice, Quot.sound, propext
GP/HullBoundary.lean	22	public	GP.Hull.closed_region	1	Classical.choice, Quot.sound, propext
GP/HullBoundary.lean	25	public	GP.Hull.mem_region	1	Classical.choice, Quot.sound, propext
GP/HullBoundary.lean	28	public	GP.Hull.InsideAll.interior_nonempty	1	Classical.choice, Quot.sound, propext
GP/HullBoundary.lean	31	public	GP.Hull.support_of_not_interior	1	Classical.choice, Quot.sound, propext
GP/HullBoundary.lean	47	public	GP.Hull.InsideAll.mem_interior	1	Classical.choice, Quot.sound, propext
GP/HullBoundary.lean	55	public	GP.Hull.wall_visible	1	Classical.choice, Quot.sound, propext
GP/HullBoundary.lean	78	public	GP.Hull.lex_convex	1	Classical.choice, Quot.sound, propext
GP/HullBoundary.lean	98	public	GP.Hull.exists_face_le	1	Classical.choice, Quot.sound, propext
GP/HullBoundary.lean	107	public	GP.Hull.boundary_on_drawing	1	Classical.choice, Quot.sound, propext
GP/HullBoundary.lean	143	public	GP.Hull.region_locally_constant	1	Classical.choice, Quot.sound, propext
GP/HullPlaced.lean	15	public	GP.Hull.inside_triangle	1	Classical.choice, Quot.sound, propext
GP/HullPlaced.lean	31	public	GP.Hull.onSide_of_valid	1	Classical.choice, Quot.sound, propext
GP/HullPlane.lean	21	public	GP.Hull.transverse	1	Classical.choice, Quot.sound, propext
GP/HullPlane.lean	51	public	GP.Hull.mem_wall	1	Classical.choice, Quot.sound, propext
GP/HullPlane.lean	56	public	GP.Hull.wall_subset	1	Classical.choice, Quot.sound, propext
GP/HullPlane.lean	59	public	GP.Hull.exists_wall_max	1	Classical.choice, Quot.sound, propext
GP/HullPlane.lean	64	public	GP.Hull.InsideAll.wall	1	Classical.choice, Quot.sound, propext
GP/HullPlane.lean	72	public	GP.Hull.InsideAll.span	1	Classical.choice, Quot.sound, propext
GP/HullPlane.lean	88	public	GP.Hull.InsideAll.affine	1	Classical.choice, Quot.sound, propext
GP/HullPlane.lean	91	public	GP.Hull.InsideAll.card	1	Classical.choice, Quot.sound, propext
GP/HullPlane.lean	107	public	GP.Hull.InsideAll.triangle	1	Classical.choice, Quot.sound, propext
GP/HullReduction.lean	26	public	GP.Hull.Saturated.no_missing	1	Classical.choice, Quot.sound, propext
GP/HullReduction.lean	38	public	GP.Drawing.hull_count	1	Classical.choice, Quot.sound, propext
GP/HullSide.lean	18	public	GP.Hull.form_line	1	Classical.choice, Quot.sound, propext
GP/HullSide.lean	22	public	GP.Hull.on_line	1	Classical.choice, Quot.sound, propext
GP/HullSide.lean	36	public	GP.Hull.both_eq_max	1	Classical.choice, Quot.sound, propext
GP/HullSide.lean	62	public	GP.Hull.Side.ne	1	Classical.choice, Quot.sound, propext
GP/HullSide.lean	64	public	GP.Hull.Side.height	1	Classical.choice, Quot.sound, propext
GP/HullSide.lean	68	public	GP.Hull.Side.between	1	Classical.choice, Quot.sound, propext
GP/HullSide.lean	75	public	GP.Hull.Side.clear	1	Classical.choice, Quot.sound, propext
GP/HullSide.lean	83	public	GP.Hull.Side.unique_segment	1	Classical.choice, Quot.sound, propext
GP/HullSide.lean	99	public	GP.Hull.Side.crossing	1	Classical.choice, Quot.sound, propext
GP/HullSide.lean	129	public	GP.Hull.Side.insert_drawing	1	Classical.choice, Quot.sound, propext
GP/HullSide.lean	148	public	GP.Hull.Side.off_insert	1	Classical.choice, Quot.sound, propext
GP/HullSide.lean	165	public	GP.Hull.saturated_of_count	1	Classical.choice, Quot.sound, propext
GP/HullTriangle.lean	19	public	GP.Hull.Saturated.two	1	Classical.choice, Quot.sound, propext
GP/HullTriangle.lean	40	private	_private.GP.HullTriangle.0.GP.Hull.third	1	Classical.choice, Quot.sound, propext
GP/HullTriangle.lean	46	public	GP.Hull.pair_functional	1	Classical.choice, Quot.sound, propext
GP/HullTriangle.lean	80	public	GP.Hull.Saturated.wall_complete	1	Classical.choice, Quot.sound, propext
GP/HullTriangle.lean	109	public	GP.Hull.farthest_wall	1	Classical.choice, Quot.sound, propext
GP/HullTriangle.lean	136	public	GP.Hull.eq_wall_of_complete	1	Classical.choice, Quot.sound, propext
GP/HullTriangle.lean	165	public	GP.Hull.triangle_of_wall	1	Classical.choice, Quot.sound, propext
GP/Interior.lean	15	private	_private.GP.Interior.0.GP.Trial.pin_le	1	Classical.choice, Quot.sound, propext
GP/Interior.lean	26	private	_private.GP.Interior.0.GP.Trial.support_max	1	Classical.choice, Quot.sound, propext
GP/Interior.lean	43	public	GP.Trial.body_inside	1	Classical.choice, Quot.sound, propext
GP/Interior.lean	60	public	GP.Trial.support_three	1	Classical.choice, Quot.sound, propext
GP/Interior.lean	68	public	GP.Trial.interior	1	Classical.choice, Quot.sound, propext
GP/InteriorBody.lean	18	public	GP.Trial.Full.inner_exists	1	Classical.choice, Quot.sound, propext
GP/InteriorBody.lean	23	public	GP.Trial.inner_in_body	1	Classical.choice, Quot.sound, propext
GP/InteriorBody.lean	26	public	GP.Trial.open_in_body	1	Classical.choice, Quot.sound, propext
GP/InteriorBody.lean	30	private	_private.GP.InteriorBody.0.GP.Trial.line_cont	1	Classical.choice, Quot.sound, propext
GP/InteriorBody.lean	34	public	GP.Trial.Full.leaf_closure	1	Classical.choice, Quot.sound, propext
GP/InteriorBody.lean	49	public	GP.Trial.Full.inner_end	1	Classical.choice, Quot.sound, propext
GP/InteriorBody.lean	76	public	GP.Trial.body_avoid	1	Classical.choice, Quot.sound, propext
GP/InteriorBody.lean	91	public	GP.Trial.body_connected	1	Classical.choice, Quot.sound, propext
GP/InteriorGraph.lean	14	public	GP.Linked.noIsolates	1	Classical.choice, Quot.sound, propext
GP/InteriorGraph.lean	23	public	GP.TightSet.pin	1	Classical.choice, Quot.sound, propext
GP/InteriorGraph.lean	30	public	GP.TightSet.drawing	1	Classical.choice, Quot.sound, propext
GP/InteriorGraph.lean	42	public	GP.TightSet.onGraph	1	Classical.choice, Quot.sound, propext
GP/InteriorGraph.lean	56	public	GP.Trial.seesAll	1	Classical.choice, Quot.sound, propext
GP/Layers.lean	16	public	GP.Ultra.mem_cls	1	Classical.choice, Quot.sound, propext
GP/Layers.lean	19	public	GP.Ultra.self_mem_cls	1	Classical.choice, Quot.sound, propext
GP/Layers.lean	23	public	GP.Ultra.cls_subset	1	Classical.choice, Quot.sound, propext
GP/Layers.lean	26	public	GP.Ultra.cls_eq_of_le	1	Classical.choice, Quot.sound, propext
GP/Layers.lean	36	public	GP.Ultra.cls_eq_iff	1	Classical.choice, Quot.sound, propext
GP/Layers.lean	42	public	GP.Ultra.cls_mem_classes	1	Classical.choice, Quot.sound, propext
GP/Layers.lean	46	public	GP.Ultra.classes_nonempty	1	Classical.choice, Quot.sound, propext
GP/Layers.lean	51	public	GP.Ultra.cls_eq_of_mem	1	Classical.choice, Quot.sound, propext
GP/Layers.lean	56	public	GP.Ultra.zero_mem_levels	1	Classical.choice, Quot.sound, propext
GP/Layers.lean	58	public	GP.Ultra.d_mem_levels	1	Classical.choice, Quot.sound, propext
GP/Layers.lean	61	public	GP.Ultra.level_nonneg	1	Classical.choice, Quot.sound, propext
GP/Layers.lean	75	public	GP.Ultra.le_nextLevel	1	Classical.choice, Quot.sound, propext
GP/Layers.lean	82	public	GP.Ultra.gap_nonneg	1	Classical.choice, Quot.sound, propext
GP/Layers.lean	84	public	GP.Ultra.nextLevel_mem	1	Classical.choice, Quot.sound, propext
GP/Layers.lean	91	public	GP.Ultra.nextLevel_le	1	Classical.choice, Quot.sound, propext
GP/Layers.lean	97	public	GP.Ultra.lt_nextLevel	1	Classical.choice, Quot.sound, propext
GP/Layers.lean	103	public	GP.Ultra.le_iff_left	0	Classical.choice, Quot.sound, propext
GP/Layers.lean	108	public	GP.Ultra.cls_on_interval	0	Classical.choice, Quot.sound, propext
GP/Layers.lean	115	public	GP.Ultra.classes_on_interval	0	Classical.choice, Quot.sound, propext
GP/Layers.lean	119	public	GP.Ultra.layer_on_interval	0	Classical.choice, Quot.sound, propext
GP/Layers.lean	125	public	GP.Ultra.topLevel_mem	0	Classical.choice, Quot.sound, propext
GP/Layers.lean	127	public	GP.Ultra.le_topLevel	1	Classical.choice, Quot.sound, propext
GP/Layers.lean	129	public	GP.Ultra.cls_of_topLevel_le	0	Classical.choice, Quot.sound, propext
GP/Layers.lean	133	public	GP.Ultra.classes_of_topLevel_le	0	Classical.choice, Quot.sound, propext
GP/Layers.lean	138	public	GP.Ultra.layer_of_topLevel_le	0	Classical.choice, Quot.sound, propext
GP/Layers.lean	143	public	GP.Ultra.existsUnique_interval	0	Classical.choice, Quot.sound, propext
GP/Layers.lean	163	public	GP.Ultra.int_congr	1	Classical.choice, Quot.sound, propext
GP/Layers.lean	166	public	GP.Ultra.int_mono	1	Classical.choice, Quot.sound, propext
GP/Layers.lean	169	public	GP.Ultra.int_nonneg	1	Classical.choice, Quot.sound, propext
GP/Layers.lean	172	public	GP.Ultra.int_zero	1	Classical.choice, Quot.sound, propext
GP/Layers.lean	174	public	GP.Ultra.int_add	1	Classical.choice, Quot.sound, propext
GP/Layers.lean	177	public	GP.Ultra.int_sub	1	Classical.choice, Quot.sound, propext
GP/Layers.lean	180	public	GP.Ultra.int_neg	0	Classical.choice, Quot.sound, propext
GP/Layers.lean	183	public	GP.Ultra.int_div	1	Classical.choice, Quot.sound, propext
GP/Layers.lean	186	public	GP.Ultra.int_sum	1	Classical.choice, Quot.sound, propext
GP/Layers.lean	191	public	GP.Ultra.abs_int_le	1	Classical.choice, Quot.sound, propext
GP/Layers.lean	200	public	GP.Ultra.sum_gap_lt	1	Classical.choice, Quot.sound, propext
GP/Layers.lean	235	public	GP.Ultra.int_lt_level	1	Classical.choice, Quot.sound, propext
GP/Layers.lean	239	public	GP.Ultra.int_lt	1	Classical.choice, Quot.sound, propext
GP/Layers.lean	244	public	GP.Ultra.H_eq_sum_of_layer	1	Classical.choice, Quot.sound, propext
GP/LayersIntegral.lean	17	public	GP.Ultra.staircase_indicator	0	Classical.choice, Quot.sound, propext
GP/LayersIntegral.lean	47	public	GP.Ultra.int_eq_integral	0	Classical.choice, Quot.sound, propext
GP/LayersIntegral.lean	70	public	GP.Ultra.layer_integrable	0	Classical.choice, Quot.sound, propext
GP/LayersIntegral.lean	75	public	GP.Ultra.H_eq_integral	0	Classical.choice, Quot.sound, propext
GP/LayersIntegral.lean	80	public	GP.Ultra.charge_integrable	0	Classical.choice, Quot.sound, propext
GP/LayersIntegral.lean	85	public	GP.Ultra.p_eq_integral	0	Classical.choice, Quot.sound, propext
GP/MST.lean	23	public	GP.geoUltra_isLeast	0	Classical.choice, Quot.sound, propext
GP/MST.lean	30	public	GP.geoUltra_le	1	Classical.choice, Quot.sound, propext
GP/MST.lean	33	public	GP.geoSpaced	1	Classical.choice, Quot.sound, propext
GP/MST.lean	37	public	GP.geoUltra_tree_path	0	Classical.choice, Quot.sound, propext
GP/MST.lean	42	public	GP.geoUltra_threshold	0	Classical.choice, Quot.sound, propext
GP/MST.lean	47	public	GP.geoUltra_edge	1	Classical.choice, Quot.sound, propext
GP/MST.lean	53	public	GP.geoUltra_count	1	Classical.choice, Quot.sound, propext
GP/MST.lean	72	public	GP.geoUltra_layer	1	Classical.choice, Quot.sound, propext
GP/MST.lean	80	public	GP.geoUltra_H_eq_M	1	Classical.choice, Quot.sound, propext
GP/MSTCount.lean	17	public	GP.MST.Reach.mem	1	Classical.choice, Quot.sound, propext
GP/MSTCount.lean	22	public	GP.MST.Reach.without_leaf	1	Classical.choice, Quot.sound, propext
GP/MSTCount.lean	34	public	GP.GTree.count_components	1	Classical.choice, Quot.sound, propext
GP/MSTCount.lean	71	public	GP.MST.Spanning.count_components	1	Classical.choice, Quot.sound, propext
GP/MSTExchange.lean	17	public	GP.MST.Reach.insert_cases	1	Quot.sound, propext
GP/MSTExchange.lean	43	public	GP.MST.exchange_connected	1	Classical.choice, Quot.sound, propext
GP/MSTExchange.lean	70	public	GP.MST.Spanning.cut	1	Classical.choice, Quot.sound, propext
GP/MSTExchange.lean	83	public	GP.MST.Spanning.erased	1	Classical.choice, Quot.sound, propext
GP/MSTExchange.lean	93	public	GP.MST.Route.reach_erase	1	Classical.choice, Quot.sound, propext
GP/MSTExchange.lean	115	public	GP.MST.Route.bounded_of_erasures	1	Classical.choice, Quot.sound, propext
GP/MSTExchange.lean	142	public	GP.MST.Route.tree_max	1	Classical.choice, Quot.sound, propext
GP/MSTExchange.lean	155	public	GP.MST.Spanning.threshold	1	Classical.choice, Quot.sound, propext
GP/MSTExchange.lean	169	public	GP.MST.Spanning.bottleneck_eq	1	Classical.choice, Quot.sound, propext
GP/MSTExchange.lean	178	public	GP.MST.Route.mst_max	1	Classical.choice, Quot.sound, propext
GP/MSTExchange.lean	182	public	GP.MST.Spanning.edge_eq	1	Classical.choice, Quot.sound, propext
GP/MSTGraph.lean	18	public	GP.MST.Adj.ends	1	Classical.choice, Quot.sound, propext
GP/MSTGraph.lean	23	public	GP.MST.extract	1	Classical.choice, Quot.sound, propext
GP/MSTGraph.lean	57	public	GP.MST.orient	1	Classical.choice, Quot.sound, propext
GP/MSTGraph.lean	82	public	GP.MST.connected_size	1	Classical.choice, Quot.sound, propext
GP/MSTGraph.lean	98	public	GP.MST.spanning_of_card	1	Classical.choice, Quot.sound, propext
GP/MSTGraph.lean	114	public	GP.MST.Spanning.rooted	1	Classical.choice, Quot.sound, propext
GP/MSTGraph.lean	134	public	GP.MST.Spanning.card	0	Classical.choice, Quot.sound, propext
GP/MSTGraph.lean	138	public	GP.MST.Spanning.simple	1	Classical.choice, Quot.sound, propext
GP/MSTGraph.lean	152	public	GP.GTree.spanning	1	Classical.choice, Quot.sound, propext
GP/MSTMinimum.lean	20	public	GP.MST.mem_trees	1	Classical.choice, Quot.sound, propext
GP/MSTMinimum.lean	25	public	GP.MST.trees_nonempty	1	Classical.choice, Quot.sound, propext
GP/MSTMinimum.lean	36	public	GP.MST.length_nonneg	0	Classical.choice, Quot.sound, propext
GP/MSTMinimum.lean	45	public	GP.MST.minimum_nonneg	0	Classical.choice, Quot.sound, propext
GP/MSTMinimum.lean	55	public	GP.MST.minimum_le	1	Classical.choice, Quot.sound, propext
GP/MSTMinimum.lean	60	public	GP.MST.exists_minimum	1	Classical.choice, Quot.sound, propext
GP/MSTMinimum.lean	66	public	GP.MST.reorient_length	1	Classical.choice, Quot.sound, propext
GP/MSTMinimum.lean	78	public	GP.MST.exists_rooted_minimum	1	Classical.choice, Quot.sound, propext
GP/MSTMinimum.lean	84	public	GP.MST.minimum_le_connected	1	Classical.choice, Quot.sound, propext
GP/MSTMinimum.lean	97	public	GP.M_nonneg	0	Classical.choice, Quot.sound, propext
GP/MSTMinimum.lean	99	public	GP.M_attained	1	Classical.choice, Quot.sound, propext
GP/MSTMinimum.lean	103	public	GP.M_le	0	Classical.choice, Quot.sound, propext
GP/MSTMinimum.lean	109	public	GP.M_isLeast	0	Classical.choice, Quot.sound, propext
GP/MSTMinimum.lean	124	public	GP.candidates_nonempty	1	Classical.choice, Quot.sound, propext
GP/MSTMinimum.lean	127	public	GP.candidates_bddBelow	0	Classical.choice, Quot.sound, propext
GP/MSTMinimum.lean	132	public	GP.S_le	0	Classical.choice, Quot.sound, propext
GP/MSTMinimum.lean	135	public	GP.le_S	1	Classical.choice, Quot.sound, propext
GP/MSTPath.lean	30	public	GP.MST.adj_thin	1	Classical.choice, Quot.sound, propext
GP/MSTPath.lean	34	public	GP.MST.thin_mono	0	Classical.choice, Quot.sound, propext
GP/MSTPath.lean	43	public	GP.MST.Route.start	1	Classical.choice, Quot.sound, propext
GP/MSTPath.lean	48	public	GP.MST.Route.last	0	Classical.choice, Quot.sound, propext
GP/MSTPath.lean	53	public	GP.MST.Route.vertices	0	Classical.choice, Quot.sound, propext
GP/MSTPath.lean	59	public	GP.MST.Route.nonneg	1	Classical.choice, Quot.sound, propext
GP/MSTPath.lean	64	public	GP.MST.Route.pos	1	Classical.choice, Quot.sound, propext
GP/MSTPath.lean	71	public	GP.MST.Route.weight_mem	1	Classical.choice, Quot.sound, propext
GP/MSTPath.lean	84	public	GP.MST.Route.suffix	1	Classical.choice, Quot.sound, propext
GP/MSTPath.lean	97	public	GP.MST.Route.bounded	1	Classical.choice, Quot.sound, propext
GP/MSTPath.lean	107	public	GP.MST.simple_of_reach	1	Classical.choice, Quot.sound, propext
GP/MSTPath.lean	119	public	GP.MST.Reach.simple	1	Classical.choice, Quot.sound, propext
GP/MSTPath.lean	133	public	GP.MST.mem_maxima	1	Classical.choice, Quot.sound, propext
GP/MSTPath.lean	142	public	GP.MST.Reach.optimal	1	Classical.choice, Quot.sound, propext
GP/MSTPath.lean	149	public	GP.MST.Route.minimal	1	Classical.choice, Quot.sound, propext
GP/MSTPath.lean	154	public	GP.MST.Reach.bottleneck_nonneg	1	Classical.choice, Quot.sound, propext
GP/MSTPath.lean	158	public	GP.MST.Reach.bottleneck_pos	1	Classical.choice, Quot.sound, propext
GP/MSTPath.lean	162	public	GP.MST.Reach.threshold	1	Classical.choice, Quot.sound, propext
GP/MSTPath.lean	171	public	GP.MST.bottleneck_self	1	Classical.choice, Quot.sound, propext
GP/MSTPath.lean	174	public	GP.MST.Reach.bottleneck_symm	1	Classical.choice, Quot.sound, propext
GP/MSTPath.lean	181	public	GP.MST.Reach.bottleneck_triangle	1	Classical.choice, Quot.sound, propext
GP/MSTPath.lean	187	public	GP.MST.Adj.bottleneck_le	1	Classical.choice, Quot.sound, propext
GP/MSTTree.lean	25	public	GP.MST.Adj.symm	1	Quot.sound, propext
GP/MSTTree.lean	33	public	GP.MST.Reach.step	1	Quot.sound, propext
GP/MSTTree.lean	35	public	GP.MST.Reach.trans	1	Quot.sound, propext
GP/MSTTree.lean	40	public	GP.MST.Reach.symm	1	Quot.sound, propext
GP/MSTTree.lean	45	public	GP.MST.Reach.map	1	Quot.sound, propext
GP/MSTTree.lean	53	public	GP.MST.Reach.mono	1	Quot.sound, propext
GP/MSTTree.lean	56	public	GP.MST.Reach.closed	1	Quot.sound, propext
GP/MSTTree.lean	67	public	GP.MST.connected_complete	1	Classical.choice, Quot.sound, propext
GP/MSTTree.lean	76	public	GP.GTree.nonempty	1	Quot.sound, propext
GP/MSTTree.lean	81	public	GP.GTree.ends	1	Classical.choice, Quot.sound, propext
GP/MSTTree.lean	92	public	GP.GTree.fresh	1	Classical.choice, Quot.sound, propext
GP/MSTTree.lean	95	public	GP.GTree.simple	1	Classical.choice, Quot.sound, propext
GP/MSTTree.lean	111	public	GP.GTree.no_loops	1	Classical.choice, Quot.sound, propext
GP/MSTTree.lean	114	public	GP.GTree.card	1	Classical.choice, Quot.sound, propext
GP/MSTTree.lean	120	public	GP.GTree.connected	1	Quot.sound, propext
GP/Motion.lean	26	public	GP.Motion.twist_apply	1	Classical.choice, Quot.sound, propext
GP/Motion.lean	56	public	GP.TightSet.tangent	1	Classical.choice, Quot.sound, propext
GP/Motion.lean	75	public	GP.Trial.Ready.connected	1	Classical.choice, Quot.sound, propext
GP/Motion.lean	112	public	GP.Trial.Ready.linked	1	Classical.choice, Quot.sound, propext
GP/Motion.lean	124	public	GP.Trial.Ready.constant	1	Classical.choice, Quot.sound, propext
GP/Motion.lean	138	private	_private.GP.Motion.0.GP.Trial.Ready.zero_of_fixed	1	Classical.choice, Quot.sound, propext
GP/Motion.lean	147	private	_private.GP.Motion.0.GP.Trial.Ready.without_slider	1	Classical.choice, Quot.sound, propext
GP/Motion.lean	166	private	_private.GP.Motion.0.GP.Trial.Ready.with_slider	1	Classical.choice, Quot.sound, propext
GP/Motion.lean	207	public	GP.Trial.Ready.edge_lower	1	Classical.choice, Quot.sound, propext
GP/MotionBalance.lean	14	public	GP.Motion.cross_inner	1	Classical.choice, Quot.sound, propext
GP/MotionBalance.lean	18	public	GP.Motion.pythagoras	1	Classical.choice, Quot.sound, propext
GP/MotionBalance.lean	29	public	GP.Motion.two_fixed	1	Classical.choice, Quot.sound, propext
GP/MotionBalance.lean	53	public	GP.Motion.Parallel.fixed	1	Classical.choice, Quot.sound, propext
GP/MotionBalance.lean	69	public	GP.Motion.peel	1	Classical.choice, Quot.sound, propext
GP/MotionBalance.lean	119	public	GP.Trial.Full.pos_adj	1	Classical.choice, Quot.sound, propext
GP/MotionBalance.lean	125	public	GP.Trial.Balanced.fixed	1	Classical.choice, Quot.sound, propext
GP/MotionBalance.lean	154	public	GP.GTree.incident_sum	1	Classical.choice, Quot.sound, propext
GP/MotionBalance.lean	193	public	GP.Trial.tip_eq	1	Classical.choice, Quot.sound, propext
GP/MotionBalance.lean	196	public	GP.Trial.Balanced.tip	1	Classical.choice, Quot.sound, propext
GP/MotionBalance.lean	207	public	GP.Trial.weighted_rows	1	Classical.choice, Quot.sound, propext
GP/MotionBalance.lean	226	public	GP.Trial.Balanced.flux	1	Classical.choice, Quot.sound, propext
GP/MotionBalance.lean	237	public	GP.Trial.Full.weighted_surj	1	Classical.choice, Quot.sound, propext
GP/MotionBalance.lean	250	public	GP.Trial.Balanced.image	1	Classical.choice, Quot.sound, propext
GP/MotionBalance.lean	273	public	GP.Trial.Balanced.compatible	1	Classical.choice, Quot.sound, propext
GP/MotionBasic.lean	17	public	GP.Motion.cross_add	1	Classical.choice, Quot.sound, propext
GP/MotionBasic.lean	21	public	GP.Motion.cross_smul	1	Classical.choice, Quot.sound, propext
GP/MotionBasic.lean	25	public	GP.Motion.smul_cross	1	Classical.choice, Quot.sound, propext
GP/MotionBasic.lean	29	public	GP.Motion.of_cross_zero	1	Classical.choice, Quot.sound, propext
GP/MotionBasic.lean	55	public	GP.Motion.spin_orthog	1	Classical.choice, Quot.sound, propext
GP/MotionBasic.lean	59	public	GP.Motion.spin_sub	1	Classical.choice, Quot.sound, propext
GP/MotionBasic.lean	64	public	GP.Motion.spin_inj	1	Classical.choice, Quot.sound, propext
GP/MotionBasic.lean	72	public	GP.Motion.positive_small	1	Classical.choice, Quot.sound, propext
GP/MotionBasic.lean	85	public	GP.Motion.move_zero	1	Classical.choice, Quot.sound, propext
GP/MotionBasic.lean	87	public	GP.Motion.move_cont	1	Classical.choice, Quot.sound, propext
GP/MotionBasic.lean	90	public	GP.Motion.move_sub	1	Classical.choice, Quot.sound, propext
GP/MotionBasic.lean	95	public	GP.Motion.move_sq	1	Classical.choice, Quot.sound, propext
GP/MotionBasic.lean	103	public	GP.Motion.move_inj	1	Classical.choice, Quot.sound, propext
GP/MotionBasic.lean	128	public	GP.Motion.Along.pull	1	Classical.choice, Quot.sound, propext
GP/MotionBasic.lean	136	public	GP.Motion.Along.pos	1	Classical.choice, Quot.sound, propext
GP/MotionBasic.lean	144	public	GP.Motion.Parallel.small	1	Classical.choice, Quot.sound, propext
GP/MotionBasic.lean	157	public	GP.Motion.total_mid	1	Classical.choice, Quot.sound, propext
GP/MotionBasic.lean	183	public	GP.Motion.Tangent.small	1	Classical.choice, Quot.sound, propext
GP/MotionReady.lean	13	public	GP.Trial.shorter_leaf	1	Classical.choice, Quot.sound, propext
GP/MotionReady.lean	55	public	GP.Trial.Ready.small	1	Classical.choice, Quot.sound, propext
GP/MotionReady.lean	73	public	GP.Trial.Ready.neighbor	1	Classical.choice, Quot.sound, propext
GP/MotionReady.lean	148	public	GP.Trial.Ready.same_rate_neighbor	1	Classical.choice, Quot.sound, propext
GP/MotionSlope.lean	15	public	GP.Motion.touch	1	Classical.choice, Quot.sound, propext
GP/MotionSlope.lean	59	public	GP.Trial.T_leaf	1	Classical.choice, Quot.sound, propext
GP/MotionSlope.lean	82	public	GP.Trial.R_leaf	1	Classical.choice, Quot.sound, propext
GP/MotionSlope.lean	96	public	GP.Trial.TopD.stationary	1	Classical.choice, Quot.sound, propext
GP/MotionSlope.lean	120	public	GP.Trial.TopD.slope	1	Classical.choice, Quot.sound, propext
GP/MotionSlope.lean	157	public	GP.Trial.TopD.locked	1	Classical.choice, Quot.sound, propext
GP/MotionSlope.lean	186	public	GP.Trial.TopD.edge_lemma	1	Classical.choice, Quot.sound, propext
GP/MotionSlope.lean	196	public	GP.Trial.Best.locked	1	Classical.choice, Quot.sound, propext
GP/MotionSlope.lean	204	public	GP.Trial.Best.motion_balanced	1	Classical.choice, Quot.sound, propext
GP/MotionTrial.lean	16	public	GP.Pin.slide_a	0	Classical.choice, Quot.sound, propext
GP/MotionTrial.lean	17	public	GP.Pin.slide_b	0	Classical.choice, Quot.sound, propext
GP/MotionTrial.lean	18	public	GP.Pin.slide_t	0	Classical.choice, Quot.sound, propext
GP/MotionTrial.lean	19	public	GP.Pin.slide_zero	1	Classical.choice, Quot.sound, propext
GP/MotionTrial.lean	20	public	GP.Pin.vertex_not_open	1	Classical.choice, Quot.sound, propext
GP/MotionTrial.lean	22	public	GP.Pin.small_slide	1	Classical.choice, Quot.sound, propext
GP/MotionTrial.lean	30	public	GP.Pin.slide_pt	1	Classical.choice, Quot.sound, propext
GP/MotionTrial.lean	62	public	GP.Trial.zero_fixed	1	Classical.choice, Quot.sound, propext
GP/MotionTrial.lean	63	public	GP.Trial.zero_slide	1	Classical.choice, Quot.sound, propext
GP/MotionTrial.lean	65	public	GP.Trial.Trim.small_open	1	Classical.choice, Quot.sound, propext
GP/MotionTrial.lean	75	public	GP.Trial.Trim.acted	1	Classical.choice, Quot.sound, propext
GP/MotionTrial.lean	84	public	GP.Trial.SameOpen.slide_pull	1	Classical.choice, Quot.sound, propext
GP/MotionTrial.lean	88	public	GP.Trial.Fit.zero_pull	1	Classical.choice, Quot.sound, propext
GP/MotionTrial.lean	100	public	GP.Trial.Valid.acted	1	Classical.choice, Quot.sound, propext
GP/MotionTrial.lean	126	public	GP.Trial.Valid.small	1	Classical.choice, Quot.sound, propext
GP/MotionTrial.lean	134	public	GP.Trial.R_mid	1	Classical.choice, Quot.sound, propext
GP/MotionTrial.lean	143	public	GP.Trial.R_still	1	Classical.choice, Quot.sound, propext
GP/MotionTrial.lean	147	public	GP.Trial.T_mid	1	Classical.choice, Quot.sound, propext
GP/MotionTrial.lean	152	public	GP.Trial.D_mid	1	Classical.choice, Quot.sound, propext
GP/MotionTrial.lean	160	public	GP.Trial.A_mid	1	Classical.choice, Quot.sound, propext
GP/MotionTrial.lean	175	public	GP.Trial.Locked.acted	1	Classical.choice, Quot.sound, propext
GP/MotionTrial.lean	185	public	GP.Trial.TopD.mid	1	Classical.choice, Quot.sound, propext
GP/MotionTrial.lean	194	public	GP.Trial.Best.no_slide	1	Classical.choice, Quot.sound, propext
GP/Network.lean	25	public	GP.tight_exists	1	Classical.choice, Quot.sound, propext
GP/Network.lean	49	public	GP.Trial.Best.full_balanced	1	Classical.choice, Quot.sound, propext
GP/Network.lean	69	public	GP.Trial.Valid.triangle	1	Classical.choice, Quot.sound, propext
GP/Network.lean	95	public	GP.Trial.Best.impossible	1	Classical.choice, Quot.sound, propext
GP/Network.lean	114	public	GP.network	1	Classical.choice, Quot.sound, propext
GP/Planar.lean	13	public	GP.Spaced.injOn	1	Classical.choice, Quot.sound, propext
GP/Planar.lean	20	public	GP.Spaced.two_step	1	Classical.choice, Quot.sound, propext
GP/Planar.lean	27	public	GP.dist_line_sq	1	Classical.choice, Quot.sound, propext
GP/Planar.lean	40	public	GP.Pin.rev_a	1	Classical.choice, Quot.sound, propext
GP/Planar.lean	41	public	GP.Pin.rev_b	1	Classical.choice, Quot.sound, propext
GP/Planar.lean	42	public	GP.Pin.rev_t	0	Classical.choice, Quot.sound, propext
GP/Planar.lean	43	public	GP.Pin.rev_rev	1	Classical.choice, Quot.sound, propext
GP/Planar.lean	47	public	GP.Pin.rev_pt	1	Classical.choice, Quot.sound, propext
GP/Planar.lean	51	public	GP.Pin.rev_cost	1	Classical.choice, Quot.sound, propext
GP/Planar.lean	57	public	GP.Pin.Valid.rev	1	Classical.choice, Quot.sound, propext
GP/Planar.lean	63	public	GP.Pin.Open.rev	1	Classical.choice, Quot.sound, propext
GP/Planar.lean	66	public	GP.Pin.Valid.dist_a	1	Classical.choice, Quot.sound, propext
GP/Planar.lean	70	public	GP.Pin.Valid.dist_b	1	Classical.choice, Quot.sound, propext
GP/Planar.lean	74	public	GP.Pin.Valid.endpoint	1	Classical.choice, Quot.sound, propext
GP/Planar.lean	89	public	GP.noVertex	1	Classical.choice, Quot.sound, propext
GP/Planar.lean	101	private	_private.GP.Planar.0.GP.near_left	1	Classical.choice, Quot.sound, propext
GP/Planar.lean	113	public	GP.nearest_endpoint	1	Classical.choice, Quot.sound, propext
GP/Planar.lean	126	private	_private.GP.Planar.0.GP.cancel_line	1	Classical.choice, Quot.sound, propext
GP/Planar.lean	131	private	_private.GP.Planar.0.GP.meet_time_le	1	Classical.choice, Quot.sound, propext
GP/Planar.lean	145	private	_private.GP.Planar.0.GP.meet_same	1	Classical.choice, Quot.sound, propext
GP/Planar.lean	158	private	_private.GP.Planar.0.GP.meet_min	1	Classical.choice, Quot.sound, propext
GP/Planar.lean	178	public	GP.planar	1	Classical.choice, Quot.sound, propext
GP/Rank.lean	24	public	GP.Motion.pad_in	1	Classical.choice, Quot.sound, propext
GP/Rank.lean	26	public	GP.Motion.pad_out	1	Classical.choice, Quot.sound, propext
GP/Rank.lean	29	public	GP.Motion.dim_plane	1	Classical.choice, Quot.sound, propext
GP/Rank.lean	34	public	GP.Motion.dim_scalar	1	Classical.choice, Quot.sound, propext
GP/Rank.lean	47	public	GP.Motion.rows_zero	1	Classical.choice, Quot.sound, propext
GP/Rank.lean	56	public	GP.Motion.Parallel.sub	0	Classical.choice, Quot.sound, propext
GP/Rank.lean	67	public	GP.Trial.mem_sliders	1	Classical.choice, Quot.sound, propext
GP/Rank.lean	74	public	GP.Trial.rates_allowed	1	Classical.choice, Quot.sound, propext
GP/Rank.lean	93	public	GP.Trial.complete_fit	1	Classical.choice, Quot.sound, propext
GP/Rank.lean	98	public	GP.Trial.dim_aux	1	Classical.choice, Quot.sound, propext
GP/Rank.lean	102	public	GP.Trial.Full.dim_rods	1	Classical.choice, Quot.sound, propext
GP/Rank.lean	113	public	GP.Trial.Locked.inj	1	Classical.choice, Quot.sound, propext
GP/Rank.lean	127	public	GP.Trial.Locked.count	1	Classical.choice, Quot.sound, propext
GP/Rank.lean	133	public	GP.Trial.Locked.one	1	Classical.choice, Quot.sound, propext
GP/Rank.lean	141	public	GP.Trial.Locked.complete_unique	0	Classical.choice, Quot.sound, propext
GP/Rank.lean	160	public	GP.Trial.Locked.unique_slide	0	Classical.choice, Quot.sound, propext
GP/Rank.lean	178	public	GP.Trial.Locked.rank	1	Classical.choice, Quot.sound, propext
GP/Real.lean	15	public	GP.terminal_trial	1	Classical.choice, Quot.sound, propext
GP/Reduce.lean	14	public	GP.reduce_rods	1	Classical.choice, Quot.sound, propext
GP/Reduce.lean	32	public	GP.Irreducible.degree	1	Classical.choice, Quot.sound, propext
GP/Reduce.lean	47	public	GP.Irreducible.injOn	1	Classical.choice, Quot.sound, propext
GP/Reduce.lean	62	public	GP.GTree.count_sides	1	Classical.choice, Quot.sound, propext
GP/Reduce.lean	67	public	GP.Irreducible.bound	1	Classical.choice, Quot.sound, propext
GP/Reduce.lean	81	public	GP.GTree.trivalent_count	1	Classical.choice, Quot.sound, propext
GP/Reduce.lean	94	public	GP.Trial.Valid.regraph	1	Classical.choice, Quot.sound, propext
GP/Reduce.lean	98	public	GP.Trial.Valid.reduce	1	Classical.choice, Quot.sound, propext
GP/Reduce.lean	107	public	GP.Trial.Best.copy	1	Classical.choice, Quot.sound, propext
GP/Reduce.lean	117	public	GP.Trial.Best.shortest	1	Classical.choice, Quot.sound, propext
GP/Reduce.lean	123	public	GP.Trial.Best.irreducible	1	Classical.choice, Quot.sound, propext
GP/Reduce.lean	130	public	GP.Trial.Best.tree	1	Classical.choice, Quot.sound, propext
GP/Rename.lean	12	public	GP.finite_numbering	1	Classical.choice, Quot.sound, propext
GP/Rename.lean	37	public	GP.Trial.Valid.rename	1	Classical.choice, Quot.sound, propext
GP/Rod.lean	10	public	GP.Linked.connected	1	Quot.sound, propext
GP/Rod.lean	16	public	GP.MST.Connected.linked	1	Quot.sound, propext
GP/Rod.lean	24	public	GP.total_nonneg	1	Classical.choice, Quot.sound, propext
GP/Rod.lean	30	public	GP.Ends.subset	1	Classical.choice, Quot.sound, propext
GP/Rod.lean	33	public	GP.GTree.rodEnds	1	Classical.choice, Quot.sound, propext
GP/Rod.lean	36	public	GP.mem_neighbors	1	Classical.choice, Quot.sound, propext
GP/Rod.lean	46	public	GP.GTree.neighbor_mem	1	Classical.choice, Quot.sound, propext
GP/Rod.lean	49	public	GP.GTree.not_mem_neighbors	1	Classical.choice, Quot.sound, propext
GP/Rod.lean	52	public	GP.GTree.degree_pos	1	Classical.choice, Quot.sound, propext
GP/Rod.lean	63	public	GP.GTree.degree_sum	1	Classical.choice, Quot.sound, propext
GP/Rod.lean	93	public	GP.GTree.dist_le_total	1	Classical.choice, Quot.sound, propext
GP/Rod.lean	113	public	GP.GTree.total_le	1	Classical.choice, Quot.sound, propext
GP/Rod.lean	127	public	GP.Linked.dist_le_total	1	Classical.choice, Quot.sound, propext
GP/Scheme.lean	52	public	GP.Scheme.compact_box	1	Classical.choice, Quot.sound, propext
GP/Scheme.lean	58	public	GP.Scheme.cx	1	Classical.choice, Quot.sound, propext
GP/Scheme.lean	61	public	GP.Scheme.cz	1	Classical.choice, Quot.sound, propext
GP/Scheme.lean	64	public	GP.Scheme.ct	1	Classical.choice, Quot.sound, propext
GP/Scheme.lean	67	public	GP.Scheme.cpt	1	Classical.choice, Quot.sound, propext
GP/Scheme.lean	71	public	GP.Scheme.cT	1	Classical.choice, Quot.sound, propext
GP/Scheme.lean	74	public	GP.Scheme.cA	1	Classical.choice, Quot.sound, propext
GP/Scheme.lean	82	public	GP.Scheme.cR	1	Classical.choice, Quot.sound, propext
GP/Scheme.lean	91	public	GP.Scheme.cD	1	Classical.choice, Quot.sound, propext
GP/Scheme.lean	94	public	GP.Scheme.closedAll	1	Classical.choice, Quot.sound, propext
GP/Scheme.lean	100	public	GP.Scheme.closedValid	1	Classical.choice, Quot.sound, propext
GP/Scheme.lean	142	public	GP.compact_scores	1	Classical.choice, Quot.sound, propext
GP/Scheme.lean	149	public	GP.of_mem_scores	1	Classical.choice, Quot.sound, propext
GP/Select.lean	16	public	GP.compact_winner	1	Classical.choice, Quot.sound, propext
GP/Select.lean	45	public	GP.score_bound	1	Classical.choice, Quot.sound, propext
GP/Select.lean	54	public	GP.Trial.Valid.represent	1	Classical.choice, Quot.sound, propext
GP/Select.lean	67	public	GP.Trial.compete	1	Classical.choice, Quot.sound, propext
GP/Select.lean	94	public	GP.Trial.exists_best	1	Classical.choice, Quot.sound, propext
GP/Standard.lean	23	public	GP.Standard.weight_mk	0	Classical.choice, Quot.sound, propext
GP/Standard.lean	39	public	GP.Standard.forget_injective	0	Classical.choice, Quot.sound, propext
GP/Standard.lean	48	public	GP.Standard.graph_edges	0	Classical.choice, Quot.sound, propext
GP/Standard.lean	67	public	GP.Standard.graph_card	0	Classical.choice, Quot.sound, propext
GP/Standard.lean	70	public	GP.Standard.graph_length	0	Classical.choice, Quot.sound, propext
GP/Standard.lean	75	public	GP.Standard.graph_reachable	0	Classical.choice, Quot.sound, propext
GP/Standard.lean	85	public	GP.Standard.graph_isTree	0	Classical.choice, Quot.sound, propext
GP/Standard.lean	99	public	GP.Standard.directions_adj	0	Classical.choice, Quot.sound, propext
GP/Standard.lean	110	public	GP.Standard.directions_connected	0	Classical.choice, Quot.sound, propext
GP/Standard.lean	122	public	GP.Standard.represent	0	Classical.choice, Quot.sound, propext
GP/Standard.lean	142	public	GP.Standard.lengths_eq	0	Classical.choice, Quot.sound, propext
GP/Standard.lean	155	public	GP.Standard.M_isLeast	0	Classical.choice, Quot.sound, propext
GP/Star.lean	15	public	GP.arm_norm	1	Classical.choice, Quot.sound, propext
GP/Star.lean	20	public	GP.arm_smul	1	Classical.choice, Quot.sound, propext
GP/Star.lean	23	public	GP.arm_step	1	Classical.choice, Quot.sound, propext
GP/Star.lean	40	public	GP.arms_obtuse	1	Classical.choice, Quot.sound, propext
GP/Star.lean	66	public	GP.unit_triple_balance	1	Classical.choice, Quot.sound, propext
GP/Star.lean	80	public	GP.arm_pair_independent	1	Classical.choice, Quot.sound, propext
GP/Star.lean	98	private	_private.GP.Star.0.GP.triple_strict	1	Classical.choice, Quot.sound, propext
GP/Star.lean	119	public	GP.star	1	Classical.choice, Quot.sound, propext
GP/Surgery.lean	16	public	GP.Ends.remap	1	Classical.choice, Quot.sound, propext
GP/Surgery.lean	22	public	GP.Linked.remap	1	Classical.choice, Quot.sound, propext
GP/Surgery.lean	30	public	GP.total_remap_le	1	Classical.choice, Quot.sound, propext
GP/Surgery.lean	35	public	GP.total_remap	1	Classical.choice, Quot.sound, propext
GP/Surgery.lean	47	public	GP.GTree.star	1	Classical.choice, Quot.sound, propext
GP/Surgery.lean	92	public	GP.crush_image	1	Classical.choice, Quot.sound, propext
GP/Surgery.lean	104	public	GP.collapse	1	Classical.choice, Quot.sound, propext
GP/Surgery.lean	113	public	GP.collapse_coincident	1	Classical.choice, Quot.sound, propext
GP/Surgery.lean	123	public	GP.collapse_small	1	Classical.choice, Quot.sound, propext
GP/TightMST.lean	17	public	GP.tight_iff_mst	0	Classical.choice, Quot.sound, propext
GP/TightMST.lean	59	public	GP.tight_iff_standard	0	Classical.choice, Quot.sound, propext
GP/Trim.lean	21	public	GP.Pin.Valid.normPin	1	Classical.choice, Quot.sound, propext
GP/Trim.lean	48	public	GP.Trial.Best.trim	1	Classical.choice, Quot.sound, propext
GP/Trim.lean	78	public	GP.Trial.Valid.one_R	1	Classical.choice, Quot.sound, propext
GP/Trim.lean	86	public	GP.Trial.Valid.two_R	1	Classical.choice, Quot.sound, propext
GP/Trim.lean	100	public	GP.Trial.Valid.few	1	Classical.choice, Quot.sound, propext
GP/Trim.lean	115	public	GP.Trial.Best.many	1	Classical.choice, Quot.sound, propext
GP/Wind.lean	20	public	GP.Wind.div_add	1	Classical.choice, Quot.sound, propext
GP/Wind.lean	27	public	GP.Wind.div_smul	1	Classical.choice, Quot.sound, propext
GP/Wind.lean	34	public	GP.Wind.div_sum	1	Classical.choice, Quot.sound, propext
GP/Wind.lean	42	public	GP.Wind.div_total	1	Classical.choice, Quot.sound, propext
GP/Wind.lean	49	public	GP.Wind.weight_add	1	Classical.choice, Quot.sound, propext
GP/Wind.lean	53	public	GP.Wind.weight_smul	1	Classical.choice, Quot.sound, propext
GP/Wind.lean	69	public	GP.Wind.weight_adjust	1	Classical.choice, Quot.sound, propext
GP/Wind.lean	83	public	GP.Wind.joins_drawing	1	Classical.choice, Quot.sound, propext
GP/Wind.lean	92	public	GP.Wind.joins_other	1	Classical.choice, Quot.sound, propext
GP/Wind.lean	112	public	GP.Wind.const_of_preconnected	1	Classical.choice, Quot.sound, propext
GP/Wind.lean	122	public	GP.Wind.vertical_pair	1	Classical.choice, Quot.sound, propext
GP/Wind.lean	143	public	GP.Wind.Chart.tag_const	1	Classical.choice, Quot.sound, propext
GP/Wind.lean	161	public	GP.Wind.Chart.jump	1	Classical.choice, Quot.sound, propext
GP/WindPlane.lean	23	public	GP.Wind.X_apply	0	Classical.choice, Quot.sound, propext
GP/WindPlane.lean	24	public	GP.Wind.Y_apply	0	Classical.choice, Quot.sound, propext
GP/WindPlane.lean	26	public	GP.Wind.ext	1	Classical.choice, Quot.sound, propext
GP/WindPlane.lean	35	public	GP.Wind.shear	1	Classical.choice, Quot.sound, propext
GP/WindPlane.lean	51	public	GP.Wind.X_vertical	1	Classical.choice, Quot.sound, propext
GP/WindPlane.lean	53	public	GP.Wind.Y_vertical	1	Classical.choice, Quot.sound, propext
GP/WindPlane.lean	63	public	GP.Wind.par_cont	1	Classical.choice, Quot.sound, propext
GP/WindPlane.lean	65	public	GP.Wind.height_cont	1	Classical.choice, Quot.sound, propext
GP/WindPlane.lean	68	public	GP.Wind.line_X	1	Classical.choice, Quot.sound, propext
GP/WindPlane.lean	73	public	GP.Wind.line_Y	1	Classical.choice, Quot.sound, propext
GP/WindPlane.lean	78	public	GP.Wind.par_line	1	Classical.choice, Quot.sound, propext
GP/WindPlane.lean	82	public	GP.Wind.height_line	1	Classical.choice, Quot.sound, propext
GP/WindPlane.lean	87	public	GP.Wind.line_of_height	1	Classical.choice, Quot.sound, propext
GP/WindPlane.lean	96	public	GP.Wind.height_push	1	Classical.choice, Quot.sound, propext
GP/WindPlane.lean	102	public	GP.Wind.height_affine	1	Classical.choice, Quot.sound, propext
GP/WindPlane.lean	108	public	GP.Wind.par_endpoint_a	1	Classical.choice, Quot.sound, propext
GP/WindPlane.lean	110	public	GP.Wind.par_endpoint_b	1	Classical.choice, Quot.sound, propext
GP/WindPlane.lean	113	public	GP.Wind.par_interior_x	1	Classical.choice, Quot.sound, propext
GP/WindPlane.lean	129	public	GP.Wind.par_exterior_x	1	Classical.choice, Quot.sound, propext
GP/WindStep.lean	25	public	GP.Wind.cut_const	1	Classical.choice, Quot.sound, propext
GP/WindStep.lean	33	public	GP.Wind.above_const	1	Classical.choice, Quot.sound, propext
GP/WindStep.lean	42	public	GP.Wind.corrected_term_const	1	Classical.choice, Quot.sound, propext
GP/WindStep.lean	51	public	GP.Wind.adjusted_const	1	Classical.choice, Quot.sound, propext
GP/WindStep.lean	73	public	GP.Wind.step_ne	1	Classical.choice, Quot.sound, propext
GP/WindStep.lean	79	public	GP.Wind.crosses_ne	1	Classical.choice, Quot.sound, propext
GP/WindStep.lean	86	public	GP.Wind.adjusted_jump	1	Classical.choice, Quot.sound, propext
GP.lean	18	public	GP.finite_superset	1	Classical.choice, Quot.sound, propext
GP.lean	28	public	GP.gilbert_pollak	1	Classical.choice, Quot.sound, propext
GP.lean	39	public	GP.plane_distance	0	Classical.choice, Quot.sound, propext
GP.lean	45	public	GP.standard_candidates	0	Classical.choice, Quot.sound, propext
GP.lean	58	public	GP.gilbert_pollak_standard	0	Classical.choice, Quot.sound, propext
GP.lean	70	public	GP.gilbert_pollak_library	0	Classical.choice, Quot.sound, propext
GP135/Geometry.lean	20	public	GP135.q_pos	1	Classical.choice, Quot.sound, propext
GP135/Geometry.lean	22	public	GP135.triangle_exists	0	Classical.choice, Quot.sound, propext
GP135/Geometry.lean	34	public	GP135.side_inside	1	Classical.choice, Quot.sound, propext
GP135/Geometry.lean	43	public	GP135.onSide_of_zero	1	Classical.choice, Quot.sound, propext
GP135/Geometry.lean	62	public	GP135.normalize_side	1	Classical.choice, Quot.sound, propext
GP135/Geometry.lean	76	public	GP135.parallel_chord	1	Classical.choice, Quot.sound, propext
GP135/Geometry.lean	126	public	GP135.affine_chord	1	Classical.choice, Quot.sound, propext
GP135/Geometry.lean	143	public	GP135.extend_apply	1	Classical.choice, Quot.sound, propext
GP135/Geometry.lean	149	public	GP135.extend_vertex	1	Classical.choice, Quot.sound, propext
GP135/Geometry.lean	155	public	GP135.extend_edge	1	Classical.choice, Quot.sound, propext
GP135/Geometry.lean	165	public	GP135.interior_chord	1	Classical.choice, Quot.sound, propext
GP135/Rules.lean	19	public	GP135.Rules.biUnion	1	Classical.choice, Quot.sound, propext
GP135/Rules.lean	43	public	GP135.extend_rules	1	Classical.choice, Quot.sound, propext
GP135/Rules.lean	66	public	GP135.extend_biUnion	1	Classical.choice, Quot.sound, propext
GP135/Tree.lean	43	public	GP135.Tree.occurrences_labels	0	Classical.choice, Quot.sound, propext
GP135/Tree.lean	63	public	GP135.Tree.exactly_once	0	Classical.choice, Quot.sound, propext
GP135/Tree.lean	71	public	GP135.Tree.point_inside	1	Classical.choice, Quot.sound, propext
GP135/Tree.lean	108	public	GP135.Tree.edge_balance	1	Classical.choice, Quot.sound, propext
GP135/Tree.lean	119	public	GP135.Tree.node_balance	1	Classical.choice, Quot.sound, propext
GP135/Tree.lean	130	public	GP135.Tree.delta_nonneg	1	Classical.choice, Quot.sound, propext
GP135/Tree.lean	139	public	GP135.Tree.edgeSum_nonneg	1	Classical.choice, Quot.sound, propext
GP135/Tree.lean	150	public	GP135.Tree.Delta_nonneg	1	Classical.choice, Quot.sound, propext
GP135/Tree.lean	157	public	GP135.Tree.nodeSum_nonneg	1	Classical.choice, Quot.sound, propext
GP135/Tree.lean	168	public	GP135.Tree.section5	1	Classical.choice, Quot.sound, propext
GP135/Tree.lean	188	public	GP135.Tree.contact_bound	1	Classical.choice, Quot.sound, propext
GP135/Tree.lean	198	public	GP135.Tree.leaf_interpolation	1	Classical.choice, Quot.sound, propext
GP135/Tree.lean	212	public	GP135.Tree.section5_boundary	1	Classical.choice, Quot.sound, propext
GP135/Witness.lean	12	public	GP135.Witness.center_coord	0	Classical.choice, Quot.sound, propext
GP135/Witness.lean	16	public	GP135.Witness.vertex_side	0	Classical.choice, Quot.sound, propext
GP135/Witness.lean	23	public	GP135.Witness.star_valid	0	Classical.choice, Quot.sound, propext
GP135/Witness.lean	42	public	GP135.Witness.K_bound	0	Classical.choice, Quot.sound, propext
GP135/Witness.lean	59	public	GP135.Witness.atom_union	0	Classical.choice, Quot.sound, propext
GP135/Witness.lean	66	public	GP135.Witness.test_rules	0	Classical.choice, Quot.sound, propext
GP135/Witness.lean	82	public	GP135.Witness.q_le_one	0	Classical.choice, Quot.sound, propext
GP135/Witness.lean	86	public	GP135.Witness.test_chord	0	Classical.choice, Quot.sound, propext
GP135/Witness.lean	117	public	GP135.Witness.star_R	0	Classical.choice, Quot.sound, propext
GP135/Witness.lean	124	public	GP135.Witness.nonvacuous	0	Classical.choice, Quot.sound, propext
```

## 4　实际交付包的解压复测

把本次交付 ZIP 解压到新目录，原始内容无本地构建产物。先核对清单中的 163 个文件和记录的 20 条命令，再仅连接固定的上游依赖并运行 `bash replay.sh build`。构建、版本核对、题面打印、非空性与正性检查均退出 0。与本轮工作目录相比，73 对本地 `.olean` 的 SHA-256 逐项相同。构建后重查交付清单仍全部通过。另将明文交接中的 99 个文件写入另一空目录，每项都与 ZIP 中原字节相同，输入检查退出 0。

### `release-test.sh`

```text
#!/usr/bin/env bash
set -euo pipefail
d=$(cat ../verify-general/latest.txt)
root=$PWD
export LEAN_NUM_THREADS=3 GP_CHECK_JOBS=3 PYTHONDONTWRITEBYTECODE=1
unset LEAN_PATH LEAN_SRC_PATH
run_check() {
  local name=$1 c=0
  shift
  echo "$name"
  {
    echo "cwd=$PWD"
    date -u +%FT%TZ
    echo -n '$'
    printf ' %q' "$@"
    echo
    "$@" || c=$?
    date -u +%FT%TZ
    echo "exit_code=$c"
  } >"$d/$name.log" 2>&1
  echo "$c" > "$d/$name.exit"
  tail -n 5 "$d/$name.log"
  if test "$c" != 0; then tail -n 18 "$d/$name.log"; exit "$c"; fi
}
cd "$d/plain"
run_check plain-inputs python3 -B audit/check_lock.py --inputs
cd "$d/GP-Ordinary"
run_check manifest sha256sum -c SHA256SUMS
run_check offline python3 -B tools/recheck.py
test ! -e .lake
mkdir .lake
ln -s "$(readlink -f "$root/.lake/packages")" .lake/packages
run_check before ls -al .lake
run_check unzipped bash replay.sh build
cd "$root"
run_check equal python3 -B audit/stage.py compare "$d/GP-Ordinary"
grep -Fx 'identical .olean digests 73/73' "$d/equal.log"
cd "$d/GP-Ordinary"
run_check after sha256sum -c SHA256SUMS
echo "Verified clean extraction and build"
```

### `release.log`

```text
plain-inputs
17d9aadd13f32cd46a270875c71831ae3d6d3f62569c2d91d9e278a9d54d0229 GP135/Witness.lean
11747086193874a25cda772fedb3dca7af650200da56de559cf337c643189e93 GP135.lean
Proof sources: 73 Source scan OK
2026-12-13T05:50:27Z
exit_code=0
manifest
tools/crosscheck.sh: OK
tools/guide.py: OK
tools/recheck.py: OK
2026-12-13T05:50:27Z
exit_code=0
offline
All checks passed: raw edge traversal, closure replays, definitions, theorem coverage, allowed axioms.
Guide verified 73 sources 700 theorems 785 anchors 771 distinct targets
Offline audit passed. Use bash replay.sh all for a fresh kernel run.
2026-12-13T05:50:32Z
exit_code=0
before
drwx------  2 agent agent 4096 Dec 13 13:50 .
drwx------ 10 agent agent 4096 Dec 13 13:50 ..
lrwxrwxrwx  1 agent agent   36 Dec 13 13:50 packages -> /workspace/work/GP135/.lake/packages
2026-12-13T05:50:32Z
exit_code=0
unzipped
2026-12-13T05:52:45Z  main-guard  started
2026-12-13T05:52:53Z  main-guard  exit_code=0
OK build
2026-12-13T05:52:53Z
exit_code=0
equal
10e302a38e3a465039ec227932a93ee91d720d94c9a805e5854e6908a4e3cc46 10e302a38e3a465039ec227932a93ee91d720d94c9a805e5854e6908a4e3cc46 .lake/build/lib/lean/GP135.olean
identical .olean digests 73/73
Source, lock, audit and input bytes identical.
2026-12-13T05:52:53Z
exit_code=0
identical .olean digests 73/73
after
tools/crosscheck.sh: OK
tools/guide.py: OK
tools/recheck.py: OK
2026-12-13T05:52:53Z
exit_code=0
Verified clean extraction and build
```

### `release.exit`

```text
0
```

### `plain-inputs.log`

```text
cwd=/workspace/work/verify-general/release-08hmo064/plain
2026-12-13T05:50:26Z
$ python3 -B audit/check_lock.py --inputs
135 28415 07142040b2576914690eb324716cbcd1669e984d7a3389c6abc1b227af84974d
178 35843 2a42b6075973d283487a9fa0217bce65e79d077d2c0d017298fae0cdfd736cc2
prior 144559 277c6b9942f87c56d3d679bba76d7b74b7654f13bd875016b7681efee9f1a952
All 76 prior payloads checked, reused verbatim: lean-toolchain, lake-manifest.json, GP135.lean, GP135/Geometry.lean, GP135/Rules.lean, GP135/Tree.lean, GP135/Witness.lean
55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea lean-toolchain
a34ffe4769c70c16ef8e6baac5e85cdf839d07395e71d2c5cebe039083da1cfe lakefile.toml
af2c0fd99eb39179aeb1302055b5af8f21dfd3e2828a61af01a9e09b38695a82 lake-manifest.json
358564158a411557bc9906dd5dee4f09d5d7d401a2946f92212737f69c51f0cd GP/Attach.lean
e0b207434675dacae3f304d8c0e979d51b8d50f1c6fb84d9bebf1697621b241f GP/Avoid.lean
10336224566c283b0705b3fb5caf66ffceebf655faee18f91f8c6643d4150416 GP/Base.lean
6f64f0b4b25194852a2d65b8aec5d9c1e0fd2aeaaeab58388f8c85464fcaba0f GP/Center.lean
1e44509d80e63a09af19de73885a35fcb3061a3aee118a3d5a9a1ac75e600830 GP/Chord.lean
b3d367aae6a000b9194703281af386eb7a1e1d3f367ade47f9122cff2776c91a GP/ChordCore.lean
81e1841cc01e4c82b22826402346aad5812ea1a791af4f0701083286299d1bff GP/ChordVertex.lean
e7a9f3906575fc49c5c52feef84d89b7b97310b23efae89cbbeff9e88c76eabc GP/Contact.lean
bfbc5edc10b0f985455956d6a18977524ed78746e91e20b7b53780286fc9edcb GP/Cut.lean
d36f0eba7a70ebfdc8935e0ce25cca8d3f7b3b1d3405f503adf0ce5f311ac1db GP/CutBranches.lean
9bc7cca9c87a9238a8ce79461e5741ca0ac36f18b0bf07186b939c39c3081c1b GP/CutFees.lean
e92ae1b7dcda3c73a517af204bebac9901a012a9b2001621bd19cd8af27b88b9 GP/CutGraph.lean
6dc0e66d42104e9f953e8e8a950d64571eb4405791185c04565121f99c15a470 GP/CutTree.lean
72ff2d7a3cad30af01cd3fd23a1bdf95c56bfcd4737274f381e3a5bdd83a4753 GP/Faces.lean
3767532999b7069a98c4cbd803512dc87bd0f1398107de708bd32e87e7a8426d GP/FacesBase.lean
c9a50a2c2358cc600a2b59ce1d2118b4c5a6d9bcd25acd92b1fb7c0d9b4d1fdf GP/FacesCount.lean
6565a744de469f42eaedc06169090592883c2297bf713706e3404a9c21cceeec GP/FacesLocal.lean
7b894c9b93e3fbe37026fa494248977c22741071b490d7e388e01bcee7fd6027 GP/FacesRank.lean
f127b2377524b808f2de5085af84e4b048c7cd3ad0ee6f1013f33e2f62d26932 GP/FacesVertex.lean
a0cb9ac886b24a7c113757e1a60e913a6ff126dda5b63d995953e6091ca7fd5f GP/Fees.lean
887f3039bc378473c1cd01e4917f243d2aad9d0c45dbadeb96f8877a41917093 GP/Fork.lean
6d081062f8a4cef8b80214d32460db8039e76b2089382e46c04d72a9b5a0930e GP/Geometric.lean
34aaabb1a46da2656fb31e470707d2aa93347f86dc618296759a8c07dbd4495a GP/GeometricInf.lean
7800a62f2a4088c023e1a34d1569572894290d047272ba07ed7403330d6b8f0a GP/Hull.lean
c90b9cf08285ee498d6f182cdb35bc223275368fecee00e46bd5b5d928572dbe GP/HullBoundary.lean
1448d7e602bf9e04cd9039d3dea6921e14e9eec9775b22be62ee73b8af619861 GP/HullPlaced.lean
b3cce67003bca52be254879bb6ae2408d59d2f2f5cf5a660543a20b70402f367 GP/HullPlane.lean
d2956147ce6c12c64d62a9b4fee7319d60958808b96e731a5d2d2134439590d9 GP/HullReduction.lean
71111a6bcdef524b5d8e68b8fc82dc4a663ca9e6352192eec753f6f947b9cde2 GP/HullSide.lean
5ae2df9dd02f3f913de743f09d29a876b4488530ccab477c298a229b7a38cb06 GP/HullTriangle.lean
73ee8ef5e048867e3883a419c4d63cefde4371048e351679d0857b7914bcb45e GP/Interior.lean
819c8796f4127fcb95a6cb1ea0376d7b7a2291a0487411992ca19f4361b2fb5f GP/InteriorBody.lean
0f6fc73c3a3c4449701f6424518798ad76069dead1eceec8acc24900fd2bbe0b GP/InteriorGraph.lean
7af55bbbe302001d7aee20d688e0e5086b35cd4717d88c309f3b12b3fbbed8d3 GP/Layers.lean
ef951a8f507bbaa61984fafd6f5a9e009383903080894be17039e6d62a9b6e78 GP/LayersIntegral.lean
7cc244e923c2fe336007e9e8e9f655f702c65c11761eb7565663c15b6bcd1d37 GP/MST.lean
d4129cd870123b985f986e4002669182d225413f0e694f891847b5e1186daa27 GP/MSTCount.lean
8473177769a76d30c3b084a9041c85c457b8b42ff6a25c775ecebfb0ced609a0 GP/MSTExchange.lean
fabb4e96d48c0e3ffc22d7f70335deb1a120c5f96f1a6ee61e4965dde71e08cb GP/MSTGraph.lean
b1afe5c960683227c642152d42e9842bb67f1444661395d8f468a14c4d3ec949 GP/MSTMinimum.lean
e8f84e232111f0470398f30768fc743a8092bd329e0b5865fdc023c8b15cd6cc GP/MSTPath.lean
9e6e3892a8a0ca3249655b32001d2982365a219404b0e0de545f59d85729ec48 GP/MSTTree.lean
5990d47d07f35ba64967515bf9c28910ab51ee25979282b5f5ac20aae381cbfe GP/Motion.lean
c6817470718658d113e696590a3c3f8af63483a80721df1b44218e3597c35a39 GP/MotionBalance.lean
28687abcdc7d4e636066ae7b416a0af840cfea9a3cc47595c1c2b1b88a693526 GP/MotionBasic.lean
3be0aa2bbb8f7198aba92857693ad83796e9830799b580a784955b7b13855135 GP/MotionReady.lean
c977f77f4cf65357ad1cbe27cdfd020518a694056d7bccb2c2bbd027e7f92158 GP/MotionSlope.lean
5e5c3efcfa9fdbaa035f8d5c7e2caa60ffd9e23cee1934e54b35476350529200 GP/MotionTrial.lean
9ca0f3e84a71cdb02a98016b58cb89f5be9bcae53b1dbe52cb32f76ed09b2374 GP/Network.lean
69bd27579b26c4d9819dc5208b170612b5ee9132823d8fb0a1b80daa5aa3b01b GP/Planar.lean
7759b6d6cc03f37bf5b3fa93657a68504a8f6b354a4b65eae3b889e93a6f8796 GP/Problem.lean
0bd3fae925859b98324dc4922f33168b7f02d728741c4c7d7092e05fac6cde1c GP/Rank.lean
3d05746050b29e1985c2fe35df90bbe07c7042e0548d41cc1068d19c80d67b9e GP/Real.lean
9d5b1b35392ffed53d7011bb252332dc17bf4a22cb75f359da4e3cdd274c65af GP/Reduce.lean
75299d3daf2dcaef12e48cd79070262e1273b285e43794d147b5c7613316b7e5 GP/Rename.lean
3f54409e454bacdebe76f7176f3d1cafaab3b6076aa76873380fad8645ec5441 GP/Rod.lean
ae7883b20a705c820e893c0deca995146866aaae908dc45f6b52b41d7611f42e GP/Scheme.lean
fffa191fd97bc01a7be69a9f2cd3708c899aaebbb5f0fe9c1cfa3414d22acb96 GP/Select.lean
7d7a3d1bbc19aca123079bb3836bd0abe0d758b7308f12c31f3b54b798ebfad9 GP/Standard.lean
f49a552e1d32e3e0ae2a5e0bb456e4adacef6229b20724d62d606e6a2601e4cd GP/Star.lean
51e4a51a30cfcdb60e9a22c7b8bd1c305d1bf222a934d0541cd422697b7d5fc1 GP/Surgery.lean
2db790b8b2e3559cb364c920245278ea4a804859126c1088efa9ca0840d87a7c GP/TightMST.lean
30be1a122605af5c77708ad9b8d05753ff0b80818042f899a00cead03822ec17 GP/Trial.lean
bcab94ef5880b56b1122e79fc2bbc95584cc369eb4e5eb50c3303d432119ef96 GP/Trim.lean
07ea4160e81ec79e2551fa40ddbb1fb7544ba984a9c3f15f4800afbc4161bc32 GP/Wind.lean
eed415fe77ee6ec6954b7f4892f6ec715c640b8dd151042a8d54c38b31fca402 GP/WindPlane.lean
d73667ab137b46a0213ce9ac840e047bf9e6fe498c79ab9fcfb50459f69a96f8 GP/WindStep.lean
cdc09cd4d53ff26e4f50902b92e08fe72334a840f13c1cc0848b0534c0809697 GP.lean
4b5bc39032093bc7c740a6f07cb70dd361a85a8f1bb0e10c70ca85b5cee7375c GP135/Geometry.lean
d8b495d22f91c20ff064518ae706ebbc9768a8cc724c1391e2cfa2c8ac9ab207 GP135/Rules.lean
69420af9cf0024fb91542a450c0dd27a549d929d7a744402ade436a98c1631fe GP135/Tree.lean
17d9aadd13f32cd46a270875c71831ae3d6d3f62569c2d91d9e278a9d54d0229 GP135/Witness.lean
11747086193874a25cda772fedb3dca7af650200da56de559cf337c643189e93 GP135.lean
Proof sources: 73 Source scan OK
2026-12-13T05:50:27Z
exit_code=0
```

### `manifest.log`

```text
cwd=/workspace/work/verify-general/release-08hmo064/GP-Ordinary
2026-12-13T05:50:27Z
$ sha256sum -c SHA256SUMS
GP.lean: OK
GP/Attach.lean: OK
GP/Avoid.lean: OK
GP/Base.lean: OK
GP/Center.lean: OK
GP/Chord.lean: OK
GP/ChordCore.lean: OK
GP/ChordVertex.lean: OK
GP/Contact.lean: OK
GP/Cut.lean: OK
GP/CutBranches.lean: OK
GP/CutFees.lean: OK
GP/CutGraph.lean: OK
GP/CutTree.lean: OK
GP/Faces.lean: OK
GP/FacesBase.lean: OK
GP/FacesCount.lean: OK
GP/FacesLocal.lean: OK
GP/FacesRank.lean: OK
GP/FacesVertex.lean: OK
GP/Fees.lean: OK
GP/Fork.lean: OK
GP/Geometric.lean: OK
GP/GeometricInf.lean: OK
GP/Hull.lean: OK
GP/HullBoundary.lean: OK
GP/HullPlaced.lean: OK
GP/HullPlane.lean: OK
GP/HullReduction.lean: OK
GP/HullSide.lean: OK
GP/HullTriangle.lean: OK
GP/Interior.lean: OK
GP/InteriorBody.lean: OK
GP/InteriorGraph.lean: OK
GP/Layers.lean: OK
GP/LayersIntegral.lean: OK
GP/MST.lean: OK
GP/MSTCount.lean: OK
GP/MSTExchange.lean: OK
GP/MSTGraph.lean: OK
GP/MSTMinimum.lean: OK
GP/MSTPath.lean: OK
GP/MSTTree.lean: OK
GP/Motion.lean: OK
GP/MotionBalance.lean: OK
GP/MotionBasic.lean: OK
GP/MotionReady.lean: OK
GP/MotionSlope.lean: OK
GP/MotionTrial.lean: OK
GP/Network.lean: OK
GP/Planar.lean: OK
GP/Problem.lean: OK
GP/Rank.lean: OK
GP/Real.lean: OK
GP/Reduce.lean: OK
GP/Rename.lean: OK
GP/Rod.lean: OK
GP/Scheme.lean: OK
GP/Select.lean: OK
GP/Standard.lean: OK
GP/Star.lean: OK
GP/Surgery.lean: OK
GP/TightMST.lean: OK
GP/Trial.lean: OK
GP/Trim.lean: OK
GP/Wind.lean: OK
GP/WindPlane.lean: OK
GP/WindStep.lean: OK
GP135.lean: OK
GP135/Geometry.lean: OK
GP135/Rules.lean: OK
GP135/Tree.lean: OK
GP135/Witness.lean: OK
Guide.html: OK
README.md: OK
audit/Check.lean: OK
audit/Dependencies.lean: OK
audit/Guard.lean: OK
audit/Replay.lean: OK
audit/Statement.lean: OK
audit/check_lock.py: OK
audit/make_checks.py: OK
audit/source_check.py: OK
audit/stage.py: OK
audit/verify.py: OK
docs/AUDIT.md: OK
docs/CHANGES.md: OK
docs/CHECKPOINTS.md: OK
docs/PROOF.md: OK
evidence/clean-closure.txt: OK
evidence/clean-everything.txt: OK
evidence/clean-project.txt: OK
evidence/crosscheck/compare.exit: OK
evidence/crosscheck/compare.log: OK
evidence/crosscheck/foundations.exit: OK
evidence/crosscheck/foundations.log: OK
evidence/crosscheck/guide.exit: OK
evidence/crosscheck/guide.log: OK
evidence/crosscheck/original.exit: OK
evidence/crosscheck/original.log: OK
evidence/driver-command.txt: OK
evidence/driver.exit: OK
evidence/driver.log: OK
evidence/index.tsv: OK
evidence/logs/clean-axioms.exit: OK
evidence/logs/clean-axioms.log: OK
evidence/logs/clean-before.exit: OK
evidence/logs/clean-before.log: OK
evidence/logs/clean-build.exit: OK
evidence/logs/clean-build.log: OK
evidence/logs/clean-closure.exit: OK
evidence/logs/clean-closure.log: OK
evidence/logs/clean-compare.exit: OK
evidence/logs/clean-compare.log: OK
evidence/logs/clean-deps.exit: OK
evidence/logs/clean-deps.log: OK
evidence/logs/clean-everything.exit: OK
evidence/logs/clean-everything.log: OK
evidence/logs/clean-guard.exit: OK
evidence/logs/clean-guard.log: OK
evidence/logs/clean-lock.exit: OK
evidence/logs/clean-lock.log: OK
evidence/logs/clean-project.exit: OK
evidence/logs/clean-project.log: OK
evidence/logs/clean-source.exit: OK
evidence/logs/clean-source.log: OK
evidence/logs/clean-stage.exit: OK
evidence/logs/clean-stage.log: OK
evidence/logs/clean-statement.exit: OK
evidence/logs/clean-statement.log: OK
evidence/logs/index.exit: OK
evidence/logs/index.log: OK
evidence/logs/inputs.exit: OK
evidence/logs/inputs.log: OK
evidence/logs/main-build.exit: OK
evidence/logs/main-build.log: OK
evidence/logs/main-guard.exit: OK
evidence/logs/main-guard.log: OK
evidence/logs/main-lock.exit: OK
evidence/logs/main-lock.log: OK
evidence/logs/main-statement.exit: OK
evidence/logs/main-statement.log: OK
evidence/logs/status.tsv: OK
evidence/logs/verify.exit: OK
evidence/logs/verify.log: OK
evidence/tables/axioms.tsv: OK
evidence/tables/compiler.tsv: OK
evidence/tables/constants.tsv: OK
evidence/tables/direct.tsv: OK
evidence/tables/imports.tsv: OK
evidence/tables/modules.txt: OK
evidence/tables/routes.tsv: OK
frozen/135.md: OK
frozen/178.md: OK
frozen/prior.md: OK
lake-manifest.json: OK
lakefile.toml: OK
lean-toolchain: OK
replay.sh: OK
tools/Foundations.lean: OK
tools/crosscheck.sh: OK
tools/guide.py: OK
tools/recheck.py: OK
2026-12-13T05:50:27Z
exit_code=0
```

### `offline.log`

```text
cwd=/workspace/work/verify-general/release-08hmo064/GP-Ordinary
2026-12-13T05:50:27Z
$ python3 -B tools/recheck.py
Files verified 163
Recorded commands verified 20 plus cross-checks
Source theorems = 700 private = 26
Modules 3603 Local modules 73 Problem imports ['Init', 'Mathlib.Analysis.InnerProductSpace.PiL2', 'Mathlib.Combinatorics.SimpleGraph.Acyclic']
Logical union 34149 local 1465 direct edges 718079 compiler-only 323
GP.gilbert_pollak closure 26739 local 1110 axioms ['Classical.choice', 'Quot.sound', 'propext']
GP.gilbert_pollak_standard closure 27521 local 1139 axioms ['Classical.choice', 'Quot.sound', 'propext']
GP.gilbert_pollak_library closure 27530 local 1148 axioms ['Classical.choice', 'Quot.sound', 'propext']
OrdinaryGilbertPollak closure 15080 local 4 axioms ['Classical.choice', 'Quot.sound', 'propext']
GP.geometric_contact closure 26658 local 1034 axioms ['Classical.choice', 'Quot.sound', 'propext']
GP.S_eq_geometric_inf closure 16216 local 98 axioms ['Classical.choice', 'Quot.sound', 'propext']
GP.Ultra.H_eq_integral closure 29583 local 42 axioms ['Classical.choice', 'Quot.sound', 'propext']
GP.Ultra.p_eq_integral closure 29588 local 44 axioms ['Classical.choice', 'Quot.sound', 'propext']
GP.Standard.M_isLeast closure 17136 local 83 axioms ['Classical.choice', 'Quot.sound', 'propext']
GP.geoUltra_H_eq_M closure 15613 local 150 axioms ['Classical.choice', 'Quot.sound', 'propext']
GP.tight_iff_standard closure 17195 local 135 axioms ['Classical.choice', 'Quot.sound', 'propext']
GP.network closure 26545 local 951 axioms ['Classical.choice', 'Quot.sound', 'propext']
GP135.Tree.section5_boundary closure 16432 local 79 axioms ['Classical.choice', 'Quot.sound', 'propext']
Required calls in main closure: 42
All source theorems 700 public 674 private 26
686 Classical.choice, Quot.sound, propext
14 Quot.sound, propext
All checks passed: raw edge traversal, closure replays, definitions, theorem coverage, allowed axioms.
Guide verified 73 sources 700 theorems 785 anchors 771 distinct targets
Offline audit passed. Use bash replay.sh all for a fresh kernel run.
2026-12-13T05:50:32Z
exit_code=0
```

### `before.log`

```text
cwd=/workspace/work/verify-general/release-08hmo064/GP-Ordinary
2026-12-13T05:50:32Z
$ ls -al .lake
total 8
drwx------  2 agent agent 4096 Dec 13 13:50 .
drwx------ 10 agent agent 4096 Dec 13 13:50 ..
lrwxrwxrwx  1 agent agent   36 Dec 13 13:50 packages -> /workspace/work/GP135/.lake/packages
2026-12-13T05:50:32Z
exit_code=0
```

### `unzipped.log`

```text
cwd=/workspace/work/verify-general/release-08hmo064/GP-Ordinary
2026-12-13T05:50:32Z
$ bash replay.sh build
Run directory: /workspace/work/verify-general/release-08hmo064/GP-Ordinary/runs/build.A8pbBbYQ
2026-12-13T05:50:32Z  inputs  started
2026-12-13T05:50:32Z  inputs  exit_code=0
2026-12-13T05:50:32Z  index  started
2026-12-13T05:50:32Z  index  exit_code=0
2026-12-13T05:50:32Z  main-build  started
2026-12-13T05:52:36Z  main-build  exit_code=0
2026-12-13T05:52:36Z  main-lock  started
2026-12-13T05:52:38Z  main-lock  exit_code=0
2026-12-13T05:52:38Z  main-statement  started
2026-12-13T05:52:45Z  main-statement  exit_code=0
2026-12-13T05:52:45Z  main-guard  started
2026-12-13T05:52:53Z  main-guard  exit_code=0
OK build
2026-12-13T05:52:53Z
exit_code=0
```

### `equal.log`

```text
cwd=/workspace/work/full
2026-12-13T05:52:53Z
$ python3 -B audit/stage.py compare /workspace/work/verify-general/release-08hmo064/GP-Ordinary
Original /workspace/work/full 
Comparison /workspace/work/verify-general/release-08hmo064/GP-Ordinary
Pinned packages /workspace/work/GP135/.lake/packages
358564158a411557bc9906dd5dee4f09d5d7d401a2946f92212737f69c51f0cd GP/Attach.lean
e0b207434675dacae3f304d8c0e979d51b8d50f1c6fb84d9bebf1697621b241f GP/Avoid.lean
10336224566c283b0705b3fb5caf66ffceebf655faee18f91f8c6643d4150416 GP/Base.lean
6f64f0b4b25194852a2d65b8aec5d9c1e0fd2aeaaeab58388f8c85464fcaba0f GP/Center.lean
1e44509d80e63a09af19de73885a35fcb3061a3aee118a3d5a9a1ac75e600830 GP/Chord.lean
b3d367aae6a000b9194703281af386eb7a1e1d3f367ade47f9122cff2776c91a GP/ChordCore.lean
81e1841cc01e4c82b22826402346aad5812ea1a791af4f0701083286299d1bff GP/ChordVertex.lean
e7a9f3906575fc49c5c52feef84d89b7b97310b23efae89cbbeff9e88c76eabc GP/Contact.lean
bfbc5edc10b0f985455956d6a18977524ed78746e91e20b7b53780286fc9edcb GP/Cut.lean
d36f0eba7a70ebfdc8935e0ce25cca8d3f7b3b1d3405f503adf0ce5f311ac1db GP/CutBranches.lean
9bc7cca9c87a9238a8ce79461e5741ca0ac36f18b0bf07186b939c39c3081c1b GP/CutFees.lean
e92ae1b7dcda3c73a517af204bebac9901a012a9b2001621bd19cd8af27b88b9 GP/CutGraph.lean
6dc0e66d42104e9f953e8e8a950d64571eb4405791185c04565121f99c15a470 GP/CutTree.lean
72ff2d7a3cad30af01cd3fd23a1bdf95c56bfcd4737274f381e3a5bdd83a4753 GP/Faces.lean
3767532999b7069a98c4cbd803512dc87bd0f1398107de708bd32e87e7a8426d GP/FacesBase.lean
c9a50a2c2358cc600a2b59ce1d2118b4c5a6d9bcd25acd92b1fb7c0d9b4d1fdf GP/FacesCount.lean
6565a744de469f42eaedc06169090592883c2297bf713706e3404a9c21cceeec GP/FacesLocal.lean
7b894c9b93e3fbe37026fa494248977c22741071b490d7e388e01bcee7fd6027 GP/FacesRank.lean
f127b2377524b808f2de5085af84e4b048c7cd3ad0ee6f1013f33e2f62d26932 GP/FacesVertex.lean
a0cb9ac886b24a7c113757e1a60e913a6ff126dda5b63d995953e6091ca7fd5f GP/Fees.lean
887f3039bc378473c1cd01e4917f243d2aad9d0c45dbadeb96f8877a41917093 GP/Fork.lean
6d081062f8a4cef8b80214d32460db8039e76b2089382e46c04d72a9b5a0930e GP/Geometric.lean
34aaabb1a46da2656fb31e470707d2aa93347f86dc618296759a8c07dbd4495a GP/GeometricInf.lean
7800a62f2a4088c023e1a34d1569572894290d047272ba07ed7403330d6b8f0a GP/Hull.lean
c90b9cf08285ee498d6f182cdb35bc223275368fecee00e46bd5b5d928572dbe GP/HullBoundary.lean
1448d7e602bf9e04cd9039d3dea6921e14e9eec9775b22be62ee73b8af619861 GP/HullPlaced.lean
b3cce67003bca52be254879bb6ae2408d59d2f2f5cf5a660543a20b70402f367 GP/HullPlane.lean
d2956147ce6c12c64d62a9b4fee7319d60958808b96e731a5d2d2134439590d9 GP/HullReduction.lean
71111a6bcdef524b5d8e68b8fc82dc4a663ca9e6352192eec753f6f947b9cde2 GP/HullSide.lean
5ae2df9dd02f3f913de743f09d29a876b4488530ccab477c298a229b7a38cb06 GP/HullTriangle.lean
73ee8ef5e048867e3883a419c4d63cefde4371048e351679d0857b7914bcb45e GP/Interior.lean
819c8796f4127fcb95a6cb1ea0376d7b7a2291a0487411992ca19f4361b2fb5f GP/InteriorBody.lean
0f6fc73c3a3c4449701f6424518798ad76069dead1eceec8acc24900fd2bbe0b GP/InteriorGraph.lean
7af55bbbe302001d7aee20d688e0e5086b35cd4717d88c309f3b12b3fbbed8d3 GP/Layers.lean
ef951a8f507bbaa61984fafd6f5a9e009383903080894be17039e6d62a9b6e78 GP/LayersIntegral.lean
7cc244e923c2fe336007e9e8e9f655f702c65c11761eb7565663c15b6bcd1d37 GP/MST.lean
d4129cd870123b985f986e4002669182d225413f0e694f891847b5e1186daa27 GP/MSTCount.lean
8473177769a76d30c3b084a9041c85c457b8b42ff6a25c775ecebfb0ced609a0 GP/MSTExchange.lean
fabb4e96d48c0e3ffc22d7f70335deb1a120c5f96f1a6ee61e4965dde71e08cb GP/MSTGraph.lean
b1afe5c960683227c642152d42e9842bb67f1444661395d8f468a14c4d3ec949 GP/MSTMinimum.lean
e8f84e232111f0470398f30768fc743a8092bd329e0b5865fdc023c8b15cd6cc GP/MSTPath.lean
9e6e3892a8a0ca3249655b32001d2982365a219404b0e0de545f59d85729ec48 GP/MSTTree.lean
5990d47d07f35ba64967515bf9c28910ab51ee25979282b5f5ac20aae381cbfe GP/Motion.lean
c6817470718658d113e696590a3c3f8af63483a80721df1b44218e3597c35a39 GP/MotionBalance.lean
28687abcdc7d4e636066ae7b416a0af840cfea9a3cc47595c1c2b1b88a693526 GP/MotionBasic.lean
3be0aa2bbb8f7198aba92857693ad83796e9830799b580a784955b7b13855135 GP/MotionReady.lean
c977f77f4cf65357ad1cbe27cdfd020518a694056d7bccb2c2bbd027e7f92158 GP/MotionSlope.lean
5e5c3efcfa9fdbaa035f8d5c7e2caa60ffd9e23cee1934e54b35476350529200 GP/MotionTrial.lean
9ca0f3e84a71cdb02a98016b58cb89f5be9bcae53b1dbe52cb32f76ed09b2374 GP/Network.lean
69bd27579b26c4d9819dc5208b170612b5ee9132823d8fb0a1b80daa5aa3b01b GP/Planar.lean
7759b6d6cc03f37bf5b3fa93657a68504a8f6b354a4b65eae3b889e93a6f8796 GP/Problem.lean
0bd3fae925859b98324dc4922f33168b7f02d728741c4c7d7092e05fac6cde1c GP/Rank.lean
3d05746050b29e1985c2fe35df90bbe07c7042e0548d41cc1068d19c80d67b9e GP/Real.lean
9d5b1b35392ffed53d7011bb252332dc17bf4a22cb75f359da4e3cdd274c65af GP/Reduce.lean
75299d3daf2dcaef12e48cd79070262e1273b285e43794d147b5c7613316b7e5 GP/Rename.lean
3f54409e454bacdebe76f7176f3d1cafaab3b6076aa76873380fad8645ec5441 GP/Rod.lean
ae7883b20a705c820e893c0deca995146866aaae908dc45f6b52b41d7611f42e GP/Scheme.lean
fffa191fd97bc01a7be69a9f2cd3708c899aaebbb5f0fe9c1cfa3414d22acb96 GP/Select.lean
7d7a3d1bbc19aca123079bb3836bd0abe0d758b7308f12c31f3b54b798ebfad9 GP/Standard.lean
f49a552e1d32e3e0ae2a5e0bb456e4adacef6229b20724d62d606e6a2601e4cd GP/Star.lean
51e4a51a30cfcdb60e9a22c7b8bd1c305d1bf222a934d0541cd422697b7d5fc1 GP/Surgery.lean
2db790b8b2e3559cb364c920245278ea4a804859126c1088efa9ca0840d87a7c GP/TightMST.lean
30be1a122605af5c77708ad9b8d05753ff0b80818042f899a00cead03822ec17 GP/Trial.lean
bcab94ef5880b56b1122e79fc2bbc95584cc369eb4e5eb50c3303d432119ef96 GP/Trim.lean
07ea4160e81ec79e2551fa40ddbb1fb7544ba984a9c3f15f4800afbc4161bc32 GP/Wind.lean
eed415fe77ee6ec6954b7f4892f6ec715c640b8dd151042a8d54c38b31fca402 GP/WindPlane.lean
d73667ab137b46a0213ce9ac840e047bf9e6fe498c79ab9fcfb50459f69a96f8 GP/WindStep.lean
cdc09cd4d53ff26e4f50902b92e08fe72334a840f13c1cc0848b0534c0809697 GP.lean
4b5bc39032093bc7c740a6f07cb70dd361a85a8f1bb0e10c70ca85b5cee7375c GP135/Geometry.lean
d8b495d22f91c20ff064518ae706ebbc9768a8cc724c1391e2cfa2c8ac9ab207 GP135/Rules.lean
69420af9cf0024fb91542a450c0dd27a549d929d7a744402ade436a98c1631fe GP135/Tree.lean
17d9aadd13f32cd46a270875c71831ae3d6d3f62569c2d91d9e278a9d54d0229 GP135/Witness.lean
11747086193874a25cda772fedb3dca7af650200da56de559cf337c643189e93 GP135.lean
55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea lean-toolchain
af2c0fd99eb39179aeb1302055b5af8f21dfd3e2828a61af01a9e09b38695a82 lake-manifest.json
a34ffe4769c70c16ef8e6baac5e85cdf839d07395e71d2c5cebe039083da1cfe lakefile.toml
c2668ad88f781f2d532ca7105d14faa00e28632109cae04ad4117f73d951d54e replay.sh
17d5fdad21726d8af437cd02dc9e981e60c23b169dbc5d3ffaf106c370101a6a audit/check_lock.py
ecf3b4127e4c4feb72e36e2888dead1161ed4e7316131a2222c7e30fa6cdfb34 audit/make_checks.py
71639066266703b98e1a86ade4525449c34a60102be495f81db2677807602a2e audit/source_check.py
7d861b5ce0c2fefab5cb739e325afbd5876fcb5c8519df965b1ba6c59d55cfaf audit/stage.py
3d8d31586fd0fb9aaa6fddf9e0f2e3c3476a09fd6f7f25c96618d8ed731b28ec audit/verify.py
9312c60cfb18555189e8536429cce65bf005d470ab0be8bf47ff425e223e4502 audit/Check.lean
2ca9fbf40ac29e61f6919a0b2661d43bdd801217319049886b42704e58a21799 audit/Dependencies.lean
ca6566d117fd91c5b3cfda83165397f0190738ba457ceefa2d9b2139d57ab774 audit/Guard.lean
385e93de0034cbe5752df1c54e2ec69ea1aef8d93fd02810302ddd2536e691ea audit/Replay.lean
7e7303ab9865fe1d593afc7dc5cbfed0f4f0c8f41630592c3eb79aaea7675a66 audit/Statement.lean
07142040b2576914690eb324716cbcd1669e984d7a3389c6abc1b227af84974d frozen/135.md
2a42b6075973d283487a9fa0217bce65e79d077d2c0d017298fae0cdfd736cc2 frozen/178.md
277c6b9942f87c56d3d679bba76d7b74b7654f13bd875016b7681efee9f1a952 frozen/prior.md
db2559204c1804fd1056b69edc2157980e60a99452f04ea748ebe4a521624783 db2559204c1804fd1056b69edc2157980e60a99452f04ea748ebe4a521624783 .lake/build/lib/lean/GP/Attach.olean
d10d34625f3d108d7d2052a26eba7014f3eef35ed690eaa73010a96b1b35b487 d10d34625f3d108d7d2052a26eba7014f3eef35ed690eaa73010a96b1b35b487 .lake/build/lib/lean/GP/Avoid.olean
34141bf97fc3129bcb19a7b2bad464557bfc83d94e111a159352c465546c6629 34141bf97fc3129bcb19a7b2bad464557bfc83d94e111a159352c465546c6629 .lake/build/lib/lean/GP/Base.olean
131955c7de78cf1eca1e8ba68ff4fbb0f2a8138bca62063dfd6eb83d542fa61d 131955c7de78cf1eca1e8ba68ff4fbb0f2a8138bca62063dfd6eb83d542fa61d .lake/build/lib/lean/GP/Center.olean
12987d9ec6d5541d6420c21debeab28d8067ca8329998c4ff192d7aae7a179f2 12987d9ec6d5541d6420c21debeab28d8067ca8329998c4ff192d7aae7a179f2 .lake/build/lib/lean/GP/Chord.olean
5eed079518e32e889e497a404992ca0bd4d0ff9d65edf765648b14d7103356b7 5eed079518e32e889e497a404992ca0bd4d0ff9d65edf765648b14d7103356b7 .lake/build/lib/lean/GP/ChordCore.olean
e01fa61f6c98b3e7ec6011231a613b94e7154e54a042c33e8e342244ce13a3c7 e01fa61f6c98b3e7ec6011231a613b94e7154e54a042c33e8e342244ce13a3c7 .lake/build/lib/lean/GP/ChordVertex.olean
e54138cc9149ce9b4c062eb1bbc88694eb41c18428fdf6d78a1a9ce6b3e0ca2b e54138cc9149ce9b4c062eb1bbc88694eb41c18428fdf6d78a1a9ce6b3e0ca2b .lake/build/lib/lean/GP/Contact.olean
34e9ce650dad403094b02e6747439365f4e61028f6123564f716ec836b3c6054 34e9ce650dad403094b02e6747439365f4e61028f6123564f716ec836b3c6054 .lake/build/lib/lean/GP/Cut.olean
e7232d361874081bd87b24d7532720d718dcaf776585b072e5e53881dd9a4ff8 e7232d361874081bd87b24d7532720d718dcaf776585b072e5e53881dd9a4ff8 .lake/build/lib/lean/GP/CutBranches.olean
811c8cb885f213673faebbd1fd4860aff99059847c2b573f95bf9ae333cc85b6 811c8cb885f213673faebbd1fd4860aff99059847c2b573f95bf9ae333cc85b6 .lake/build/lib/lean/GP/CutFees.olean
6bc6f809844423fc5f241e49a07779e4230138a87fcd7869c74d3da0f25eeffd 6bc6f809844423fc5f241e49a07779e4230138a87fcd7869c74d3da0f25eeffd .lake/build/lib/lean/GP/CutGraph.olean
d91bebbab2993c7c7dc991d920054c735b09fd94b4f52a492f40dc85d0d6e37a d91bebbab2993c7c7dc991d920054c735b09fd94b4f52a492f40dc85d0d6e37a .lake/build/lib/lean/GP/CutTree.olean
5f6fe22fb205527273ab0a05ec7accfe04d9faca73b8d0ba661e523ed41a424e 5f6fe22fb205527273ab0a05ec7accfe04d9faca73b8d0ba661e523ed41a424e .lake/build/lib/lean/GP/Faces.olean
e237e9d5a2b8a04a31ed618086c87114cabacdeb84bff77d0176f1bd455d102c e237e9d5a2b8a04a31ed618086c87114cabacdeb84bff77d0176f1bd455d102c .lake/build/lib/lean/GP/FacesBase.olean
0fd021978e3eacecf9169c6fc6ac16ef39ac36f6edbe9fd5bcaab8b2cc0aca6f 0fd021978e3eacecf9169c6fc6ac16ef39ac36f6edbe9fd5bcaab8b2cc0aca6f .lake/build/lib/lean/GP/FacesCount.olean
76bb5a176721a318c4a9ee696adb66be57893b1ee90518c0ef24ebc687df6ac2 76bb5a176721a318c4a9ee696adb66be57893b1ee90518c0ef24ebc687df6ac2 .lake/build/lib/lean/GP/FacesLocal.olean
3d6def9a4a5cea8e384fbf5924b1f41c9261056d92a4a0e876df569d5b906862 3d6def9a4a5cea8e384fbf5924b1f41c9261056d92a4a0e876df569d5b906862 .lake/build/lib/lean/GP/FacesRank.olean
44e08684e7509b36e05e0e46c6ee685582690020ddb619a8477a173552fd9b35 44e08684e7509b36e05e0e46c6ee685582690020ddb619a8477a173552fd9b35 .lake/build/lib/lean/GP/FacesVertex.olean
487c746ddbc711f0debf186fff50fa39c77d5d1f5efd59887bd0c47570d0722b 487c746ddbc711f0debf186fff50fa39c77d5d1f5efd59887bd0c47570d0722b .lake/build/lib/lean/GP/Fees.olean
96b8aa62ed3f72bfcd31c1650e953c7398d9603c499b56258e2e103b7c54b38b 96b8aa62ed3f72bfcd31c1650e953c7398d9603c499b56258e2e103b7c54b38b .lake/build/lib/lean/GP/Fork.olean
7f863b0a92c6eaff3238e6e24b655bd32a308fd1d89369c0dc0473632e47c3c7 7f863b0a92c6eaff3238e6e24b655bd32a308fd1d89369c0dc0473632e47c3c7 .lake/build/lib/lean/GP/Geometric.olean
415a47cfd9e9c571d5a3f907eea7858846a7937206a63a030d2741cc6e08d6e2 415a47cfd9e9c571d5a3f907eea7858846a7937206a63a030d2741cc6e08d6e2 .lake/build/lib/lean/GP/GeometricInf.olean
78249b2016749ef6ec31dc37a5b5ec8a72cedc3a6e30e9f47642a10e181e15c0 78249b2016749ef6ec31dc37a5b5ec8a72cedc3a6e30e9f47642a10e181e15c0 .lake/build/lib/lean/GP/Hull.olean
fd70183a6c67ad9e45f26f7f40ce3c1c9f1d84bd47a17e129b9ce263295cd9c6 fd70183a6c67ad9e45f26f7f40ce3c1c9f1d84bd47a17e129b9ce263295cd9c6 .lake/build/lib/lean/GP/HullBoundary.olean
4eb95387ce95b973a646cec24a62cde3d832b4577b69b16f49ff9b00d7b77651 4eb95387ce95b973a646cec24a62cde3d832b4577b69b16f49ff9b00d7b77651 .lake/build/lib/lean/GP/HullPlaced.olean
e1ffaaf449cf889121b9a2f45c13c17886541ac3179274be28b49fe5a56978d7 e1ffaaf449cf889121b9a2f45c13c17886541ac3179274be28b49fe5a56978d7 .lake/build/lib/lean/GP/HullPlane.olean
87b3b835e7a7d7f4bcde45448fadd96c55efb3d4a25099dda1298e5b18761874 87b3b835e7a7d7f4bcde45448fadd96c55efb3d4a25099dda1298e5b18761874 .lake/build/lib/lean/GP/HullReduction.olean
88b180e5c0069d44c8dee853424b8240cb2bb5174c2c9f30fb0423fe6f9645b6 88b180e5c0069d44c8dee853424b8240cb2bb5174c2c9f30fb0423fe6f9645b6 .lake/build/lib/lean/GP/HullSide.olean
3cfa241fcfc5fcb1105bab44590471900aa1fb3ffbca8190615736adb3264d87 3cfa241fcfc5fcb1105bab44590471900aa1fb3ffbca8190615736adb3264d87 .lake/build/lib/lean/GP/HullTriangle.olean
7f16f442eb366815a0ad92e639d811e7891b98e911c16c8da7213640858e0f6d 7f16f442eb366815a0ad92e639d811e7891b98e911c16c8da7213640858e0f6d .lake/build/lib/lean/GP/Interior.olean
203067692099f37b35fd3ee80725be4129bfc38d33eb0f5e1d7e03725a06aaea 203067692099f37b35fd3ee80725be4129bfc38d33eb0f5e1d7e03725a06aaea .lake/build/lib/lean/GP/InteriorBody.olean
47068b255617d6f1f5e962efb583a84b67310d3d62c66399fe932e993a4916e7 47068b255617d6f1f5e962efb583a84b67310d3d62c66399fe932e993a4916e7 .lake/build/lib/lean/GP/InteriorGraph.olean
1d7f294570f7fa97559c4345212c1ca9fe92b4b4b3c05c3b079fb9dedf383ed3 1d7f294570f7fa97559c4345212c1ca9fe92b4b4b3c05c3b079fb9dedf383ed3 .lake/build/lib/lean/GP/Layers.olean
31a0c3c16857ef2785e5848e3fdcb4ec7a33cfb405d275b5a65fdb4de5a5012d 31a0c3c16857ef2785e5848e3fdcb4ec7a33cfb405d275b5a65fdb4de5a5012d .lake/build/lib/lean/GP/LayersIntegral.olean
0bf359620e5c50acc655bb2e8e1511494964f72763c6b1861d16a932e416d78a 0bf359620e5c50acc655bb2e8e1511494964f72763c6b1861d16a932e416d78a .lake/build/lib/lean/GP/MST.olean
57b83ac4051f759e2e1acc6922fb341c348e9b1e1f544d26a8eb282abb0f98ae 57b83ac4051f759e2e1acc6922fb341c348e9b1e1f544d26a8eb282abb0f98ae .lake/build/lib/lean/GP/MSTCount.olean
344c3109d4f7e3abf226d90d44ee34ca1c0fe6fce2500d037affd81d2672e1bb 344c3109d4f7e3abf226d90d44ee34ca1c0fe6fce2500d037affd81d2672e1bb .lake/build/lib/lean/GP/MSTExchange.olean
137f2f4a7ce3ff25bea4dc891dd23b2c0d5abec573f5051aed495bc4985c57c7 137f2f4a7ce3ff25bea4dc891dd23b2c0d5abec573f5051aed495bc4985c57c7 .lake/build/lib/lean/GP/MSTGraph.olean
1d4d4de55f4e32c93bd01656a9de0b4c9dcd9af6c34d7053e096d867b7e75116 1d4d4de55f4e32c93bd01656a9de0b4c9dcd9af6c34d7053e096d867b7e75116 .lake/build/lib/lean/GP/MSTMinimum.olean
2fa88f569dbec71fbe03d926ce10e93f08ce9ed7811665e27880ced38ec1fe2a 2fa88f569dbec71fbe03d926ce10e93f08ce9ed7811665e27880ced38ec1fe2a .lake/build/lib/lean/GP/MSTPath.olean
60179e308859940d552c896e63ca06f813cf33e2d8fbd810de3d6107ea635ef6 60179e308859940d552c896e63ca06f813cf33e2d8fbd810de3d6107ea635ef6 .lake/build/lib/lean/GP/MSTTree.olean
3c5c1716c2039a0993218a702093185beb70ecab959c10cd9f80a1f2904c7db6 3c5c1716c2039a0993218a702093185beb70ecab959c10cd9f80a1f2904c7db6 .lake/build/lib/lean/GP/Motion.olean
c0305c3d2292a2806917be264e6b7ad765471edba3ab05f7b9298d6fae86743e c0305c3d2292a2806917be264e6b7ad765471edba3ab05f7b9298d6fae86743e .lake/build/lib/lean/GP/MotionBalance.olean
821902a8e14ff1932735a911af8aaf35b2b93225b49ea5770f88e85eba099a73 821902a8e14ff1932735a911af8aaf35b2b93225b49ea5770f88e85eba099a73 .lake/build/lib/lean/GP/MotionBasic.olean
62b51879a91bd135ac621eb19362389fd1b48bf7fa73ee367f9d90de9c59762a 62b51879a91bd135ac621eb19362389fd1b48bf7fa73ee367f9d90de9c59762a .lake/build/lib/lean/GP/MotionReady.olean
903ece445d649d580b236247d7d4d3d8c5dd7d0882571c961773241314046fbb 903ece445d649d580b236247d7d4d3d8c5dd7d0882571c961773241314046fbb .lake/build/lib/lean/GP/MotionSlope.olean
d26af7e49f84c73497214dd77db8d0e6d7b9005f164042d2f01be54e8d48f53e d26af7e49f84c73497214dd77db8d0e6d7b9005f164042d2f01be54e8d48f53e .lake/build/lib/lean/GP/MotionTrial.olean
a8822b7c54da667931489c96add2532944bb07498971ec635b93f5befdf75782 a8822b7c54da667931489c96add2532944bb07498971ec635b93f5befdf75782 .lake/build/lib/lean/GP/Network.olean
27436ee519ca98c397fc72de93c232d8abd5c26b6a01b3d033fca2cd3de6a689 27436ee519ca98c397fc72de93c232d8abd5c26b6a01b3d033fca2cd3de6a689 .lake/build/lib/lean/GP/Planar.olean
a699d347e755cb09066e8a9b32f93d99f67c4e4be18e393b91d8fd72dd9472d3 a699d347e755cb09066e8a9b32f93d99f67c4e4be18e393b91d8fd72dd9472d3 .lake/build/lib/lean/GP/Problem.olean
122a45db71adcab6af7720d043c3b9d879a72a56e7e5845471d6d18a9bfd7788 122a45db71adcab6af7720d043c3b9d879a72a56e7e5845471d6d18a9bfd7788 .lake/build/lib/lean/GP/Rank.olean
c06474b29c8279857eefb032b5f6a2b221fff9568741172740dae24b5221d3fa c06474b29c8279857eefb032b5f6a2b221fff9568741172740dae24b5221d3fa .lake/build/lib/lean/GP/Real.olean
9499a4dae46a613d4e0b4d4d5dbd541c5d12cb44c892c23e3caff8e07b1f6c18 9499a4dae46a613d4e0b4d4d5dbd541c5d12cb44c892c23e3caff8e07b1f6c18 .lake/build/lib/lean/GP/Reduce.olean
49e49d7b4290d1cdea11771c06780b40eea9dd64dbc33c5235490eb7eefafdc7 49e49d7b4290d1cdea11771c06780b40eea9dd64dbc33c5235490eb7eefafdc7 .lake/build/lib/lean/GP/Rename.olean
531c2894dea087328b8426d1428c2b0f4c1e3295c3166f0534cd101470ae29e3 531c2894dea087328b8426d1428c2b0f4c1e3295c3166f0534cd101470ae29e3 .lake/build/lib/lean/GP/Rod.olean
97d8b15726cca7755ea3715b2bb5058db8c5ab4a2798df9a44a1ff73d0c7f48f 97d8b15726cca7755ea3715b2bb5058db8c5ab4a2798df9a44a1ff73d0c7f48f .lake/build/lib/lean/GP/Scheme.olean
12a08d60ba1d8368861267874e6a35e4374e7fa79de4d727c935a210621e3a23 12a08d60ba1d8368861267874e6a35e4374e7fa79de4d727c935a210621e3a23 .lake/build/lib/lean/GP/Select.olean
4a5672907bdcb75e45c93758535565003472137edee8d96eadccf32a1e19a644 4a5672907bdcb75e45c93758535565003472137edee8d96eadccf32a1e19a644 .lake/build/lib/lean/GP/Standard.olean
2c7e0062fa2a0eae237112af4fe1c487812a651148b4c944e272ce625f88ff30 2c7e0062fa2a0eae237112af4fe1c487812a651148b4c944e272ce625f88ff30 .lake/build/lib/lean/GP/Star.olean
eb9d69aee16731ad96e6f7edfd25b724616b0f8db3b6eb89da4503e2da8c0411 eb9d69aee16731ad96e6f7edfd25b724616b0f8db3b6eb89da4503e2da8c0411 .lake/build/lib/lean/GP/Surgery.olean
7218b7e97d2de4e827b6f8718404fbd7b7391818825ad230f8d0c9cca420b092 7218b7e97d2de4e827b6f8718404fbd7b7391818825ad230f8d0c9cca420b092 .lake/build/lib/lean/GP/TightMST.olean
fe580bd3348815731e88b0168f4d6e193fd0e5cabe346d3be17ab4a3d0bea65b fe580bd3348815731e88b0168f4d6e193fd0e5cabe346d3be17ab4a3d0bea65b .lake/build/lib/lean/GP/Trial.olean
617bd39efce71012719a664783becd88a675dc47b5bba8ce50888b96aaf88ece 617bd39efce71012719a664783becd88a675dc47b5bba8ce50888b96aaf88ece .lake/build/lib/lean/GP/Trim.olean
83c91b9a6b0006e45cc896a95f2ffa66163c198ba6d9ce1084abe2e228f20f6b 83c91b9a6b0006e45cc896a95f2ffa66163c198ba6d9ce1084abe2e228f20f6b .lake/build/lib/lean/GP/Wind.olean
9de05b325f26cd2d79ceea1ddaa560004606e3eab97619511225091c35895caf 9de05b325f26cd2d79ceea1ddaa560004606e3eab97619511225091c35895caf .lake/build/lib/lean/GP/WindPlane.olean
75144ee41d24e6ca228e8ad67173089203964447cb8345d565473ce18fe4ab3a 75144ee41d24e6ca228e8ad67173089203964447cb8345d565473ce18fe4ab3a .lake/build/lib/lean/GP/WindStep.olean
0049e6280ccd1b34beb908d50b3bf0cff2a2c7028aaa8c3c6b1c3fa2194756d8 0049e6280ccd1b34beb908d50b3bf0cff2a2c7028aaa8c3c6b1c3fa2194756d8 .lake/build/lib/lean/GP.olean
6355e3c1f025d2a8d2fd0ce690a57ca56249daa8e7fc9ff7117c446c32ba41e9 6355e3c1f025d2a8d2fd0ce690a57ca56249daa8e7fc9ff7117c446c32ba41e9 .lake/build/lib/lean/GP135/Geometry.olean
47f40bb04775a0dffc4e5b7be01f96b7b6de668d7e36c532489400afa3e50cf3 47f40bb04775a0dffc4e5b7be01f96b7b6de668d7e36c532489400afa3e50cf3 .lake/build/lib/lean/GP135/Rules.olean
d2af8f56ada830154349ce01a1edde166a1b54c86290ec551aa4c00be6fc61c0 d2af8f56ada830154349ce01a1edde166a1b54c86290ec551aa4c00be6fc61c0 .lake/build/lib/lean/GP135/Tree.olean
dabb25ccea9187220a107efe426f5a28f18eb2f314be5f560cb8679bcf8aa8be dabb25ccea9187220a107efe426f5a28f18eb2f314be5f560cb8679bcf8aa8be .lake/build/lib/lean/GP135/Witness.olean
10e302a38e3a465039ec227932a93ee91d720d94c9a805e5854e6908a4e3cc46 10e302a38e3a465039ec227932a93ee91d720d94c9a805e5854e6908a4e3cc46 .lake/build/lib/lean/GP135.olean
identical .olean digests 73/73
Source, lock, audit and input bytes identical.
2026-12-13T05:52:53Z
exit_code=0
```

### `after.log`

```text
cwd=/workspace/work/verify-general/release-08hmo064/GP-Ordinary
2026-12-13T05:52:53Z
$ sha256sum -c SHA256SUMS
GP.lean: OK
GP/Attach.lean: OK
GP/Avoid.lean: OK
GP/Base.lean: OK
GP/Center.lean: OK
GP/Chord.lean: OK
GP/ChordCore.lean: OK
GP/ChordVertex.lean: OK
GP/Contact.lean: OK
GP/Cut.lean: OK
GP/CutBranches.lean: OK
GP/CutFees.lean: OK
GP/CutGraph.lean: OK
GP/CutTree.lean: OK
GP/Faces.lean: OK
GP/FacesBase.lean: OK
GP/FacesCount.lean: OK
GP/FacesLocal.lean: OK
GP/FacesRank.lean: OK
GP/FacesVertex.lean: OK
GP/Fees.lean: OK
GP/Fork.lean: OK
GP/Geometric.lean: OK
GP/GeometricInf.lean: OK
GP/Hull.lean: OK
GP/HullBoundary.lean: OK
GP/HullPlaced.lean: OK
GP/HullPlane.lean: OK
GP/HullReduction.lean: OK
GP/HullSide.lean: OK
GP/HullTriangle.lean: OK
GP/Interior.lean: OK
GP/InteriorBody.lean: OK
GP/InteriorGraph.lean: OK
GP/Layers.lean: OK
GP/LayersIntegral.lean: OK
GP/MST.lean: OK
GP/MSTCount.lean: OK
GP/MSTExchange.lean: OK
GP/MSTGraph.lean: OK
GP/MSTMinimum.lean: OK
GP/MSTPath.lean: OK
GP/MSTTree.lean: OK
GP/Motion.lean: OK
GP/MotionBalance.lean: OK
GP/MotionBasic.lean: OK
GP/MotionReady.lean: OK
GP/MotionSlope.lean: OK
GP/MotionTrial.lean: OK
GP/Network.lean: OK
GP/Planar.lean: OK
GP/Problem.lean: OK
GP/Rank.lean: OK
GP/Real.lean: OK
GP/Reduce.lean: OK
GP/Rename.lean: OK
GP/Rod.lean: OK
GP/Scheme.lean: OK
GP/Select.lean: OK
GP/Standard.lean: OK
GP/Star.lean: OK
GP/Surgery.lean: OK
GP/TightMST.lean: OK
GP/Trial.lean: OK
GP/Trim.lean: OK
GP/Wind.lean: OK
GP/WindPlane.lean: OK
GP/WindStep.lean: OK
GP135.lean: OK
GP135/Geometry.lean: OK
GP135/Rules.lean: OK
GP135/Tree.lean: OK
GP135/Witness.lean: OK
Guide.html: OK
README.md: OK
audit/Check.lean: OK
audit/Dependencies.lean: OK
audit/Guard.lean: OK
audit/Replay.lean: OK
audit/Statement.lean: OK
audit/check_lock.py: OK
audit/make_checks.py: OK
audit/source_check.py: OK
audit/stage.py: OK
audit/verify.py: OK
docs/AUDIT.md: OK
docs/CHANGES.md: OK
docs/CHECKPOINTS.md: OK
docs/PROOF.md: OK
evidence/clean-closure.txt: OK
evidence/clean-everything.txt: OK
evidence/clean-project.txt: OK
evidence/crosscheck/compare.exit: OK
evidence/crosscheck/compare.log: OK
evidence/crosscheck/foundations.exit: OK
evidence/crosscheck/foundations.log: OK
evidence/crosscheck/guide.exit: OK
evidence/crosscheck/guide.log: OK
evidence/crosscheck/original.exit: OK
evidence/crosscheck/original.log: OK
evidence/driver-command.txt: OK
evidence/driver.exit: OK
evidence/driver.log: OK
evidence/index.tsv: OK
evidence/logs/clean-axioms.exit: OK
evidence/logs/clean-axioms.log: OK
evidence/logs/clean-before.exit: OK
evidence/logs/clean-before.log: OK
evidence/logs/clean-build.exit: OK
evidence/logs/clean-build.log: OK
evidence/logs/clean-closure.exit: OK
evidence/logs/clean-closure.log: OK
evidence/logs/clean-compare.exit: OK
evidence/logs/clean-compare.log: OK
evidence/logs/clean-deps.exit: OK
evidence/logs/clean-deps.log: OK
evidence/logs/clean-everything.exit: OK
evidence/logs/clean-everything.log: OK
evidence/logs/clean-guard.exit: OK
evidence/logs/clean-guard.log: OK
evidence/logs/clean-lock.exit: OK
evidence/logs/clean-lock.log: OK
evidence/logs/clean-project.exit: OK
evidence/logs/clean-project.log: OK
evidence/logs/clean-source.exit: OK
evidence/logs/clean-source.log: OK
evidence/logs/clean-stage.exit: OK
evidence/logs/clean-stage.log: OK
evidence/logs/clean-statement.exit: OK
evidence/logs/clean-statement.log: OK
evidence/logs/index.exit: OK
evidence/logs/index.log: OK
evidence/logs/inputs.exit: OK
evidence/logs/inputs.log: OK
evidence/logs/main-build.exit: OK
evidence/logs/main-build.log: OK
evidence/logs/main-guard.exit: OK
evidence/logs/main-guard.log: OK
evidence/logs/main-lock.exit: OK
evidence/logs/main-lock.log: OK
evidence/logs/main-statement.exit: OK
evidence/logs/main-statement.log: OK
evidence/logs/status.tsv: OK
evidence/logs/verify.exit: OK
evidence/logs/verify.log: OK
evidence/tables/axioms.tsv: OK
evidence/tables/compiler.tsv: OK
evidence/tables/constants.tsv: OK
evidence/tables/direct.tsv: OK
evidence/tables/imports.tsv: OK
evidence/tables/modules.txt: OK
evidence/tables/routes.tsv: OK
frozen/135.md: OK
frozen/178.md: OK
frozen/prior.md: OK
lake-manifest.json: OK
lakefile.toml: OK
lean-toolchain: OK
replay.sh: OK
tools/Foundations.lean: OK
tools/crosscheck.sh: OK
tools/guide.py: OK
tools/recheck.py: OK
2026-12-13T05:52:53Z
exit_code=0
```

### `status.tsv`

```text
step	exit	start_utc	end_utc	command
inputs	0	2026-12-13T05:50:32Z	2026-12-13T05:50:32Z	python3 audit/check_lock.py --inputs 
index	0	2026-12-13T05:50:32Z	2026-12-13T05:50:32Z	python3 audit/make_checks.py --index /workspace/work/verify-general/release-08hmo064/GP-Ordinary/runs/build.A8pbBbYQ/index.tsv 
main-build	0	2026-12-13T05:50:32Z	2026-12-13T05:52:36Z	lake build 
main-lock	0	2026-12-13T05:52:36Z	2026-12-13T05:52:38Z	python3 audit/check_lock.py 
main-statement	0	2026-12-13T05:52:38Z	2026-12-13T05:52:45Z	lake env lean --trust=0 -DwarningAsError=true audit/Statement.lean 
main-guard	0	2026-12-13T05:52:45Z	2026-12-13T05:52:53Z	lake env lean --trust=0 -DwarningAsError=true audit/Guard.lean 
```

### `main-build.log`

```text
cwd=/workspace/work/verify-general/release-08hmo064/GP-Ordinary
start=2026-12-13T05:50:32Z
$ lake build 
✔ [2270/2344] Built GP.Problem
✔ [2271/2344] Built GP135.Geometry
✔ [2272/2344] Built GP135.Rules
✔ [2273/2344] Built GP135.Tree
✔ [2274/2344] Built GP.Base
✔ [2275/2344] Built GP135.Witness
✔ [2276/2344] Built GP.FacesBase
✔ [2277/2344] Built GP.Layers
✔ [2278/2344] Built GP.Star
✔ [2279/2344] Built GP.Planar
✔ [2280/2344] Built GP.MSTTree
✔ [2281/2344] Built GP.Trial
✔ [2282/2344] Built GP135
✔ [2284/2344] Built GP.Fees
✔ [2285/2344] Built GP.WindPlane
✔ [2286/2344] Built GP.MSTGraph
✔ [2287/2344] Built GP.ChordVertex
✔ [2288/2344] Built GP.HullPlane
✔ [2289/2344] Built GP.InteriorGraph
✔ [2290/2344] Built GP.MotionBasic
✔ [2291/2344] Built GP.LayersIntegral
✔ [2292/2344] Built GP.WindStep
✔ [2293/2344] Built GP.Rod
✔ [2294/2344] Built GP.CutGraph
✔ [2295/2344] Built GP.MSTMinimum
✔ [2296/2344] Built GP.ChordCore
✔ [2297/2344] Built GP.HullSide
✔ [2298/2344] Built GP.MotionTrial
✔ [2299/2344] Built GP.InteriorBody
✔ [2300/2344] Built GP.Geometric
✔ [2301/2344] Built GP.Wind
✔ [2302/2344] Built GP.CutBranches
✔ [2303/2344] Built GP.Surgery
✔ [2304/2344] Built GP.Standard
✔ [2305/2344] Built GP.MSTPath
✔ [2306/2344] Built GP.Chord
✔ [2307/2344] Built GP.HullBoundary
✔ [2308/2344] Built GP.MotionReady
✔ [2309/2344] Built GP.Interior
✔ [2310/2344] Built GP.GeometricInf
✔ [2311/2344] Built GP.Reduce
✔ [2312/2344] Built GP.FacesLocal
✔ [2313/2344] Built GP.Rename
✔ [2314/2344] Built GP.MSTExchange
✔ [2315/2344] Built GP.CutFees
✔ [2316/2344] Built GP.HullPlaced
✔ [2317/2344] Built GP.HullTriangle
✔ [2318/2344] Built GP.Trim
✔ [2319/2344] Built GP.Fork
✔ [2320/2344] Built GP.Rank
✔ [2321/2344] Built GP.Scheme
✔ [2322/2344] Built GP.Attach
✔ [2323/2344] Built GP.FacesVertex
✔ [2324/2344] Built GP.MSTCount
✔ [2325/2344] Built GP.CutTree
✔ [2326/2344] Built GP.Cut
✔ [2327/2344] Built GP.Center
✔ [2328/2344] Built GP.Motion
✔ [2329/2344] Built GP.FacesCount
✔ [2330/2344] Built GP.MST
✔ [2331/2344] Built GP.Select
✔ [2332/2344] Built GP.Avoid
✔ [2333/2344] Built GP.TightMST
✔ [2334/2344] Built GP.FacesRank
✔ [2335/2344] Built GP.MotionBalance
✔ [2336/2344] Built GP.Real
✔ [2337/2344] Built GP.Faces
✔ [2338/2344] Built GP.MotionSlope
✔ [2339/2344] Built GP.HullReduction
✔ [2340/2344] Built GP.Hull
✔ [2341/2344] Built GP.Network
✔ [2342/2344] Built GP.Contact
✔ [2343/2344] Built GP
Build completed successfully.

end=2026-12-13T05:52:36Z
exit_code=0
```

### `main-lock.log`

```text
cwd=/workspace/work/verify-general/release-08hmo064/GP-Ordinary
start=2026-12-13T05:52:36Z
$ python3 audit/check_lock.py 
135 28415 07142040b2576914690eb324716cbcd1669e984d7a3389c6abc1b227af84974d
178 35843 2a42b6075973d283487a9fa0217bce65e79d077d2c0d017298fae0cdfd736cc2
prior 144559 277c6b9942f87c56d3d679bba76d7b74b7654f13bd875016b7681efee9f1a952
All 76 prior payloads checked, reused verbatim: lean-toolchain, lake-manifest.json, GP135.lean, GP135/Geometry.lean, GP135/Rules.lean, GP135/Tree.lean, GP135/Witness.lean
55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea lean-toolchain
a34ffe4769c70c16ef8e6baac5e85cdf839d07395e71d2c5cebe039083da1cfe lakefile.toml
af2c0fd99eb39179aeb1302055b5af8f21dfd3e2828a61af01a9e09b38695a82 lake-manifest.json
358564158a411557bc9906dd5dee4f09d5d7d401a2946f92212737f69c51f0cd GP/Attach.lean
e0b207434675dacae3f304d8c0e979d51b8d50f1c6fb84d9bebf1697621b241f GP/Avoid.lean
10336224566c283b0705b3fb5caf66ffceebf655faee18f91f8c6643d4150416 GP/Base.lean
6f64f0b4b25194852a2d65b8aec5d9c1e0fd2aeaaeab58388f8c85464fcaba0f GP/Center.lean
1e44509d80e63a09af19de73885a35fcb3061a3aee118a3d5a9a1ac75e600830 GP/Chord.lean
b3d367aae6a000b9194703281af386eb7a1e1d3f367ade47f9122cff2776c91a GP/ChordCore.lean
81e1841cc01e4c82b22826402346aad5812ea1a791af4f0701083286299d1bff GP/ChordVertex.lean
e7a9f3906575fc49c5c52feef84d89b7b97310b23efae89cbbeff9e88c76eabc GP/Contact.lean
bfbc5edc10b0f985455956d6a18977524ed78746e91e20b7b53780286fc9edcb GP/Cut.lean
d36f0eba7a70ebfdc8935e0ce25cca8d3f7b3b1d3405f503adf0ce5f311ac1db GP/CutBranches.lean
9bc7cca9c87a9238a8ce79461e5741ca0ac36f18b0bf07186b939c39c3081c1b GP/CutFees.lean
e92ae1b7dcda3c73a517af204bebac9901a012a9b2001621bd19cd8af27b88b9 GP/CutGraph.lean
6dc0e66d42104e9f953e8e8a950d64571eb4405791185c04565121f99c15a470 GP/CutTree.lean
72ff2d7a3cad30af01cd3fd23a1bdf95c56bfcd4737274f381e3a5bdd83a4753 GP/Faces.lean
3767532999b7069a98c4cbd803512dc87bd0f1398107de708bd32e87e7a8426d GP/FacesBase.lean
c9a50a2c2358cc600a2b59ce1d2118b4c5a6d9bcd25acd92b1fb7c0d9b4d1fdf GP/FacesCount.lean
6565a744de469f42eaedc06169090592883c2297bf713706e3404a9c21cceeec GP/FacesLocal.lean
7b894c9b93e3fbe37026fa494248977c22741071b490d7e388e01bcee7fd6027 GP/FacesRank.lean
f127b2377524b808f2de5085af84e4b048c7cd3ad0ee6f1013f33e2f62d26932 GP/FacesVertex.lean
a0cb9ac886b24a7c113757e1a60e913a6ff126dda5b63d995953e6091ca7fd5f GP/Fees.lean
887f3039bc378473c1cd01e4917f243d2aad9d0c45dbadeb96f8877a41917093 GP/Fork.lean
6d081062f8a4cef8b80214d32460db8039e76b2089382e46c04d72a9b5a0930e GP/Geometric.lean
34aaabb1a46da2656fb31e470707d2aa93347f86dc618296759a8c07dbd4495a GP/GeometricInf.lean
7800a62f2a4088c023e1a34d1569572894290d047272ba07ed7403330d6b8f0a GP/Hull.lean
c90b9cf08285ee498d6f182cdb35bc223275368fecee00e46bd5b5d928572dbe GP/HullBoundary.lean
1448d7e602bf9e04cd9039d3dea6921e14e9eec9775b22be62ee73b8af619861 GP/HullPlaced.lean
b3cce67003bca52be254879bb6ae2408d59d2f2f5cf5a660543a20b70402f367 GP/HullPlane.lean
d2956147ce6c12c64d62a9b4fee7319d60958808b96e731a5d2d2134439590d9 GP/HullReduction.lean
71111a6bcdef524b5d8e68b8fc82dc4a663ca9e6352192eec753f6f947b9cde2 GP/HullSide.lean
5ae2df9dd02f3f913de743f09d29a876b4488530ccab477c298a229b7a38cb06 GP/HullTriangle.lean
73ee8ef5e048867e3883a419c4d63cefde4371048e351679d0857b7914bcb45e GP/Interior.lean
819c8796f4127fcb95a6cb1ea0376d7b7a2291a0487411992ca19f4361b2fb5f GP/InteriorBody.lean
0f6fc73c3a3c4449701f6424518798ad76069dead1eceec8acc24900fd2bbe0b GP/InteriorGraph.lean
7af55bbbe302001d7aee20d688e0e5086b35cd4717d88c309f3b12b3fbbed8d3 GP/Layers.lean
ef951a8f507bbaa61984fafd6f5a9e009383903080894be17039e6d62a9b6e78 GP/LayersIntegral.lean
7cc244e923c2fe336007e9e8e9f655f702c65c11761eb7565663c15b6bcd1d37 GP/MST.lean
d4129cd870123b985f986e4002669182d225413f0e694f891847b5e1186daa27 GP/MSTCount.lean
8473177769a76d30c3b084a9041c85c457b8b42ff6a25c775ecebfb0ced609a0 GP/MSTExchange.lean
fabb4e96d48c0e3ffc22d7f70335deb1a120c5f96f1a6ee61e4965dde71e08cb GP/MSTGraph.lean
b1afe5c960683227c642152d42e9842bb67f1444661395d8f468a14c4d3ec949 GP/MSTMinimum.lean
e8f84e232111f0470398f30768fc743a8092bd329e0b5865fdc023c8b15cd6cc GP/MSTPath.lean
9e6e3892a8a0ca3249655b32001d2982365a219404b0e0de545f59d85729ec48 GP/MSTTree.lean
5990d47d07f35ba64967515bf9c28910ab51ee25979282b5f5ac20aae381cbfe GP/Motion.lean
c6817470718658d113e696590a3c3f8af63483a80721df1b44218e3597c35a39 GP/MotionBalance.lean
28687abcdc7d4e636066ae7b416a0af840cfea9a3cc47595c1c2b1b88a693526 GP/MotionBasic.lean
3be0aa2bbb8f7198aba92857693ad83796e9830799b580a784955b7b13855135 GP/MotionReady.lean
c977f77f4cf65357ad1cbe27cdfd020518a694056d7bccb2c2bbd027e7f92158 GP/MotionSlope.lean
5e5c3efcfa9fdbaa035f8d5c7e2caa60ffd9e23cee1934e54b35476350529200 GP/MotionTrial.lean
9ca0f3e84a71cdb02a98016b58cb89f5be9bcae53b1dbe52cb32f76ed09b2374 GP/Network.lean
69bd27579b26c4d9819dc5208b170612b5ee9132823d8fb0a1b80daa5aa3b01b GP/Planar.lean
7759b6d6cc03f37bf5b3fa93657a68504a8f6b354a4b65eae3b889e93a6f8796 GP/Problem.lean
0bd3fae925859b98324dc4922f33168b7f02d728741c4c7d7092e05fac6cde1c GP/Rank.lean
3d05746050b29e1985c2fe35df90bbe07c7042e0548d41cc1068d19c80d67b9e GP/Real.lean
9d5b1b35392ffed53d7011bb252332dc17bf4a22cb75f359da4e3cdd274c65af GP/Reduce.lean
75299d3daf2dcaef12e48cd79070262e1273b285e43794d147b5c7613316b7e5 GP/Rename.lean
3f54409e454bacdebe76f7176f3d1cafaab3b6076aa76873380fad8645ec5441 GP/Rod.lean
ae7883b20a705c820e893c0deca995146866aaae908dc45f6b52b41d7611f42e GP/Scheme.lean
fffa191fd97bc01a7be69a9f2cd3708c899aaebbb5f0fe9c1cfa3414d22acb96 GP/Select.lean
7d7a3d1bbc19aca123079bb3836bd0abe0d758b7308f12c31f3b54b798ebfad9 GP/Standard.lean
f49a552e1d32e3e0ae2a5e0bb456e4adacef6229b20724d62d606e6a2601e4cd GP/Star.lean
51e4a51a30cfcdb60e9a22c7b8bd1c305d1bf222a934d0541cd422697b7d5fc1 GP/Surgery.lean
2db790b8b2e3559cb364c920245278ea4a804859126c1088efa9ca0840d87a7c GP/TightMST.lean
30be1a122605af5c77708ad9b8d05753ff0b80818042f899a00cead03822ec17 GP/Trial.lean
bcab94ef5880b56b1122e79fc2bbc95584cc369eb4e5eb50c3303d432119ef96 GP/Trim.lean
07ea4160e81ec79e2551fa40ddbb1fb7544ba984a9c3f15f4800afbc4161bc32 GP/Wind.lean
eed415fe77ee6ec6954b7f4892f6ec715c640b8dd151042a8d54c38b31fca402 GP/WindPlane.lean
d73667ab137b46a0213ce9ac840e047bf9e6fe498c79ab9fcfb50459f69a96f8 GP/WindStep.lean
cdc09cd4d53ff26e4f50902b92e08fe72334a840f13c1cc0848b0534c0809697 GP.lean
4b5bc39032093bc7c740a6f07cb70dd361a85a8f1bb0e10c70ca85b5cee7375c GP135/Geometry.lean
d8b495d22f91c20ff064518ae706ebbc9768a8cc724c1391e2cfa2c8ac9ab207 GP135/Rules.lean
69420af9cf0024fb91542a450c0dd27a549d929d7a744402ade436a98c1631fe GP135/Tree.lean
17d9aadd13f32cd46a270875c71831ae3d6d3f62569c2d91d9e278a9d54d0229 GP135/Witness.lean
11747086193874a25cda772fedb3dca7af650200da56de559cf337c643189e93 GP135.lean
Proof sources: 73 Source scan OK
Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)
Lake version 5.0.0-6caaee8 (Lean version 4.19.0)
Lean 6caaee842e9495688c1567e78c0e68dbb96942aa
Python 3.12.14 (main, Aug 25 2026, 14:00:49) [Clang 22.1.3 ]
mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b https://github.com/leanprover-community/mathlib4.git worktree = ''
mathlib manifest 5c6421b650bc87a2427a892a39e5522dc44543ca4ac1bd6e9f08d536c044a752
plausible 77e08eddc486491d7b9e470926b3dbe50319451a https://github.com/leanprover-community/plausible worktree = ''
LeanSearchClient 25078369972d295301f5a1e53c3e5850cf6d9d4c https://github.com/leanprover-community/LeanSearchClient worktree = ''
importGraph e6a9f0f5ee3ccf7443a0070f92b62f8db12ae82b https://github.com/leanprover-community/import-graph worktree = ''
proofwidgets c4919189477c3221e6a204008998b0d724f49904 https://github.com/leanprover-community/ProofWidgets4 worktree = ''
aesop 5d50b08dedd7d69b3d9b3176e0d58a23af228884 https://github.com/leanprover-community/aesop worktree = ''
Qq fa4f7f15d97591a9cf3aa7724ba371c7fc6dda02 https://github.com/leanprover-community/quote4 worktree = ''
batteries f5d04a9c4973d401c8c92500711518f7c656f034 https://github.com/leanprover-community/batteries worktree = ''
Cli 02dbd02bc00ec4916e99b04b2245b30200e200d0 https://github.com/leanprover/lean4-cli worktree = ''
Pinned Lean revision, 9 Git revisions and working trees OK

end=2026-12-13T05:52:38Z
exit_code=0
```

### `main-statement.log`

```text
cwd=/workspace/work/verify-general/release-08hmo064/GP-Ordinary
start=2026-12-13T05:52:38Z
$ lake env lean --trust=0 -DwarningAsError=true audit/Statement.lean 
@[reducible] def GP135.Plane : Type :=
EuclideanSpace ℝ (Fin 2)
def GP135.q : ℝ :=
√3 / 2
theorem GP.plane_distance : ∀ (x y : EuclideanSpace ℝ (Fin 2)), dist x y = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) :=
fun x y =>
  Eq.mpr (id (congrArg (fun _a => _a = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)) (EuclideanSpace.dist_eq x y)))
    (Eq.mpr
      (id
        (congrArg (fun _a => √_a = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2))
          (Fin.sum_univ_two fun i => dist (x i) (y i) ^ 2)))
      (of_eq_true
        (Eq.trans
          (congrArg (fun x_1 => √x_1 = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2))
            (congr (congrArg HAdd.hAdd (sq_abs (x 0 - y 0))) (sq_abs (x 1 - y 1))))
          (eq_self √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)))))
def GP.MST.Adj : {L : Type} → Finset (L × L) → L → L → Prop :=
fun {L} E a b => (a, b) ∈ E ∨ (b, a) ∈ E
inductive GP.MST.Reach : {L : Type} → Finset (L × L) → L → L → Prop
number of parameters: 2
constructors:
GP.MST.Reach.refl : ∀ {L : Type} {E : Finset (L × L)} (a : L), GP.MST.Reach E a a
GP.MST.Reach.prepend : ∀ {L : Type} {E : Finset (L × L)} {a b c : L},
  GP.MST.Adj E a b → GP.MST.Reach E b c → GP.MST.Reach E a c
def GP.MST.Connected : {L : Type} → Finset L → Finset (L × L) → Prop :=
fun {L} v E => ∀ i ∈ v, ∀ j ∈ v, GP.MST.Reach E i j
structure GP.MST.Spanning {L : Type} [DecidableEq L] (v : Finset L) (E : Finset (L × L)) : Prop
number of parameters: 4
fields:
  GP.MST.Spanning.valid : E ⊆ v ×ˢ v
  GP.MST.Spanning.conn : GP.MST.Connected v E
  GP.MST.Spanning.essential : ∀ e ∈ E, ¬GP.MST.Reach (E.erase e) e.1 e.2
constructor:
  GP.MST.Spanning.mk {L : Type} [DecidableEq L] {v : Finset L} {E : Finset (L × L)} (valid : E ⊆ v ×ˢ v)
    (conn : GP.MST.Connected v E) (essential : ∀ e ∈ E, ¬GP.MST.Reach (E.erase e) e.1 e.2) : GP.MST.Spanning v E
inductive GP.GTree : {L : Type} → [inst : DecidableEq L] → Finset L → Finset (L × L) → Prop
number of parameters: 2
constructors:
GP.GTree.single : ∀ {L : Type} [inst : DecidableEq L] (i : L), GP.GTree {i} ∅
GP.GTree.grow : ∀ {L : Type} [inst : DecidableEq L] {v : Finset L} {E : Finset (L × L)} {a b : L},
  GP.GTree v E → a ∈ v → b ∉ v → GP.GTree (insert b v) (insert (a, b) E)
def GP.MST.trees : {L : Type} → [inst : DecidableEq L] → Finset L → Finset (Finset (L × L)) :=
fun {L} [DecidableEq L] v => Finset.filter (GP.MST.Spanning v) (v ×ˢ v).powerset
def GP.MST.weight : {L : Type} → [inst : MetricSpace L] → L × L → ℝ :=
fun {L} [MetricSpace L] e => dist e.1 e.2
def GP.MST.length : {L : Type} → [inst : MetricSpace L] → Finset (L × L) → ℝ :=
fun {L} [MetricSpace L] E => ∑ e ∈ E, GP.MST.weight e
def GP.MST.minimum : {L : Type} → [inst : DecidableEq L] → [inst : MetricSpace L] → Finset L → ℝ :=
fun {L} [DecidableEq L] [MetricSpace L] v =>
  let T := Finset.image GP.MST.length (GP.MST.trees v);
  if h : T.Nonempty then T.min' h else 0
def GP.M : Finset GP135.Plane → ℝ :=
fun X => GP.MST.minimum X
def GP.candidates : Finset GP135.Plane → Set ℝ :=
fun X => {r | ∃ Y, X ⊆ Y ∧ GP.M Y = r}
def GP.S : Finset GP135.Plane → ℝ :=
fun X => sInf (GP.candidates X)
def GP.Standard.weight : {X : Finset GP135.Plane} → Sym2 { x // x ∈ X } → ℝ :=
fun {X} => Sym2.lift ⟨fun i j => dist ↑i ↑j, ⋯⟩
def GP.Standard.length : {X : Finset GP135.Plane} → SimpleGraph { x // x ∈ X } → ℝ :=
fun {X} G => ∑ e ∈ G.edgeFinset, GP.Standard.weight e
def GP.rodUnion : {ι : Type} → Finset ι → (ι → GP135.Plane) → (ι → GP135.Plane) → Set GP135.Plane :=
fun {ι} F a b => ⋃ j ∈ F, segment ℝ (a j) (b j)
def GP.geometricCandidates : Finset GP135.Plane → Set ℝ :=
fun X =>
  {c | ∃ ι F a b, IsConnected (GP.rodUnion F a b) ∧ (∀ p ∈ X, p ∈ GP.rodUnion F a b) ∧ ∑ i ∈ F, dist (a i) (b i) = c}
inductive GP.MST.Route : {L : Type} →
  [inst : DecidableEq L] → [inst : MetricSpace L] → Finset (L × L) → L → L → Finset L → ℝ → Prop
number of parameters: 4
constructors:
GP.MST.Route.stay : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : MetricSpace L] {E : Finset (L × L)} (x : L),
  GP.MST.Route E x x {x} 0
GP.MST.Route.edge : ∀ {L : Type} [inst : DecidableEq L] [inst_1 : MetricSpace L] {E : Finset (L × L)} {x y z : L}
  {V : Finset L} {w : ℝ},
  GP.MST.Adj E x y → GP.MST.Route E y z V w → x ∉ V → GP.MST.Route E x z (insert x V) (max (dist x y) w)
def GP.MST.thin : {L : Type} → [inst : MetricSpace L] → Finset (L × L) → ℝ → Finset (L × L) :=
fun {L} [MetricSpace L] E h => {e ∈ E | GP.MST.weight e ≤ h}
def GP.MST.maxima : {L : Type} → [inst : DecidableEq L] → [inst : MetricSpace L] → Finset (L × L) → L → L → Finset ℝ :=
fun {L} [DecidableEq L] [MetricSpace L] E x y => {w ∈ GP.MST.weights E | ∃ V, GP.MST.Route E x y V w}
def GP.MST.bottleneck : {L : Type} → [inst : DecidableEq L] → [inst : MetricSpace L] → Finset (L × L) → L → L → ℝ :=
fun {L} [DecidableEq L] [MetricSpace L] E x y =>
  if h : (GP.MST.maxima E x y).Nonempty then (GP.MST.maxima E x y).min' h else 0
def GP.geoUltra : (X : Finset GP135.Plane) → GP.Ultra { x // x ∈ X } :=
fun X => { d := fun i j => GP.MST.bottleneck (X ×ˢ X) ↑i ↑j, self := ⋯, symm := ⋯, pos := ⋯, tri := ⋯ }
def GP.Ultra.cls : {L : Type} → [inst : Fintype L] → GP.Ultra L → ℝ → L → Finset L :=
fun {L} [Fintype L] u h i => {j | u.d i j ≤ h}
def GP.Ultra.classes : {L : Type} → [inst : Fintype L] → [inst : DecidableEq L] → GP.Ultra L → ℝ → Finset (Finset L) :=
fun {L} [Fintype L] [DecidableEq L] u h => Finset.image (u.cls h) Finset.univ
def GP.Ultra.levels : {L : Type} → [inst : Fintype L] → GP.Ultra L → Finset ℝ :=
fun {L} [Fintype L] u => insert 0 (Finset.image (fun ij => u.d ij.1 ij.2) Finset.univ)
def GP.Ultra.layer : {L : Type} → [inst : Fintype L] → [inst : DecidableEq L] → GP.Ultra L → ℝ → ℝ :=
fun {L} [Fintype L] [DecidableEq L] u t => ↑(u.classes t).card - 1
def GP.Ultra.nextLevel : {L : Type} → [inst : Fintype L] → GP.Ultra L → ℝ → ℝ :=
fun {L} [Fintype L] u h => if hn : {r ∈ u.levels | h < r}.Nonempty then {r ∈ u.levels | h < r}.min' hn else h
def GP.Ultra.gap : {L : Type} → [inst : Fintype L] → GP.Ultra L → ℝ → ℝ :=
fun {L} [Fintype L] u h => u.nextLevel h - h
def GP.Ultra.int : {L : Type} → [inst : Fintype L] → GP.Ultra L → (ℝ → ℝ) → ℝ :=
fun {L} [Fintype L] u f => ∑ h ∈ u.levels, u.gap h * f h
def GP.Ultra.H : {L : Type} → [inst : Fintype L] → GP.Ultra L → [inst : DecidableEq L] → ℝ :=
fun {L} [Fintype L] u [DecidableEq L] => u.int u.layer
def GP.fee : {L : Type} → [inst : DecidableEq L] → Finset L → Finset L → ℝ :=
fun {L} [DecidableEq L] C B => if Disjoint C B then 0 else if C ⊆ B then 1 else 1 / 2
def GP.Ultra.charge : {L : Type} → [inst : DecidableEq L] → [inst : Fintype L] → GP.Ultra L → L → Finset L → ℝ → ℝ :=
fun {L} [DecidableEq L] [Fintype L] u i B h => ∑ C ∈ (u.classes h).erase (u.cls h i), GP.fee C B
def GP.Ultra.p : {L : Type} → [inst : DecidableEq L] → [inst : Fintype L] → GP.Ultra L → L → Finset L → ℝ :=
fun {L} [DecidableEq L] [Fintype L] u i B => -u.int (u.charge i B)
def GP.Ultra.fees : {L : Type} → [inst : DecidableEq L] → [inst_1 : Fintype L] → (u : GP.Ultra L) → GP.Fees u :=
fun {L} [DecidableEq L] [Fintype L] u => { H := u.H, p := u.p, rules := ⋯, singleton := ⋯, diff := ⋯, sharp := ⋯ }
structure GP.Fees {L : Type} [Fintype L] [DecidableEq L] (u : GP.Ultra L) : Type
number of parameters: 4
fields:
  GP.Fees.H : ℝ
  GP.Fees.p : L → Finset L → ℝ
  GP.Fees.rules : ∀ (i : L), GP135.Rules self.H (self.p i)
  GP.Fees.singleton : ∀ (i : L), self.p i {i} = 0
  GP.Fees.diff : ∀ (i j : L) (B : Finset L), |self.p i B - self.p j B| ≤ u.d i j
  GP.Fees.sharp : ∀ (i j k : L) (B : Finset L),
      u.d i j < u.d j k → self.p i B ≠ self.p j B → |self.p i B - self.p k B| ≤ u.d i j + (u.d j k - u.d i j) / 2
constructor:
  GP.Fees.mk {L : Type} [Fintype L] [DecidableEq L] {u : GP.Ultra L} (H : ℝ) (p : L → Finset L → ℝ)
    (rules : ∀ (i : L), GP135.Rules H (p i)) (singleton : ∀ (i : L), p i {i} = 0)
    (diff : ∀ (i j : L) (B : Finset L), |p i B - p j B| ≤ u.d i j)
    (sharp :
      ∀ (i j k : L) (B : Finset L),
        u.d i j < u.d j k → p i B ≠ p j B → |p i B - p k B| ≤ u.d i j + (u.d j k - u.d i j) / 2) :
    GP.Fees u
def GP.Spaced : {L : Type} → GP.Ultra L → Finset L → (L → GP135.Plane) → Prop :=
fun {L} u s x => ∀ i ∈ s, ∀ j ∈ s, u.d i j ≤ dist (x i) (x j)
def GP.Pin.Valid : {L : Type} → GP.Pin L → GP.Ultra L → Finset L → (L → GP135.Plane) → Prop :=
fun {L} P u s x => P.a ∈ s ∧ P.b ∈ s ∧ dist (x P.a) (x P.b) = u.d P.a P.b ∧ P.t ∈ Set.Icc 0 1
def GP.Pin.pt : {L : Type} → GP.Pin L → (L → GP135.Plane) → GP135.Plane :=
fun {L} P x => (AffineMap.lineMap (x P.a) (x P.b)) P.t
def GP.Pin.cost : {L : Type} →
  [inst : Fintype L] → [inst_1 : DecidableEq L] → {u : GP.Ultra L} → GP.Pin L → GP.Fees u → Finset L → ℝ :=
fun {L} [Fintype L] [DecidableEq L] {u} P f B => (1 - P.t) * f.p P.a B + P.t * f.p P.b B
def GP.Linked : {ι : Type} → Finset ι → Finset (ι × ι) → Prop :=
fun {ι} V E => ∀ (c : ι → Prop), (∀ e ∈ E, c e.1 ↔ c e.2) → ∀ i ∈ V, ∀ j ∈ V, c i ↔ c j
structure GP.Trial (L : Type) : Type
number of parameters: 1
fields:
  GP.Trial.V : Finset ℕ
  GP.Trial.E : Finset (ℕ × ℕ)
  GP.Trial.K : Finset ℕ
  GP.Trial.B : ℕ → Finset L
  GP.Trial.P : ℕ → GP.Pin L
  GP.Trial.s : Finset L
  GP.Trial.x : L → GP135.Plane
  GP.Trial.z : ℕ → GP135.Plane
constructor:
  GP.Trial.mk {L : Type} (V : Finset ℕ) (E : Finset (ℕ × ℕ)) (K : Finset ℕ) (B : ℕ → Finset L) (P : ℕ → GP.Pin L)
    (s : Finset L) (x : L → GP135.Plane) (z : ℕ → GP135.Plane) : GP.Trial L
structure GP.Trial.Valid {L : Type} (r : GP.Trial L) [Fintype L] [DecidableEq L] (u : GP.Ultra L) : Prop
number of parameters: 5
fields:
  GP.Trial.Valid.ends : GP.Ends r.V r.E
  GP.Trial.Valid.link : GP.Linked r.V r.E
  GP.Trial.Valid.sub : r.K ⊆ r.V
  GP.Trial.Valid.marked : r.K.Nonempty
  GP.Trial.Valid.groups : ∀ i ∈ r.K, (r.B i).Nonempty
  GP.Trial.Valid.disj : ∀ i ∈ r.K, ∀ j ∈ r.K, i ≠ j → Disjoint (r.B i) (r.B j)
  GP.Trial.Valid.cover : r.K.biUnion r.B = Finset.univ
  GP.Trial.Valid.spaced : GP.Spaced u r.s r.x
  GP.Trial.Valid.pin : ∀ i ∈ r.K, (r.P i).Valid u r.s r.x
  GP.Trial.Valid.placed : ∀ i ∈ r.K, r.z i = (r.P i).pt r.x
constructor:
  GP.Trial.Valid.mk {L : Type} {r : GP.Trial L} [Fintype L] [DecidableEq L] {u : GP.Ultra L} (ends : GP.Ends r.V r.E)
    (link : GP.Linked r.V r.E) (sub : r.K ⊆ r.V) (marked : r.K.Nonempty) (groups : ∀ i ∈ r.K, (r.B i).Nonempty)
    (disj : ∀ i ∈ r.K, ∀ j ∈ r.K, i ≠ j → Disjoint (r.B i) (r.B j)) (cover : r.K.biUnion r.B = Finset.univ)
    (spaced : GP.Spaced u r.s r.x) (pin : ∀ i ∈ r.K, (r.P i).Valid u r.s r.x)
    (placed : ∀ i ∈ r.K, r.z i = (r.P i).pt r.x) : r.Valid u
def GP.Trial.T : {L : Type} → GP.Trial L → ℝ :=
fun {L} r => GP.total r.E r.z
def GP.Trial.R : {L : Type} →
  GP.Trial L → [inst : Fintype L] → [inst_1 : DecidableEq L] → {u : GP.Ultra L} → GP.Fees u → ℝ :=
fun {L} r [Fintype L] [DecidableEq L] {u} f => f.H + ∑ i ∈ r.K, (r.P i).cost f (r.B i)
def GP.Trial.D : {L : Type} →
  GP.Trial L → [inst : Fintype L] → [inst_1 : DecidableEq L] → {u : GP.Ultra L} → GP.Fees u → ℝ :=
fun {L} r [Fintype L] [DecidableEq L] {u} f => GP135.q * r.R f - r.T
def GP.Trial.A : {L : Type} → GP.Trial L → GP.Ultra L → ℝ :=
fun {L} r u => ∑ i ∈ r.K, u.d (r.P i).a (r.P i).b ^ 2 * (r.P i).t * (1 - (r.P i).t)
structure GP.Trial.Best {L : Type} (r : GP.Trial L) [Fintype L] [DecidableEq L] {u : GP.Ultra L} (f : GP.Fees u) : Prop
number of parameters: 6
parents:
  GP.Trial.Best.toValid : r.Valid u
fields:
  GP.Trial.Valid.ends : GP.Ends r.V r.E
  GP.Trial.Valid.link : GP.Linked r.V r.E
  GP.Trial.Valid.sub : r.K ⊆ r.V
  GP.Trial.Valid.marked : r.K.Nonempty
  GP.Trial.Valid.groups : ∀ i ∈ r.K, (r.B i).Nonempty
  GP.Trial.Valid.disj : ∀ i ∈ r.K, ∀ j ∈ r.K, i ≠ j → Disjoint (r.B i) (r.B j)
  GP.Trial.Valid.cover : r.K.biUnion r.B = Finset.univ
  GP.Trial.Valid.spaced : GP.Spaced u r.s r.x
  GP.Trial.Valid.pin : ∀ i ∈ r.K, (r.P i).Valid u r.s r.x
  GP.Trial.Valid.placed : ∀ i ∈ r.K, r.z i = (r.P i).pt r.x
  GP.Trial.Best.bad : 0 < r.D f
  GP.Trial.Best.least : ∀ (w : GP.Trial L), w.Valid u → 0 < w.D f → r.k ≤ w.k
  GP.Trial.Best.maxD : ∀ (w : GP.Trial L), w.Valid u → w.k = r.k → w.D f ≤ r.D f
  GP.Trial.Best.minT : ∀ (w : GP.Trial L), w.Valid u → w.k = r.k → w.D f = r.D f → r.T ≤ w.T
  GP.Trial.Best.minA : ∀ (w : GP.Trial L), w.Valid u → w.k = r.k → w.D f = r.D f → w.T = r.T → r.A u ≤ w.A u
  GP.Trial.Best.minV : ∀ (w : GP.Trial L),
      w.Valid u → w.k = r.k → w.D f = r.D f → w.T = r.T → w.A u = r.A u → r.V.card ≤ w.V.card
constructor:
  GP.Trial.Best.mk {L : Type} {r : GP.Trial L} [Fintype L] [DecidableEq L] {u : GP.Ultra L} {f : GP.Fees u}
    (toValid : r.Valid u) (bad : 0 < r.D f) (least : ∀ (w : GP.Trial L), w.Valid u → 0 < w.D f → r.k ≤ w.k)
    (maxD : ∀ (w : GP.Trial L), w.Valid u → w.k = r.k → w.D f ≤ r.D f)
    (minT : ∀ (w : GP.Trial L), w.Valid u → w.k = r.k → w.D f = r.D f → r.T ≤ w.T)
    (minA : ∀ (w : GP.Trial L), w.Valid u → w.k = r.k → w.D f = r.D f → w.T = r.T → r.A u ≤ w.A u)
    (minV :
      ∀ (w : GP.Trial L), w.Valid u → w.k = r.k → w.D f = r.D f → w.T = r.T → w.A u = r.A u → r.V.card ≤ w.V.card) :
    r.Best f
field notation resolution order:
  GP.Trial.Best, GP.Trial.Valid
structure GP.Trial.Trim {L : Type} (r : GP.Trial L) : Prop
number of parameters: 2
fields:
  GP.Trial.Trim.norm : ∀ i ∈ r.K, (∃ a, r.P i = GP.Pin.vertex a) ∨ (r.P i).Open
  GP.Trial.Trim.used : ∀ a ∈ r.s, ∃ i ∈ r.K, (r.P i).a = a ∨ (r.P i).b = a
constructor:
  GP.Trial.Trim.mk {L : Type} {r : GP.Trial L} (norm : ∀ i ∈ r.K, (∃ a, r.P i = GP.Pin.vertex a) ∨ (r.P i).Open)
    (used : ∀ a ∈ r.s, ∃ i ∈ r.K, (r.P i).a = a ∨ (r.P i).b = a) : r.Trim
structure GP.Trial.Full {L : Type} (r : GP.Trial L) : Prop
number of parameters: 2
fields:
  GP.Trial.Full.many : 3 ≤ r.k
  GP.Trial.Full.pos : ∀ e ∈ r.E, r.z e.1 ≠ r.z e.2
  GP.Trial.Full.edges : r.E.card + 1 = r.V.card
  GP.Trial.Full.count : r.I.card + 2 = r.k
  GP.Trial.Full.leaf : ∀ i ∈ r.K, (GP.neighbors r.E i).card = 1
  GP.Trial.Full.inner : ∀ i ∈ r.I, (GP.neighbors r.E i).card = 3
constructor:
  GP.Trial.Full.mk {L : Type} {r : GP.Trial L} (many : 3 ≤ r.k) (pos : ∀ e ∈ r.E, r.z e.1 ≠ r.z e.2)
    (edges : r.E.card + 1 = r.V.card) (count : r.I.card + 2 = r.k) (leaf : ∀ i ∈ r.K, (GP.neighbors r.E i).card = 1)
    (inner : ∀ i ∈ r.I, (GP.neighbors r.E i).card = 3) : r.Full
def GP.Trial.TopD : {L : Type} →
  [inst : Fintype L] → [inst_1 : DecidableEq L] → {u : GP.Ultra L} → GP.Trial L → GP.Fees u → Prop :=
fun {L} [Fintype L] [DecidableEq L] {u} r f => ∀ (w : GP.Trial L), w.Valid u → w.k = r.k → w.D f ≤ r.D f
def GP.Trial.Locked : {L : Type} → GP.Trial L → Prop :=
fun {L} r =>
  ∀ (σ : ℕ → ℝ) (v : ℕ → GP135.Plane),
    r.SlideRate σ → r.Fit 0 σ v → GP.Motion.Parallel r.z v r.E → (∀ i ∈ r.K, σ i = 0) ∧ ∀ i ∈ r.V, v i = 0
def GP.Trial.Balanced : {L : Type} → GP.Trial L → Prop :=
fun {L} r => ∀ i ∈ r.I, ∑ j ∈ GP.neighbors r.E i, GP.arm (r.z i) (r.z j) = 0
def GP.TightSet : {L : Type} → GP.Ultra L → Finset L → (L → GP135.Plane) → Finset (L × L) → Prop :=
fun {L} u s x e =>
  GP.Ends s e ∧
    (∀ p ∈ e, p.1 ≠ p.2 ∧ p.swap ∉ e) ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (dist (x i) (x j) = u.d i j ↔ (i, j) ∈ e ∨ (j, i) ∈ e)
structure GP.Drawing {L : Type} (s : Finset L) (E : Finset (L × L)) (x : L → GP135.Plane) : Prop
number of parameters: 4
fields:
  GP.Drawing.inj : Set.InjOn x ↑s
  GP.Drawing.ends : ∀ e ∈ E, e.1 ∈ s ∧ e.2 ∈ s ∧ e.1 ≠ e.2
  GP.Drawing.clear : ∀ e ∈ E, ∀ i ∈ s, ∀ t ∈ Set.Ioo 0 1, (AffineMap.lineMap (x e.1) (x e.2)) t ≠ x i
  GP.Drawing.noCross : ∀ e ∈ E,
      ∀ d ∈ E,
        ∀ t ∈ Set.Ioo 0 1,
          ∀ u ∈ Set.Ioo 0 1, (AffineMap.lineMap (x e.1) (x e.2)) t = (AffineMap.lineMap (x d.1) (x d.2)) u → e = d
constructor:
  GP.Drawing.mk {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → GP135.Plane} (inj : Set.InjOn x ↑s)
    (ends : ∀ e ∈ E, e.1 ∈ s ∧ e.2 ∈ s ∧ e.1 ≠ e.2)
    (clear : ∀ e ∈ E, ∀ i ∈ s, ∀ t ∈ Set.Ioo 0 1, (AffineMap.lineMap (x e.1) (x e.2)) t ≠ x i)
    (noCross :
      ∀ e ∈ E,
        ∀ d ∈ E,
          ∀ t ∈ Set.Ioo 0 1,
            ∀ u ∈ Set.Ioo 0 1, (AffineMap.lineMap (x e.1) (x e.2)) t = (AffineMap.lineMap (x d.1) (x d.2)) u → e = d) :
    GP.Drawing s E x
def GP.Hull.wall : {L : Type} → Finset L → (L → GP135.Plane) → Finset L :=
fun {L} s x => {i ∈ s | ∃ l, l ≠ 0 ∧ ∀ j ∈ s, l (x j) ≤ l (x i)}
def GP.Hull.missing : {L : Type} → Finset L → Finset (L × L) → (L → GP135.Plane) → Finset (Sym2 L) :=
fun {L} s E x =>
  Finset.image (fun e => s(e.1, e.2)) ({e ∈ s ×ˢ s | (∃ f g, GP.Hull.Side s x f g e.1 e.2) ∧ e ∉ E ∧ e.swap ∉ E})
structure GP135.Rules.{u_1} {L : Type u_1} [Fintype L] [DecidableEq L] (H : ℝ) (p : Finset L → ℝ) : Prop
number of parameters: 5
fields:
  GP135.Rules.empty : p ∅ = 0
  GP135.Rules.nonpos : ∀ (A : Finset L), p A ≤ 0
  GP135.Rules.full : p Finset.univ = -H
  GP135.Rules.compl : ∀ (A : Finset L), p A + p (Finset.univ \ A) = -H
  GP135.Rules.union : ∀ (A B : Finset L), Disjoint A B → p A + p B ≤ p (A ∪ B)
constructor:
  GP135.Rules.mk.{u_1} {L : Type u_1} [Fintype L] [DecidableEq L] {H : ℝ} {p : Finset L → ℝ} (empty : p ∅ = 0)
    (nonpos : ∀ (A : Finset L), p A ≤ 0) (full : p Finset.univ = -H)
    (compl : ∀ (A : Finset L), p A + p (Finset.univ \ A) = -H)
    (union : ∀ (A B : Finset L), Disjoint A B → p A + p B ≤ p (A ∪ B)) : GP135.Rules H p
def GP135.BoundaryChord : GP135.Tri → (Fin 3 → ℝ) → Prop :=
fun b a =>
  ∀ (i j k l : Fin 3),
    i ≠ j →
      k ≠ l →
        ∀ t ∈ Set.Icc 0 1,
          ∀ u ∈ Set.Icc 0 1,
            GP135.q * |GP135.interp a i j t - GP135.interp a k l u| ≤ dist (GP135.edge b i j t) (GP135.edge b k l u)
def GP135.Tree.Partition.{u_1} : {L : Type u_1} → [inst : Fintype L] → [inst : DecidableEq L] → GP135.Tree L → Prop :=
fun {L} [Fintype L] [DecidableEq L] t => t.Separated ∧ t.labels = Finset.univ
def GP135.Tree.Placed.{u_1} : {L : Type u_1} → GP135.Tri → GP135.Tree L → Prop :=
fun {L} b x =>
  GP135.Tree.brecOn x fun x f =>
    (match (motive := (x : GP135.Tree L) → GP135.Tree.below x → Prop) x with
      | GP135.Tree.leaf x A => fun x_1 => GP135.OnSide b x
      | GP135.Tree.fork n x child => fun x_1 => GP135.Inside b x ∧ ∀ (i : Fin (n + 1)), x_1.1 i)
      f
def GP135.Tree.R.{u_1} : {L : Type u_1} → ℝ → GP135.Pot L → GP135.Tree L → ℝ :=
fun {L} H p t => H + GP135.Tree.leafSum p t
theorem GP.network : ∀ {L : Type} [inst : Fintype L] [inst_1 : DecidableEq L] {u : GP.Ultra L} (f : GP.Fees u)
  (r : GP.Trial L), r.Valid u → GP135.q * r.R f ≤ r.T :=
fun {L} [Fintype L] [DecidableEq L] {u} f r h =>
  Classical.byContradiction fun hbad =>
    Exists.casesOn
      (GP.Trial.exists_best r h (sub_pos.mpr (Eq.mp (Mathlib.Tactic.PushNeg.not_le_eq (GP135.q * r.R f) r.T) hbad)))
      fun z hz =>
      Exists.casesOn (GP.Trial.Best.tree hz) fun w h =>
        And.casesOn h fun hw right =>
          And.casesOn right fun ht right =>
            Exists.casesOn (GP.Trial.Best.trim hw ht) fun a h =>
              And.casesOn h fun ha right => And.casesOn right fun htrim hat => GP.Trial.Best.impossible ha htrim hat
theorem GP.finite_superset : ∀ {X Y : Finset (EuclideanSpace ℝ (Fin 2))},
  X.Nonempty → X ⊆ Y → √3 / 2 * GP.M X ≤ GP.M Y :=
fun {X Y} hX hXY =>
  Exists.casesOn (GP.M_attained (Finset.Nonempty.mono hXY hX)) fun E h =>
    And.casesOn h fun t hE =>
      Exists.casesOn (GP.terminal_trial hX hXY t) fun r h =>
        And.casesOn h fun hr right =>
          And.casesOn right fun left right =>
            And.casesOn right fun left right =>
              And.casesOn right fun left right =>
                And.casesOn right fun left right =>
                  And.casesOn right fun hR hT =>
                    let_fun h := GP.network (GP.geoUltra X).fees r hr;
                    Eq.mp (congrArg (fun _a => GP135.q * GP.M X ≤ _a) hE)
                      (Eq.mp (congrArg (fun _a => GP135.q * GP.M X ≤ _a) hT)
                        (Eq.mp (congrArg (fun _a => GP135.q * _a ≤ r.T) (GP.geoUltra_H_eq_M hX))
                          (Eq.mp (congrArg (fun _a => GP135.q * _a ≤ r.T) hR) h)))
theorem GP.gilbert_pollak : ∀ (X : Finset (EuclideanSpace ℝ (Fin 2))), 2 ≤ X.card → GP.S X ≥ √3 / 2 * GP.M X :=
fun X hX =>
  GP.le_S fun Y hXY =>
    GP.finite_superset (Finset.card_pos.mp (Decidable.byContradiction fun a => GP.gilbert_pollak._proof_1 X hX a)) hXY
theorem GP.gilbert_pollak_standard : ∀ (X : Finset (EuclideanSpace ℝ (Fin 2))),
  2 ≤ X.card →
    sInf {m | ∃ Y, X ⊆ Y ∧ IsLeast {r | ∃ G, G.IsTree ∧ GP.Standard.length G = r} m} ≥
      √3 / 2 * sInf {r | ∃ G, G.IsTree ∧ GP.Standard.length G = r} :=
fun X hX =>
  let_fun hn := Finset.card_pos.mp (Decidable.byContradiction fun a => GP.gilbert_pollak_standard._proof_1 X hX a);
  Eq.mpr
    (id
      (congrArg (fun _a => sInf _a ≥ √3 / 2 * sInf {r | ∃ G, G.IsTree ∧ GP.Standard.length G = r})
        (GP.standard_candidates X hn)))
    (Eq.mpr
      (id (congrArg (fun _a => sInf (GP.candidates X) ≥ √3 / 2 * _a) (IsLeast.csInf_eq (GP.Standard.M_isLeast hn))))
      (GP.gilbert_pollak X hX))
def OrdinaryGilbertPollak : Prop :=
∀ (X : Finset (EuclideanSpace ℝ (Fin 2))),
  2 ≤ X.card →
    let lengths := fun Y => {r | ∃ G, G.IsTree ∧ ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j => dist ↑i ↑j, ⋯⟩ e = r};
    let m := fun Y => sInf (lengths Y);
    let costs := {r | ∃ Y, X ⊆ Y ∧ m Y = r};
    (∀ (Y : Finset (EuclideanSpace ℝ (Fin 2))), X ⊆ Y → IsLeast (lengths Y) (m Y)) ∧
      costs.Nonempty ∧ BddBelow costs ∧ sInf costs ≥ √3 / 2 * m X
theorem OrdinaryGilbertPollak._proof_1 : ∀ (Y : Finset (EuclideanSpace ℝ (Fin 2))) (x x_1 : { x // x ∈ Y }),
  dist ↑x ↑x_1 = dist ↑x_1 ↑x :=
fun Y x x_1 => dist_comm ↑x ↑x_1
theorem OrdinaryGilbertPollak._proof_2 : (1 + 2).AtLeastTwo :=
instNatAtLeastTwo
theorem OrdinaryGilbertPollak._proof_3 : (0 + 2).AtLeastTwo :=
instNatAtLeastTwo
theorem GP.gilbert_pollak_library : OrdinaryGilbertPollak :=
fun X hX =>
  let lengths := fun Y => {r | ∃ G, G.IsTree ∧ GP.Standard.length G = r};
  let m := fun Y => sInf (lengths Y);
  let costs := {r | ∃ Y, X ⊆ Y ∧ m Y = r};
  let_fun hn := Finset.card_pos.mp (Decidable.byContradiction fun a => GP.gilbert_pollak_library._proof_1 X hX a);
  let_fun hleast := fun Y hy => GP.Standard.M_isLeast (Finset.Nonempty.mono hy hn);
  let_fun hm := fun Y hy => IsLeast.csInf_eq (hleast Y hy);
  let_fun hc :=
    Set.ext fun r =>
      {
        mp := fun x =>
          match x with
          | Exists.intro Y ⟨hy, he⟩ => Exists.intro Y ⟨hy, Eq.trans (Eq.symm (hm Y hy)) he⟩,
        mpr := fun x =>
          match x with
          | Exists.intro Y ⟨hy, he⟩ => Exists.intro Y ⟨hy, Eq.trans (hm Y hy) he⟩ };
  id
    ⟨fun Y hy => Eq.symm (hm Y hy) ▸ hleast Y hy,
      Eq.mpr (id (congrArg (fun _a => _a.Nonempty ∧ BddBelow _a ∧ sInf _a ≥ √3 / 2 * m X) hc))
        (Eq.mpr
          (id
            (congrArg
              (fun _a => (GP.candidates X).Nonempty ∧ BddBelow (GP.candidates X) ∧ sInf (GP.candidates X) ≥ √3 / 2 * _a)
              (hm X (Finset.Subset.refl X))))
          ⟨GP.candidates_nonempty X, ⟨GP.candidates_bddBelow X, GP.gilbert_pollak X hX⟩⟩)⟩
'GP.gilbert_pollak' depends on axioms: [propext, Classical.choice, Quot.sound]
'GP.gilbert_pollak_standard' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrdinaryGilbertPollak' depends on axioms: [propext, Classical.choice, Quot.sound]
'GP.gilbert_pollak_library' depends on axioms: [propext, Classical.choice, Quot.sound]
GP.gilbert_pollak : ∀ (X : Finset.{0} (EuclideanSpace.{0, 0} Real (Fin (@OfNat.ofNat.{0} Nat 2 (instOfNatNat 2))))),
  @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat 2 (instOfNatNat 2))
      (@Finset.card.{0} (EuclideanSpace.{0, 0} Real (Fin (@OfNat.ofNat.{0} Nat 2 (instOfNatNat 2)))) X) →
    @GE.ge.{0} Real Real.instLE (GP.S X)
      (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
        (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
          (Real.sqrt
            (@OfNat.ofNat.{0} Real 3
              (@instOfNatAtLeastTwo.{0} Real 3 Real.instNatCast
                (@instNatAtLeastTwo (@OfNat.ofNat.{0} Nat 1 (instOfNatNat 1))))))
          (@OfNat.ofNat.{0} Real 2
            (@instOfNatAtLeastTwo.{0} Real 2 Real.instNatCast
              (@instNatAtLeastTwo (@OfNat.ofNat.{0} Nat 0 (instOfNatNat 0))))))
        (GP.M X))

end=2026-12-13T05:52:45Z
exit_code=0
```

### `main-guard.log`

```text
cwd=/workspace/work/verify-general/release-08hmo064/GP-Ordinary
start=2026-12-13T05:52:45Z
$ lake env lean --trust=0 -DwarningAsError=true audit/Guard.lean 
'Audit.literal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.library' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.witness' depends on axioms: [propext, Classical.choice, Quot.sound]

end=2026-12-13T05:52:53Z
exit_code=0
```
