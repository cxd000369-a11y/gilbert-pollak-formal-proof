# 论文与 Lean 证明对照

[论文 4.1](../../paper/even/GP-199.pdf) · [依赖表](../../paper/even/DEPENDENCIES.md) · [A 与 E 题面](../../lean/GPEven/Problem.lean) · [P 题面](../../lean/GPEven/ContactProblem.lean) · [定理入口](../../lean/GPEven/Main.lean) · [TSV 索引](proof-map.tsv) · [审查处置](../../audits/even/README.md) · [复验](../../lean/audit199/README.md)

表中编号按论文，页码按 45 页 PDF。点击声明可直接查看实现。省略的命名空间是 `GP.Even.`，TSV 保留全名。每行列出核对该段的主要入口。有些纸面引理在 Lean 中拆成多条，另一些共用一个更强的有限恒等式。证明路线的变化见文末。

**怎样看验收记录。** `targets.log` 给出 55 个目标的类型及其传递公理，`definitions.log` 展开底层定义。`closure.tsv` 逐条列出声明名、所属模块和直接依赖，`membership.tsv` 按每个目标分别记录传递可达性。`map.log` 将下表所有声明与这些记录、导出文件及源码位置对应起来。下界有单独的 `lowerA`、`lowerE`，便于从终端条件开始复核，无须先接受取等分类。

<!-- begin rows -->

## 1　点集、合并树与边值

| 论文 | 页 | 核对内容 | 声明与源码行 |
| --- | --- | --- | --- |
| 基本 | 2–8 | 点集为真实欧氏坐标。所有有限超集均入下确界。正超度量、严格祖孙约束和输入题面仅依赖 mathlib。 | [`GP199.M`](../../lean/GPEven/Problem.lean#L27)<br>[`GP199.S`](../../lean/GPEven/Problem.lean#L30)<br>[`GP199.lengthOn`](../../lean/GPEven/Problem.lean#L32)<br>[`GP199.admissible`](../../lean/GPEven/Problem.lean#L69)<br>[`GP199.A`](../../lean/GPEven/Problem.lean#L118)<br>[`GP199.E`](../../lean/GPEven/Problem.lean#L128) |
| 1 | 2 | 用完整终端路径定义瓶颈。对每一棵达最小值的无向树，同时比较所有非负阈值，含并列边权。 | [`GP199.mst_threshold`](../../lean/GPEven/Interfaces.lean#L18)<br>[`GP.geoUltra_tree_path`](../../lean/GP/MST.lean#L37)<br>[`GP199.merge_weight`](../../lean/GPEven/Interfaces.lean#L43)<br>[`GP199.network_infimum`](../../lean/GPEven/Interfaces.lean#L49) |
| 层 | 2–3 | 合并节点为首现的非单点类。等高异支不交。直接孩子是极大真子类。按孩子数减一加权，证明规定距离的最小树权。 | [`GP199.merge_nodes`](../../lean/GPEven/Interfaces.lean#L64)<br>[`GP199.child_clusters`](../../lean/GPEven/Interfaces.lean#L96)<br>[`GP199.distinct_branches`](../../lean/GPEven/Interfaces.lean#L91)<br>[`GP.Ultra.node_height_cost_isLeast`](../../lean/GPEven/MergeMetric.lean#L60)<br>[`GP.Ultra.multiplicities`](../../lean/GPEven/TierCount.lean#L175) |
| 2 | 3 | 普通费可行。证明紧性、达到性、唯一性及二支严格增益。式 (1.3) 的费差由代数不等式给出。 | [`GP199.ordinary_admissible`](../../lean/GPEven/Interfaces.lean#L105)<br>[`GP.Ultra.feasible_compact`](../../lean/GPEven/ChargeCompact.lean#L103)<br>[`GP.Ultra.Feasible.cost_rms`](../../lean/GPEven/ChargeUnique.lean#L58)<br>[`GP199.optimal_prices`](../../lean/GPEven/Main.lean#L36)<br>[`GP.Ultra.Bstar_eq_iff`](../../lean/GPEven/Charge.lean#L97)<br>[`GP.Ultra.Feasible.gap`](../../lean/GPEven/Price.lean#L26) |
| 双 | 4 | 两单位类按具体节点分开。底层可变费对顶层的补偿不足，故根费取到上限。允许单点类。 | [`GP.Ultra.BinaryRoot.price_loss`](../../lean/GPEven/BinaryBound.lean#L90)<br>[`GP.Ultra.BinaryRoot.Bstar_eq`](../../lean/GPEven/BinaryBound.lean#L132)<br>[`model_Bstar`](../../lean/GPEven/ZigSuffices.lean#L53) |
| 3 | 5 | 内积为正允许零角。排除边内第三点、紧边相交及闭面内额外支撑点。 | [`strict_sight`](../../lean/GPEven/RigidAngle.lean#L9)<br>[`GP.noVertex`](../../lean/GP/Planar.lean#L89)<br>[`GP.planar`](../../lean/GP/Planar.lean#L178)<br>[`Drawn.only_vertices`](../../lean/GPEven/RigidPower.lean#L133) |
| 4 | 5 | 把普通逐类费用用到新价格超度量。三分余量逐类计算，标签始终齐全。 | [`GP.Ultra.Feasible.priced_H`](../../lean/GPEven/TierCount.lean#L188)<br>[`GP.Ultra.p_rules`](../../lean/GP/Fees.lean#L145)<br>[`Part3.triple_fee`](../../lean/GPEven/ExtOrdinary.lean#L31) |
| 5 | 6 | 两端截断，边值与表示无关。互补和消峰时保持偶表、其他组读数及总费用。 | [`edgeK_compl`](../../lean/GPEven/EdgeFeeUnique.lean#L39)<br>[`edgeF_pin_unique`](../../lean/GPEven/EdgeFeeUnique.lean#L133)<br>[`peak_deactivate`](../../lean/GPEven/EdgeFee.lean#L34)<br>[`Top.unmark`](../../lean/GPEven/MovePeak.lean#L68) |

## 2　所有组共用的面内延拓

| 论文 | 页 | 核对内容 | 声明与源码行 |
| --- | --- | --- | --- |
| 6 | 8–9 | 由同链价格推出面参数。短底两端用交换对称，顶角另证。内点全偶情形严格。 | [`GP.Ultra.Feasible.geom`](../../lean/GPEven/TierGeom.lean#L13)<br>[`Geom.params`](../../lean/GPEven/TableParams.lean#L121)<br>[`Slope.Params.shape`](../../lean/GPEven/ExtBasic.lean#L17)<br>[`Shape.reserve_A`](../../lean/GPEven/ExtBasic.lean#L174)<br>[`Shape.reserve_C`](../../lean/GPEven/ExtBasic.lean#L116) |
| 7 | 10–11 | 首拆按完整标签计算，五块修正合到同一表。逐边核对闭三角形给出的值等于原边值。 | [`JA_add_JP`](../../lean/GPEven/ExtBlocks.lean#L57)<br>[`faceF_AB`](../../lean/GPEven/ExtBoundary.lean#L59)<br>[`faceF_AC`](../../lean/GPEven/ExtBoundary.lean#L64)<br>[`faceF_BC`](../../lean/GPEven/ExtBoundary.lean#L69) |
| 8 | 12 | 在同一个分划上分析单角、双角和全部角。三分相遇只收一份允许损失。 | [`Frame.Valid.partition`](../../lean/GPEven/ExtMerge.lean#L101)<br>[`faceK_partition`](../../lean/GPEven/ExtMake.lean#L92) |
| 9 | 13 | 截断增长只沿包含链取价。在所有实际标签上选择共同的首拆及见证。 | [`Geom.D_gap`](../../lean/GPEven/TableGrowth.lean#L93)<br>[`Geom.D_pay`](../../lean/GPEven/TableGrowth.lean#L98)<br>[`Geom.D_pay3`](../../lean/GPEven/ExtThreshold.lean#L62) |
| 10 | 14 | 以首次同时遇见三组的高度支付一次损失，证面表及边表的互补、不交合并和全偶严格性。 | [`Part3.reserve_cut`](../../lean/GPEven/ExtOrdinary.lean#L86)<br>[`Part3.pay_all`](../../lean/GPEven/ExtPay.lean#L119)<br>[`face_table_merge`](../../lean/GPEven/ExtPay.lean#L135)<br>[`faceF_rules`](../../lean/GPEven/ExtRules.lean#L43)<br>[`edgeF_rules`](../../lean/GPEven/ExtRules.lean#L122)<br>[`faceF_strict_even`](../../lean/GPEven/ExtRules.lean#L50) |

## 3　斜率、严格性与逐杆求和

| 论文 | 页 | 核对内容 | 声明与源码行 |
| --- | --- | --- | --- |
| 11 | 15 | 将普通积分化为首拆价差。无角、顶角和底角的梯度均从同一个组得到。 | [`p_delta`](../../lean/GPEven/GradFee.lean#L69)<br>[`Geom.cuts`](../../lean/GPEven/GradData.lean#L63)<br>[`Geom.priceA`](../../lean/GPEven/GradPrice.lean#L102)<br>[`Geom.priceC`](../../lean/GPEven/GradPrice.lean#L114)<br>[`Geom.priceN`](../../lean/GPEven/GradPrice.lean#L121) |
| 12 | 16 | 分片线段上只留下活跃方向。按截断端点合并同一列的修正，取真实的首尾差。 | [`Slope.Walk.corners`](../../lean/GPEven/GradBlock.lean#L24)<br>[`Slope.Walk.partAP`](../../lean/GPEven/GradPieces.lean#L69)<br>[`Slope.Walk.partCdiff`](../../lean/GPEven/GradRows.lean#L70)<br>[`Slope.Walk.partAsum`](../../lean/GPEven/GradRows.lean#L58) |
| 13 | 17 | 固定低层。下界覆盖中间实高度。上界在同一条链的节点应用，保留精细扣量。 | [`Slope.D_height_low`](../../lean/GPEven/SlopeDHeight.lean#L62)<br>[`PairData.D_height_up`](../../lean/GPEven/SlopeDHeight.lean#L164)<br>[`PairData.D_height_eta`](../../lean/GPEven/SlopeDHeight.lean#L187)<br>[`Slope.Low.i_bounds`](../../lean/GPEven/GradDrop.lean#L63) |
| 14 | 18 | 固定顶层。分开两个方向的分子、放大率及弦估计，区别于引理 13 的变量。 | [`Slope.D_floor`](../../lean/GPEven/SlopeDLower.lean#L55)<br>[`Slope.D_amp`](../../lean/GPEven/SlopeDLower.lean#L68)<br>[`PairData.diff`](../../lean/GPEven/SlopeDiff.lean#L11)<br>[`Slope.Low.diff`](../../lean/GPEven/GradDrop.lean#L59) |
| 15 | 19 | 无角时分别控制单方向修正和共同最大值，回到实际坐标证明平方模严格小于一。 | [`Slope.CutBox.rect`](../../lean/GPEven/GradRect.lean#L96)<br>[`Slope.Walk.bandNone`](../../lean/GPEven/GradVoid.lean#L52)<br>[`Slope.Group.void_sq`](../../lean/GPEven/SlopeVoid.lean#L76)<br>[`Slope.Walk.rateNone`](../../lean/GPEven/GradVoid.lean#L61) |
| 16 | 20–21 | 顶角组使用提前拆分时的精细界。逐段代入实际修正并保留取等信息。 | [`Slope.Params.top_margin`](../../lean/GPEven/SlopeTop.lean#L68)<br>[`Slope.TopShift.sq`](../../lean/GPEven/SlopeTopShift.lean#L79)<br>[`Slope.Walk.rateOddC`](../../lean/GPEven/GradRateC.lean#L154) |
| 17 | 22 | 底角两个临界向量分开估计。五次多项式在切点处按平方因子分解。 | [`Slope.Params.left_defect`](../../lean/GPEven/SlopeLeft.lean#L53)<br>[`Slope.Params.right_defect`](../../lean/GPEven/SlopeRight.lean#L88)<br>[`Slope.Base.safe`](../../lean/GPEven/SlopeBase.lean#L120) |
| 18 | 23–24 | 逐行处理底角偏移的两个方向及内外段，复用顶角扣量。 | [`Slope.Offset.width`](../../lean/GPEven/SlopeRows.lean#L11)<br>[`Slope.Offset.upper`](../../lean/GPEven/SlopeRows.lean#L56)<br>[`Slope.Offset.lower`](../../lean/GPEven/SlopeRows.lean#L98)<br>[`Slope.Offset.balance`](../../lean/GPEven/SlopeBalance.lean#L109) |
| 19 | 25 | 偏移时严格，三倍重心另算。在任意起点沿选定方向取正长度小段，含分片边界上的整杆。 | [`Slope.Offset.sq`](../../lean/GPEven/SlopeBalance.lean#L141)<br>[`Slope.Group.steep`](../../lean/GPEven/SlopeTriple.lean#L34)<br>[`Slope.Walk.rateOddA`](../../lean/GPEven/GradRateA.lean#L113)<br>[`Geom.faceLocalAll`](../../lean/GPEven/GradFace.lean#L25) |
| 20 | 26 | 饱和杆的方向排除沿边取等。再在有限分片和全部偶表上取共同的严格斜率上界。 | [`FaceLocalAll.side_lt`](../../lean/GPEven/EdgeStrict.lean#L19)<br>[`LocalEstimates.edgeStrict`](../../lean/GPEven/EdgeStrict.lean#L74)<br>[`EdgeStrict.uniform`](../../lean/GPEven/Uniform.lean#L17) |
| 面 | 26 | 连续归纳拼成整弦约束。按同一张表逐杆收支，正交投影处理面外自由点，保留等长信息。 | [`FaceLocalAll.lip`](../../lean/GPEven/SurfaceLip.lean#L62)<br>[`FaceLocalAll.strict`](../../lean/GPEven/SurfaceLip.lean#L76)<br>[`FaceSum.balance`](../../lean/GPEven/SurfaceTree.lean#L93)<br>[`Drawn.trial_good_of_marks`](../../lean/GPEven/SurfaceProjection.lean#L95) |

## 4　从违例到原图上的命题 P

| 论文 | 页 | 核对内容 | 声明与源码行 |
| --- | --- | --- | --- |
| 21 | 27 | 先最小化分组数、支撑数。固定两数后对闭比较族取最大差，零差另携例外点，再选最少紧边。 | [`compact_numbers`](../../lean/GPEven/FirstChoice.lean#L18)<br>[`max_defect`](../../lean/GPEven/FirstChoice.lean#L56)<br>[`exists_top`](../../lean/GPEven/FirstChoice.lean#L83)<br>[`Bad.stable`](../../lean/GPEven/Persistence.lean#L129) |
| 22 | 28–29 | 切口重读整组并保留原图。固定支撑后在闭区域取长度极值，再最小化滑动项。正差最短，零差最长。 | [`AtBound.part_equation`](../../lean/GPEven/Level.lean#L73)<br>[`trace_zone`](../../lean/GPEven/ZoneBody.lean#L62)<br>[`Second.choose`](../../lean/GPEven/Second.lean#L44)<br>[`Selected.second`](../../lean/GPEven/ZeroWitness.lean#L38)<br>[`stable_zone`](../../lean/GPEven/Zone.lean#L54) |
| 23 | 29 | 同位接点合并。内点标记切分，得到叶与接点一一对应，正杆与内点平衡。 | [`Top.marks_inj`](../../lean/GPEven/CutPay.lean#L83)<br>[`Short.star`](../../lean/GPEven/Junction.lean#L28)<br>[`Top.mild`](../../lean/GPEven/Junction.lean#L39)<br>[`Top.select`](../../lean/GPEven/Junction.lean#L60) |
| 24 | 29 | 单杆独立处理。截去末杆保持原支撑和所需差值，原坐标限制下重证避图。 | [`Selected.single_rod`](../../lean/GPEven/SingleRod.lean#L11)<br>[`Selected.last_step`](../../lean/GPEven/LastHitStep.lean#L90)<br>[`Selected.last_hits`](../../lean/GPEven/LastHit.lean#L51)<br>[`Best.clear_body`](../../lean/GPEven/Exclusion.lean#L39) |
| 25 | 30 | 在两组中各去掉一个标记。全表同时变化，保住所有被比较的读数，留下至多一个不可自由滑动的折点。 | [`Top.unmark`](../../lean/GPEven/MovePeak.lean#L68)<br>[`Best.free`](../../lean/GPEven/MovePeak.lean#L116) |
| 26 | 30 | 两侧试探得到非零横分量。证明平行重绘的相容条件，单杆也包括在内。 | [`Top.leaf_cost`](../../lean/GPEven/MoveSlope.lean#L57)<br>[`MildFull.compatible`](../../lean/GPEven/MoveFull.lean#L65)<br>[`Best.no_slide`](../../lean/GPEven/MoveRates.lean#L111) |
| 27 | 31 | 分块控制可动自由度。紧边可消失，移动支撑时只用首轮极值，例外点随试探连续。 | [`Top.no_loss`](../../lean/GPEven/MoveRates.lean#L145)<br>[`Best.motionData`](../../lean/GPEven/RankCore.lean#L49)<br>[`Component.lower`](../../lean/GPEven/RankLocal.lean#L65)<br>[`MotionData.edge_lower`](../../lean/GPEven/RankLocal.lean#L91) |
| 28 | 32 | 按分量统计邻接和面侧。无承载的暴露点两侧都产生额外入射，推出分量数限制。 | [`Fork.four`](../../lean/GPEven/MoveMultiplicity.lean#L19)<br>[`Component.has_carrier`](../../lean/GPEven/MoveSaturated.lean#L115)<br>[`MotionData.pair`](../../lean/GPEven/MovePair.lean#L77) |
| 29 | 33 | 若仍有两分量则各为一条闭段。严格分离后作单侧平移，排除跨线正杆。 | [`Component.separate`](../../lean/GPEven/MovePair.lean#L46)<br>[`Top.no_separation`](../../lean/GPEven/MoveSeparate.lean#L72)<br>[`MotionData.linked`](../../lean/GPEven/Move.lean#L19)<br>[`Best.motion`](../../lean/GPEven/Move.lean#L27) |
| 30 | 34 | 从真实图和至多一条补边分析公共面。计数并排除平角及额外支撑，得到紧三角形、松三角形或四边形。 | [`MildFull.body_inside`](../../lean/GPEven/HullBody.lean#L79)<br>[`Rim.count`](../../lean/GPEven/HullCount.lean#L63)<br>[`Rim.three`](../../lean/GPEven/HullThree.lean#L59)<br>[`Rim.four`](../../lean/GPEven/HullFour.lean#L40)<br>[`Best.hull`](../../lean/GPEven/Hull.lean#L23) |
| 31 | 35 | 以杆长倒数为正权，调和消元和离散 Green 公式给出叶对正系数。两条对角线不能由同一叶供给。 | [`RodEnergy.Measures.diagonal_pos`](../../lean/GPEven/Energy.lean#L63)<br>[`energyComparison`](../../lean/GPEven/Energy.lean#L94) |
| 32 | 36 | 成对改变对角线平方并平均。若两向都等，退化为平行四边形，再以平衡和滑叶排除。 | [`Flex.Sides.average`](../../lean/GPEven/FlexJoint.lean#L106)<br>[`FlexQuad.parallelogram`](../../lean/GPEven/FlexCycle.lean#L78)<br>[`no_quad_flex`](../../lean/GPEven/FlexEnd.lean#L51)<br>[`no_tri_flex`](../../lean/GPEven/FlexEnd.lean#L40)<br>[`Best.drawn`](../../lean/GPEven/Hull.lean#L45) |
| P | 7、36 | 排除正差及零差定位违例。细分每个输入网络并接回全部标记，原有索引、交叠、端点或内点接触均可。 | [`Selected.impossible`](../../lean/GPEven/Exclusion.lean#L78)<br>[`LocalEstimates.good`](../../lean/GPEven/Exclusion.lean#L98)<br>[`LocalEstimates.finite`](../../lean/GPEven/Exclusion.lean#L107)<br>[`actual_plot`](../../lean/GPEven/Actual.lean#L9)<br>[`every_network`](../../lean/GPEven/EveryNetwork.lean#L27)<br>[`GP199.theoremP`](../../lean/GPEven/Contact.lean#L11) |
| 达到 | 27–29 | 任意大辅助集先化为有界规模的短树。紧性给出最短网络，并证明所有最短像恰是最优有限扩集的 MST 图像。 | [`S_attained`](../../lean/GPEven/Attainment.lean#L87)<br>[`GP199.costs_minimum`](../../lean/GPEven/OptimalTree.lean#L86)<br>[`GP199.optimal_iff_tree`](../../lean/GPEven/OptimalTree.lean#L34) |
| A | 4、7、36 | 选最优计费、全一标记和各自终端单标签组。恢复尺度，得到任意网络和下确界的下界。 | [`edgeF_vertex_singleton`](../../lean/GPEven/EdgeFeeUnique.lean#L82)<br>[`norm_lower`](../../lean/GPEven/ApplyBase.lean#L47)<br>[`GP199.lowerA`](../../lean/GPEven/Bounds.lean#L40) |
| E | 1、36 | 实例化真实瓶颈，恢复实际最小间距。二支判据决定第二处等号，两点单独处理。 | [`GP.geoUltra_rho`](../../lean/GPEven/MergeMetric.lean#L112)<br>[`second_bound`](../../lean/GPEven/PassageEA.lean#L49)<br>[`GP199.lowerE`](../../lean/GPEven/Bounds.lean#L57)<br>[`statementTwo`](../../lean/GPEven/TwoPoints.lean#L156) |

## 5　恢复取等者、构造、计数与锋利性

| 论文 | 页 | 核对内容 | 声明与源码行 |
| --- | --- | --- | --- |
| 33 | 37 | 沿有限图上交点切分最优像。连通性迫使临界面跨根，价格上界推出两类结构。 | [`split_optimum`](../../lean/GPEven/Apply.lean#L13)<br>[`subdivide`](../../lean/GPEven/Subdivide.lean#L18)<br>[`root_face`](../../lean/GPEven/RigidRoot.lean#L65)<br>[`GP.Ultra.Feasible.critical_root`](../../lean/GPEven/Binary.lean#L35)<br>[`root_cover`](../../lean/GPEven/RigidClasses.lean#L18) |
| 34 | 38 | 同表收支逐项饱和。整杆等号固定端点方向，跨长腰的组强制占据完整的类。 | [`Covered.assemble`](../../lean/GPEven/Assemble.lean#L52)<br>[`FaceLocalAll.saturated`](../../lean/GPEven/RigidLocal.lean#L117)<br>[`SatChord.orient`](../../lean/GPEven/RigidRay.lean#L110)<br>[`Ray.full_class`](../../lean/GPEven/RigidClasses.lean#L91) |
| 35 | 39 | 顶点和开边分别限制分叉，排除图上直弦。切开后，图上点与面内三叉交替出现。 | [`terminal_valence_le_one`](../../lean/GPEven/RigidValence.lean#L95)<br>[`open_valence_le_two`](../../lean/GPEven/RigidThird.lean#L111)<br>[`SplitTree.open_degree`](../../lean/GPEven/EqualityBase.lean#L143)<br>[`SplitTree.edge_types`](../../lean/GPEven/EqualityBipartite.lean#L113) |
| 36 | 40 | 平衡决定同号，排除全偶，固定一叶并分析三种转角，包含长腰面。 | [`Ray.common_sign`](../../lean/GPEven/RigidBalance.lean#L37)<br>[`Ray.fork_parity`](../../lean/GPEven/RigidBalance.lean#L58)<br>[`fixed_fork_of_chords`](../../lean/GPEven/RigidBalance.lean#L115)<br>[`SplitTree.tagged`](../../lean/GPEven/EqualityBipartite.lean#L127) |
| 37 | 41 | 按固定叶遍历全部三叉。主路切口分隔前后缀，换类至多一次，恢复全部点对距离、原长度与原像。 | [`Traversal.class_cuts`](../../lean/GPEven/PathPositions.lean#L118)<br>[`zig_glue`](../../lean/GPEven/PathGlue.lean#L133)<br>[`Traversal.image`](../../lean/GPEven/PathTrace.lean#L94)<br>[`SplitTree.recovered`](../../lean/GPEven/PathRecovery.lean#L24)<br>[`norm_paths`](../../lean/GPEven/Main.lean#L18) |
| 38 | 42 | 写出单次平移坐标，计算实际瓶颈和紧边。逐杆投影给定次序的长度界和唯一性。 | [`GP199.ordered_iff_similarity`](../../lean/GPEven/ZigCoordinates.lean#L20)<br>[`GP199.ordered.actual`](../../lean/GPEven/ZigCoordinates.lean#L46)<br>[`GP199.ordered.tight`](../../lean/GPEven/ZigCoordinates.lean#L52)<br>[`GP.Zig.chain_bound`](../../lean/GPEven/ZigRealize.lean#L37)<br>[`GP.Zig.chain_unique`](../../lean/GPEven/ZigRealize.lean#L76) |
| 39 | 43 | 构造正杆实现。由紧对恢复次序，四点中间两项的额外交换须再满足规定距离，反射确实改变网络像。 | [`GP.Zig.realize`](../../lean/GPEven/ZigRealize.lean#L26)<br>[`SquareOrder.oriented`](../../lean/GPEven/PathOrder.lean#L144)<br>[`PathWitness.unique`](../../lean/GPEven/PathUpper.lean#L119)<br>[`GP.Zig.two_optima`](../../lean/GPEven/ZigFour.lean#L102)<br>[`countOK_of_witness`](../../lean/GPEven/PathCount.lean#L13) |
| 等号 | 1、4、43 | 任一达到者必给出合法次序。每种合法次序反过来达到下界。A 等号时实际瓶颈与给定数据完全相同。 | [`GP199.theoremA`](../../lean/GPEven/Main.lean#L39)<br>[`GP199.attainable_iff`](../../lean/GPEven/Multiplicity.lean#L14)<br>[`GP199.actual_at_equality`](../../lean/GPEven/Conclusions.lean#L12)<br>[`GP199.theoremE`](../../lean/GPEven/Main.lean#L43)<br>[`GP199.shape.actual`](../../lean/GPEven/ZigCoordinates.lean#L65) |
| 计数 | 4、43 | 固定终端坐标，按平面点集计数。四点的零移、单点类与二加二分开。 | [`GP199.unique_six`](../../lean/GPEven/Multiplicity.lean#L34)<br>[`GP199.four_count`](../../lean/GPEven/Multiplicity.lean#L48)<br>[`GP199.chain_four`](../../lean/GPEven/Models.lean#L129) |
| 构型 | 4、42–43 | 每个非空切口都有具体 Finset 实现，逐对算瓶颈，并核对基数、间距、M、最优费与 S。 | [`GP199.gap_parameter`](../../lean/GPEven/Models.lean#L17)<br>[`GP199.chain_coordinates`](../../lean/GPEven/Models.lean#L21)<br>[`GP199.chain_values`](../../lean/GPEven/Models.lean#L91) |
| 锋利 | 43 | 对每个固定偶数至少四，额外项系数大于一即有反例。另证粗界的间距项在每个正偶数规模都锋利。 | [`GP199.sharpness`](../../lean/GPEven/Main.lean#L46)<br>[`GP199.spacing_sharp`](../../lean/GPEven/Conclusions.lean#L57) |

<!-- end rows -->

## 如何从真实题面读回证明

**终端与网络。** 真实点集以 `Finset (EuclideanSpace ℝ (Fin 2))` 表示。`treeLengths` 在终端子类型上量化任意 `SimpleGraph.IsTree`。`edgeFinset` 使用无向边，`Sym2.lift` 给每条边计一次欧氏距离。`M` 先取下确界，`theoremE` 第一项证明每个候选扩集上都达到真正的最小值。`S` 只使用所有有限超集。`lengthOn` 还允许任意有限索引的连通闭线段并、重合端点、内部终端与零杆，长度按索引计算。`optimal_iff_tree` 从任意最优表示细分取树，保留同一平面子集，又从每个最优扩集上的最小树构造该子集的表示。`costs_minimum` 把达到性还给原定义。

**同一棵树上的计费。** `bottleneck` 取终端全图上的可达阈值下确界。反身路径允许阈值零。各非平凡阈值类用实际标签子集索引，直径是首现高度，严格子类关系给出全部祖孙。计费在非内部节点补零，这使唯一性可以写成函数相等。可行域不含任何待证的极值或几何结论。两个最优费若不同，取逐点均方根仍满足平方约束，且总费严格变大。这代替了严格凹性表述。二支节点可以从普通费向上扰动。两标签直接使用单独约定。

**从边到面。** `u` 代表规定距离，`h.priced` 用同一节点上的费作新距离。`h.geom` 从所有祖孙限制及总标签数推得面参数，含三标签最低总费。原普通项在后者上逐类计价。首拆使用所有标签。五块面值按链上首尾差定义。延拓同时对所有组给值，三分费用只使用同一分划的剩余量。斜率证明直接在任意选定起点沿选定方向构造非零长小段，重合分界没有被丢掉。连续归纳推广到整弦。严格边界还可从饱和梯度的三个重心分量得到，随后有限分片给共同常数。全局比较实际只需要逐对严格性。投影与逐杆求和分别有独立入口。

**一般比较。** 在独立的题面中，`GP199.P` 把价格阈值类、每份费用、沿边截断、支撑图与临界闭面都展开为有限集合和实数运算。`GP199.theoremP` 将以下结论转成这个题面。`every_network` 的组非空、互不交、并为全体。即使只给部分标签坐标，`edgeF` 和 `bound` 仍读全部标签。一个 `Pin` 由两端标签和闭区间参数表示，两端相同可表示孤立顶点。组可共用一个接点。`rodUnion` 取输入杆的几何并，`KG` 只使用原紧边及三条边均真实取等的临界闭面。结论中的原图交集有限排除了正长重合。由该比较取全一标记和真实终端的单标签组时，单标签在自己的顶点读零。

**极值的传递。** `Top` 和 `Best` 只在反证过程中由存在性引理构造。前者对全部合法放置和偶表选组数、支撑数、差值及紧边数。首轮紧边数同时计两个方向，仅用于比较大小。后者只在固定支撑和闭区域内比较长度与滑动项。零差保留例外点，固定图时排除各临界面的内部。支撑移动可以丢失紧边，使用例外点的持续性和第一轮比较。辅助记录并未直接继承第二轮极值、避图或固定面。单杆接触、共线边界、桥和割点在分量与面计数中保留。这里得到 $2m\le E+4$ 及至多两个滑叶，归约保留三角形和四边形的可能性。

**消元与形变。** 对正杆取长度倒数为权，调和方程的最大值原理与有限维可逆性给出内部解。以调和测度配对离散 Green 公式，得到严格正的叶对系数，再投回支撑点。四边形在两条对角线交点固定插值参数。比较两次形变中的平方距离和，取等迫使交点同时平分两条对角线。平行四边形和松弛三角形用两方向形变、平衡和单杆滑叶处理，最后留下三条真实紧边。

**取等与计数。** 达到者的存在性由有界规模短树的紧性先证。`norm_paths` 对每一个实际最优像取证。沿原图接点切开，逐项等号锁定方向，恢复固定叶和全遍历。恢复的 `PathWitness` 包含实际并集相等。反向从每一个允许次序构造正杆树，再用已证的一般下界证明最短。固定次序由投影等号唯一确定，紧对关系约束次序，四点可额外交换中间两项。单点类或零平移时用反射得到两张不同的图。`optima` 以固定坐标的平面子集为元素，不按反射再合并。精确的坐标、瓶颈、基数、全部等号量词及锋利性见[英文题面说明](statement.md)。

## 对照表复核

在仓库根目录执行 `python3 -B scripts/check_even_map.py` 检查所有索引及行号。取得核验材料后，在命令后加入 `--checks /path/to/checks` 可验证每个索引的模块归属、是否在导出内和它属于哪些验收目标的闭包。直接依赖以导出和内核的逐边比对为准。纸面依赖表中的顺序用于阅读。附记的反例、文献及审查程序均未作为形式证明输入。
