# Lean 4 supplement for HITW Problem 6

This supplement accompanies Xing-Yu Li's manuscript *Torus actions and duality for exponential polynomial solutions of linear differential equations*. The preprint is available as [arXiv:2611.38319](https://arxiv.org/abs/2611.38319). The A4 manuscript SHA-256 is `e23272fbe042adc6c2365899a99d54463d61710ba8ad957f40aa6622fb621a08` for `main.tex` and `d9652c9c5c0b0bb007aff782f1243ff40541b7d573423a42615f310e4426edb9` for `main.pdf`.

`Challenge.lean` states the four results and `Verify.lean` shows their checked types. Lean verifies the statements of Theorem 1.1 and Propositions 1.3 and 5.1. The verification of Corollary 1.2 takes the cited HITW structure theorem as an explicit hypothesis. The proof of Theorem 1.1 uses alternative arguments at several steps, including Jensen's formula for the `O(r)` zero bound. The sharper asymptotic formula cited in the manuscript is outside the scope of this formalisation.

The project pins Lean 4.33.0 and Mathlib revision `db584cd6d46c92f209a44c0f1c829460d327499d`. With the pinned toolchain and dependencies available, run these commands from the directory containing `lakefile.toml`.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
lake env lean Audit.lean
```

The archive includes the build log, the output of `Verify.lean` and a 247-entry axiom audit. The audited declarations use only `propext`, `Classical.choice` and `Quot.sound`.

## 结果与阅读顺序

- `Challenge.lean` 给出定理 1.1、推论 1.2、命题 1.3 和命题 5.1 的简洁陈述。定理 1.1、命题 1.3 和命题 5.1 分别由 `HITW.theorem_1_1`、`HITW.proposition_1_3` 和 `HITW.proposition_5_1` 完整核验。推论 1.2 以外部 HITW 结构定理作为显式输入。
- `Verified.lean` 汇总证明实现。`Audit.lean` 用 `#print axioms` 审计这些声明，输出见 `audit.txt`。审计中出现的公理是 `propext`、`Classical.choice`、`Quot.sound`。项目证明没有使用 `sorry`、`admit` 或新增公理。
- 此次构建采用 Lean `4.33.0`、Mathlib commit `db584cd6d46c92f209a44c0f1c829460d327499d`，具体传递依赖见 `lake-manifest.json`。`lake build` 和 `lake env lean Audit.lean` 均实际运行通过。首次构建使用已有的同版本本地 Mathlib 缓存；本项目没有修改该缓存中的源码。

`Challenge.lean` 的 `zeroCount` 是对闭圆盘上有限点集的解析重数和取上确界，值在 `ENNReal`；`HITW.zeroCount_eq_int_divisor_mass` 证明对整函数它等于同一闭圆盘上的除子总重数。增长阶用 Mathlib 的 Nevanlinna `characteristic` 在无穷远取对数 limsup；`max 1` 处理小值。命题 1.3 的两个增长阶直接用这一定义核验。对一般整函数，特征函数增长阶与最大模增长阶的等价性尚未在本项目中建立。`Transcendental` 是非多项式，而指数多项式本身自动是整函数。推论 1.2 中 **没有**假定 `B` 是指数多项式。

## 已核验的具体步骤

1. `Verified/Algebra.lean` 证明有限生成的指数群自由、自由基上的字符值唯一延拓，以及字符在形式群代数上给出的作用保持乘法和非零性。`Verified/Presentation.lean` 构造由 `f,A,B` 的三个指数列表生成的共同整数子模，并证明其中每个指数仍在零点规范化。
2. `Verified/Independence.lean` 证明规范化且互不相同的多项式指数给出在多项式乘子下线性无关的指数函数。证明反复施用 `D − Qₐ′`，消去指定项，同时用多项式导数降次证明其余非零乘子保持非零。`Verified/RationalIndependence.lean` 用 `RatFunc ℂ` 的分子分母清分母，把定义在共同正规点上的恒等关系延拓为整个函数恒等式，因此也核验了手稿的 `ℂ(z)` 版本。
3. `Verified/Evaluation.lean` 把形式指数和求值为整个函数。求值是环同态，且 formal twist 求值后恰是逐项乘字符值。形式微分按 `P e^Q ↦ (P′ + Q′P)e^Q` 定义，求值后等于复导数，并与扭转交换。`Verified/Twist.lean` 用线性无关性证明求值注入，从而证明函数的扭转良定义且保持方程与解的非零性。
4. `Verified/InitialValue.lean` 证明整个系数的复二阶方程具有初值唯一性。若非零解的值和一阶导数同时为零，解析恒等原理给出有限的零点阶 `d ≥ 2`。二阶导数的阶为 `d−2`，另外两项的阶至少为 `d−1`，与方程矛盾。`Verified/Twist.lean` 的 `HITW.Presentation.simple_zeros_of_expSum_twist` 将此与扭转方程合并，对 `Challenge.lean` 中的有限和陈述直接给出每个扭转的零点解析阶恰为 `1`。
5. `Verified/Coordinates.lean` 为共同指数群构造有限整数坐标，并把每个多项式系数延拓为实线性映射。若一个指数差次数至少为二，其某个高阶系数的实部或虚部就在支撑上取不同值。
6. `Verified/EdgeChoice.lean` 证明有限凸包上任意非恒定实线性泛函都在某条暴露边的端点取不同值。证明在最低层选起点，再取泛型辅助泛函的最小斜率及同射线上的最远点。这个直接构造替代了手稿在此处使用的 [Balinski 定理](https://msp.org/pjm/1961/11-2/pjm-v11-n2-p03-p.pdf)。结论核验的是整个凸包上的最小值面恰为该线段。
7. `Verified/Primitive.lean` 用整数坐标生成理想的正生成元写出端点差 `l • u`，并构造 `b(u)=1`。对边上的格点，证明其步数 `j` 是介于 `0` 和 `l` 的整数。`Verified/IntegralSupport.lean` 将有理近似投影到垂直于 `u` 的超平面，然后清分母，同时保留对边外有限点的严格不等式。`Verified/NewtonEdge.lean` 将这些结果合成整数支撑泛函，证明其实延拓暴露同一条边，并核验端点指数差和 `u` 的多项式次数均至少为二。
8. `Verified/Degeneration.lean` 构造手稿的两参数字符和归一化族。该族在 `w ≠ 0` 处联合解析，包括 `t=0`，在任意紧参数集上一致趋于初始形式。在 `t,w ≠ 0` 时它是扭转解的非零常数倍，因而零点全为单零点。`Verified/EdgeDegeneration.lean` 的入口 `HITW.Presentation.exists_edge_degeneration_of_expSum` 从三个原始有限和及一个高次数指数差推出完整边方程。边多项式的常数项与最高项都是原来的非零端点乘子。对任意固定的 `w ≠ 0`，极限关于 `z` 不恒为零，边方程给出其全部零点。
9. `Verified/Section3Domains.lean` 选定孤立零点周围的共同圆盘，并由紧致性得到统一的边界无零邻域。`Verified/SimpleCover.lean` 用 Mathlib 的解析反函数和覆盖空间提升，将扰动的单零点写成整个参数盘上的有限族互不相交的解析图。`Verified/Section3Graphs.lean` 给固定的 `w₀` 再取一个与 `t=0` 相切的开盘，从同一覆盖空间定理得到扰动序列的共同根数。
10. `Verified/RootGraphs.lean` 用 Cauchy 估计和 Mathlib 的 Arzelà–Ascoli 定理证明有界 Montel 选择。对可能漏掉的极限零点，若小闭盘无扰动零点，则 Cauchy 估计应用于倒数会迫使中心处的扰动值远离零。由此得到全部局部极限零点的有限解析图覆盖，已经接到边退化的实际假设。这个证明路线用两次覆盖和对倒数的 Cauchy 估计，省去了手稿中的辐角原理和 Rouché。
11. `Verified/AlgebraicFactor.lean` 从边多项式选出 `ℂ(z)[x]` 中常数项非零的首一不可约因子。`Verified/Ramification.lean` 核验了 `dx/x − d(Q(z))` 的局部阶数：在 `z` 的极点阶至多 `−3`，在有限底点的 `x` 零点或极点处阶为 `−1`。给定实际亚纯坐标图和除子阶数数据，它在 Lean 内选出微分零点，延拓所需的解析坐标，证明局部幂正规形及任意接近中心的两个同值原像。`Verified/ConstantRootBranch.lean` 独立证明常数非零根情形，包括手稿的竖边例子。
12. `Verified/BranchContradiction.lean` 把有限图覆盖变成有限个解析因子乘积恒零，再由恒等原理选中一个固定因子，从双原像得到矛盾。`Verified/Section3.lean` 将这些结论用于实际边方程。`Verified/FilledNormalization.lean` 构造所需的紧曲面数据并给出无条件指数差界。
13. `Verified/Factor.lean` 证明规范化且次数不超过一的多项式是线性项。给定次数界，规范化指数差因此是 `a z`。有限指数和可提出共同指数因子，非零解析因子保持解析重数。
14. `Verified/Corollary.lean` 由零指数、一个正次数 `q` 的指数和指数差界推出 `q = 1`。`Verified/CorollaryProof.lean` 将这一步接到定理 1.1 和 HITW 结构定理接口。
15. `Verified/Higher.lean` 证明 `P = X^k − 1` 与 `P′ + P²` 在 `k ≥ 1` 时互素及相应的 Bézout 表示，并核验导数递推的单步和命题 1.3 方程的代数消去。`Verified/HigherConstruction.lean` 将递推推广到任意正阶，并把 Bézout 恒等式接到完整方程。

## 紧正规化与具体微分

- `Verified/RegularAlgebraicCover.lean` 从首一不可约因子选出有限例外集。在补集上核验有理系数求值、首一性、次数、可分性、非零常数项及对边多项式的整除。局部解析根图构成次数等于因子次数的有限覆盖。
- `Verified/PeriodicLift.lean` 和 `Verified/PuncturedDiskLift.lean` 经指数覆盖、最小周期与幂映射构造单个穿孔盘上的不交开图。根坐标借助 Cauchy 根界亚纯延拓到中心。`Verified/AlgebraicEnds.lean` 将全部有限端和无穷远端组织成同一根空间上的有限不交图族，基坐标分别为 `a + R·sⁿ` 和 `R/sⁿ`。
- `Verified/AlgebraicEndSeparation.lean` 用端滤子投影收敛到有限例外值或逃向无穷远，验证与正则点的分离；不同端以其不交图分离。`Verified/AlgebraicFilledCompact.lean` 选择统一的缩小图，将剩余部分置于紧正则底集的有限覆盖逆像内，并借助 Tau Ceti 得到紧填充。
- `Verified/FilledChartFilters.lean` 验证填充图的普通及穿孔邻域滤子、正则部分稠密以及局部连通性。`Verified/NormalizedRegularCharts.lean` 和 `Verified/NormalizedEndCharts.lean` 核验正则解析图、坐标芽与同一个正则比值的相容性。
- `Verified/ReciprocalDifferential.lean` 记 `η = dx/x − d(Q(z))`。假设 `η` 无有限正阶零点，`dz/η` 的局部奇点可去，且在无穷远图中有有限正阶。Lean 从稠密正则集拼接解析延拓，在含该点的紧连通分支上应用最大模原理，得到矛盾。`Verified/FilledNormalization.lean` 构造 `CompactNormalizedCharts`，将这个分歧判据接到边方程，消去一般指数差证明的全局前提。

## 主结论与剩余工作

- **定理 1.1 的指数差**已由 `HITW.Section3.exponent_difference_bound` 无条件核验。手稿的除子次数路线仍可在 `Verified/Section3.lean` 中按明确输入阅读；一般指数差证明采用上述最大模原理路线。
- **定理 1.1 的零点计数**已核验。`Verified/LinearFrequency.lean` 提出公共指数因子，核验线性频率互异、解析重数不变，并用多项式的系数和估计 `g` 的指数型增长。`Verified/ZeroCountDivisor.lean` 把 `zeroCount` 与同一闭圆盘上的除子总重数等同。`Verified/JensenLinearBound.lean` 在函数值非零的中心应用半径加倍的 Jensen 不等式，再以圆盘包含关系转回原点。该步骤沿用完全正规生长项目 `CRGLevinAnalytic.zero_count_exp_bound` 使用的 Mathlib 接口。[CRG 的 Jensen 上界](https://github.com/xyli9596/crg-growth-and-zero-distribution/blob/fd0cb44a2f83f6fa926184e25dc6cfb218da317c/LevinAnalytic.lean#L18) · [Mathlib 的 Jensen 不等式](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Complex/JensenFormula.html#AnalyticOnNhd.sum_divisor_le)
- **单指数项**的解析重数等于多项式根重数，任意闭圆盘中的总重数至多为乘子次数，见 `Verified/PolynomialZeroCount.lean`。手稿在定理后的讨论另用 Dickson 精确渐近式 `n(r) = L r/(2π) + O(1)`，这项更强结果未纳入本轮的 Lean 证明。[Dickson 原文](https://publi.math.unideb.hu/paper/2944/download/10_5486_PMD_1964_11_1-4_33.pdf)
- **推论 1.2** 在显式前提 `HITW.Corollary.HITWStructure4_16a` 下完整核验，证明为 `corollary_1_2_of_hitw`。接口保留原假设，要求 `f,A` 是超越指数多项式，`B` 整且 `T(r,B)=o(T(r,A))`，并满足二阶方程。结构输出包含共同的正整数阶 `q`、对偶频率、带非零常数的分组表达，以及 `B` 的低阶指数多项式结构。结构式中低阶组及 `B` 的次数界写成综述 §3 对指数多项式的规范化次数表述，`f,A` 的共同阶写成 `Challenge.lean` 的特征函数 limsup。已查 Mathlib 和相关 CRG、LWW 项目，未找到从原假设推出这一结构输出的 Lean 定理。[综述定理 4.16(a)](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/blms.12719) · [原论文定理 3.1(a)](https://arxiv.org/pdf/2101.12473#page=7)
- `Verified/CorollaryStructureExpansion.lean` 展开每一组，核验规范化和互异性，并找到指数 `0` 及恰为 `q` 次的一项。定理 1.1 给出 `q=1`，所以 `B` 的指数次数均至多为零，`Verified/ExponentialPolynomialOrder.lean` 随即将 `B` 识别为多项式。
- **命题 5.1** 的两个方向都由 `Verified/Proposition5_1.lean` 无条件核验。正向先用指数子群投影删去系数中不在解的指数群内的项，再用扭转与迭代微分相容性及任意正阶初值唯一性。反向把每个复代数点写成同一点的一次字符扭转求值，由重数假设排除前 `n` 项的公共零点。`Verified/TorusNullstellensatz.lean` 对群代数使用有限型代数的弱零点定理，得到 Bézout 恒等式并构造所求系数。
- **命题 1.3** 由 `Verified/Proposition1_3.lean` 无条件核验。对任意 `n ≥ 3` 和 `q ≥ 2`，采用手稿的 `Q = X^q/q − X`、`f = 1 + exp Q` 和 Bézout 系数。两个规范化表达的非零最高阶频率分别为 `1/q` 与 `−1/q`，所有其他方程系数都是多项式。
- `Verified/PolynomialExponentialCharacteristic.lean` 用单位圆上的正部平均和多项式余项估计，给出 `T(r, exp Q)` 的正倍数 `r^deg(Q)` 上下界。`Verified/CharacteristicGrowthOrder.lean` 核验多项式的特征函数为 `O(log r)`，因此加上多项式后仍成立同阶双边估计。取特征函数的对数极限得到 `f` 和 `A₁` 的增长阶均为 `q`。


## 库覆盖与外部资料

第 3 节的解析半边已经接入现有 Mathlib。根图用解析反函数与覆盖提升，Montel 子列用 Cauchy 估计与 Arzelà–Ascoli。局部亚纯阶的计算复用 Mathlib 的 `meromorphicOrderAt`。外部检索发现已有 Rouché 代码，但本项目的零点持续性证明可直接使用 Mathlib 的 Cauchy 估计。

检查的 Tau Ceti 快照是 `b79bd62f4c5c34bea97fbb0998de8b7b6680befe`，使用 Lean `4.37.0-rc1`。其 `IsCanonicalDivisor.degree_eq_neg_eulerChar` 要求已给定紧黎曼曲面和到球面的有限全纯映射。该定理的导入闭包涉及本项目固定 Mathlib 版本缺少的模块。不能直接把该声明接到本项目的具体微分。新证明用比例与最大模原理，从依赖中删除了典范除子次数。[Tau Ceti 的典范除子次数实现](https://github.com/TauCetiProject/TauCeti/blob/b79bd62f4c5c34bea97fbb0998de8b7b6680befe/TauCeti/Analysis/Complex/RiemannSurface/Differential/Canonical/EulerCharacteristic.lean)

项目将 Tau Ceti 的通用 `PunctureFilling` 以 Apache 2.0 许可纳入 `Verified/TauCeti/`，并保留版权、来源和 Lean 4.33.0 的兼容调整说明。实际证明调用了开嵌入、稠密性、豪斯多夫性和紧性结果。[本地来源说明](Verified/TauCeti/PROVENANCE.md)

同一快照的解析 Laurent–Puiseux 分裂给出正则根在幂代换后的亚纯表示。实际尝试以当前工具链构建了其导入闭包，失败点包括缺少 `Mathlib.Topology.Covering.Deck`、`Mathlib.Topology.Covering.FundamentalGroupCircle` 和不存在的路径同伦接口。Cureton 的 Puiseux 项目给出的则是形式 Laurent 级数的代数闭包，仍需另行证明这里所用的复解析收敛。Forster 8.9 是手稿引用的数学出处。项目从有限覆盖构造所需的紧局部坐标数据。[Tau Ceti 解析分裂](https://github.com/TauCetiProject/TauCeti/blob/b79bd62f4c5c34bea97fbb0998de8b7b6680befe/TauCeti/Analysis/Polynomial/Puiseux/Laurent/Factorization.lean) · [形式 Puiseux](https://github.com/deancureton/Puiseux) · [Forster](https://link.springer.com/book/10.1007/978-1-4612-5961-9)

## 复现

在 VS Code 中打开含 `lakefile.toml` 的 `HITW` 文件夹，再打开 `Verify.lean`。文件内的 `#check` 显示四项主结论的类型。推论 1.2 的箭头左边是外部结构前提，下一条 `#print` 显示其定义。把光标放在对应命令上即可在 Lean Infoview 中查看。

终端可在项目根目录运行同一入口和完整审计。

```sh
lake exe cache get
lake build
lake env lean Verify.lean
lake env lean Audit.lean
```

需要与 `lean-toolchain` 匹配的 elan/Lean，以及允许 Lake 下载固定依赖和缓存的网络。随附压缩包不包含 `.lake` 或 Mathlib 缓存；首次构建的下载时间取决于网络。本机开发目录中的 `.lake/packages` 指向已有缓存，属于本机检查环境，不是压缩包的依赖。`audit.txt` 是本次 `#print axioms` 的完整输出；警告仅为 Lean 代码风格提示。
