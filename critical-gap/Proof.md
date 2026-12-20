# 临界常数的证明路线

阅读时先区分两种极限。每侧点数 $N$ 变化时，度数、色数和测量预算已经固定。最后才让 $d$ 趋于无穷。Lean 入口为 [Critical.lean](Critical.lean)，更直接的概率表述为 [CritThreshold.lean](CritThreshold.lean)。

## 1. 如何把量子问题变成有限组合问题

给定一行局部测量设置 $P$，令 $A$ 是邻接矩阵，二元向量 $x$ 满足以下逐点条件。

| 轴 | 条件 |
|---|---|
| $X$ | $(Ax)_i=0$ |
| $Y$ | $(Ax)_i=x_i$ |
| $Z$ | $x_i=0$ |

对只接受目标态支持集中结果的规范规则，标记集 $M$ 通过此行，当且仅当所有这样的 $x$ 都满足 $\sum_{i\in M}x_i=0$。具体定义见 [Protocol.lean](Protocol.lean)。

- 必要性用 [QBorn.lean](QBorn.lean) 的测量分布恒等式。通过行在对应标记态上的分布和目标态相同。
- 充分性用 [CritBasis.lean](CritBasis.lean) 的正交展开与 [CritSupport.lean](CritSupport.lean) 的振幅消失公式。接受目标态上有非零振幅的结果，得到 [CritGap.lean](CritGap.lean) 的 `rate_exact`。在该规范规则下，对任意非零纯态向量，接受率是标记基各项通过权按系数模平方加权的平均值。这一步控制了任意叠加态。
- 因而固定测量设置与权重后，存在达到谱隙 $\nu$ 的接受规则，当且仅当每个非空标记的通过权都不超过 $1-\nu$。权重正且和为 1。这里对接受规则取存在量词。任意预先指定的完美接受规则可能在标记基中含非零的非对角项，不能用图基通过率代替整个正交子空间的最大接受率。参见 [两比特检验](check_postprocessing.py)。

## 2. 上界为什么是 2

对固定度数的图，设 $n=2N$。[CritCompressPeel.lean](CritCompressPeel.lean) 先投影掉高重数的坐标泛函，再剥离度数至多一的点。[CritCompressMoment.lean](CritCompressMoment.lean) 通过半边配对计数控制所有大核心、二元对角线和低重数泛函。具体使用的指数常数为 $13+3d+4d^3$。固定正度数 $d$ 时，以高概率同时对所有行成立的结论是，每一行在某个诱导森林之外的秩损失 $B$ 满足 $B/n\to0$。

[CritCompress.lean](CritCompress.lean) 按每个点在哪些森林中分组。组的大小超过 $sB$ 时，存在非空标记在所有没覆盖该组的行中通过。因此每个大组至少获得 $\nu$ 的森林覆盖权。加权计数给出

$$
\nu(n-2^s sB)\le \max_{F\text{ 为诱导森林}} |F|.
$$

[CritForestCut.lean](CritForestCut.lean) 把大森林归约为两类半边占用事件。[CritForest.lean](CritForest.lean) 和 [CritForestTest.lean](CritForestTest.lean) 用指数矩控制尾概率。稀疏区间只数恰好命中两次的顶点已足够。若较小侧保留比例为 $y$，这一概率是 $\binom d2 y^2(1-y)^{d-2}$。当 $dy$ 很小时，主项 $d^2y^2/2$ 与选点代价 $y\ln(1/y)$ 在 $y\sim4\ln(d)/d^2$ 处相遇。另一侧至多保留 $N$ 点，换成按 $2N$ 归一化后，增量的系数是 $4/2=2$。

[CritForestWhp.lean](CritForestWhp.lean) 将有限界转回均匀简单图样本。[CritUpperFinal.lean](CritUpperFinal.lean) 给出无附加假设的上界。[CritThreshold.lean](CritThreshold.lean) 又用有限图界直接证明阈值上方每个固定预算的成功概率趋于零。仅凭上确界定义无法推出后一结论。

## 3. 产生下界的强着色

令 $k=\lceil(1+\eta)d^2/(4\ln d)\rceil$。强着色要求每个顶点的邻居颜色互异。对两个候选着色，令 $P$ 为颜色重叠表，$U$ 为均匀表，$F_d(P)$ 为按表独立抽取 $d$ 次、行和列均无重复的概率。

[CritKL.lean](CritKL.lean) 证明相对熵下界，包括有零格的情形。[CritKLMarked.lean](CritKLMarked.lean) 将已占用行列的贡献按来自同一个位置或两个不同位置拆分，控制单行、单列占用引起的误差。[CritKLOptimum.lean](CritKLOptimum.lean) 证明对每个固定的 $\eta>0$、充分大的 $d$ 和所有边际均匀的重叠表 $P$，有

$$
\ln(F_d(P)/F_d(U))-D_{\rm KL}(P\Vert U)\le0.
$$
对充分大的 $d$，边际均匀的表中只有 $U$ 取等号。此处走直接计数路线。[CritKLMoments.lean](CritKLMoments.lean) 的另一条带方差假设的引理保留作对照，主结论无该假设。

[CritKLNear.lean](CritKLNear.lean) 处理颜色频数取整。[CritKLFirst.lean](CritKLFirst.lean)、[CritKLSecond.lean](CritKLSecond.lean) 和 [CritKLSufficient.lean](CritKLSufficient.lean) 给出一侧成功概率下界 $\exp(-\epsilon N)$，先对固定公倍数的倍数成立。

[CritPad.lean](CritPad.lean) 在槽排列上嵌入较小的整倍数样本，代价仅为多项式因子和有界数量的坏顶点。所需优化量为最少有多少个顶点的邻域出现重色。交换两个槽最多影响两行。[CritConc.lean](CritConc.lean) 与 [CritTail.lean](CritTail.lean) 据此证明留有任意小固定比例坏点的事件有指数小的失败概率。[CritRepairTransfer.lean](CritRepairTransfer.lean) 转回简单图，并处理两侧。[CritRepairWhp.lean](CritRepairWhp.lean) 同时对所有小删点集证明修复界，补色后用 $K=k+2d+1$ 色即可。

## 4. 从着色到量子协议

固定 $0<\eta<1/2$，并取充分大的 $d$。

- 外区用 [CritStars.lean](CritStars.lean)、[CritDraw.lean](CritDraw.lean)、[CritCoins.lean](CritCoins.lean)、[CritPalette.lean](CritPalette.lean) 和 [CritGeometry.lean](CritGeometry.lean)。等概率选择中心侧与主色，按辅助颜色共享保留位。给定中心侧后，该侧每点入选概率 $p=(1-\eta)/K$。若标记全部在同侧，两个共享邻点的标记互斥入选，中心侧检出率至少为 $2p$。反方向漏检率至多 $p$。若同侧标记中没有两点共享邻点，中心侧检出率至少为 $p$，反方向必检。若两侧均有标记，每方向漏检率至多 $dp$，两方向之和至多 $2dp\le 1-p$。大标记集所需的分离点通过局部森林内的增长和不相交邻域选择得到。
- 内区用 [CritInner.lean](CritInner.lean)、[CritInnerSquare.lean](CritInnerSquare.lean) 和 [CritInnerShared.lean](CritInnerShared.lean)。四环证书由内核检查。森林、四环加叶和可删去任一圈点后成为森林的长圈分量均有至少 $3/5$ 的保证。有限大小的分量按可能的通过集合族共享随机源，从而控制总设置数。
- [CritRepairLocal.lean](CritRepairLocal.lean) 证明对任意固定大小上限，以高概率所有小诱导子图的边数均不超过点数。[CritHalo.lean](CritHalo.lean) 与 [CritCluster.lean](CritCluster.lean) 以极小二核作为短圈中心，逐层扩张，用度和约束阻止不同短圈的邻域相遇。[CritRegions.lean](CritRegions.lean) 收束该分区的存在性。
- [CritPatch.lean](CritPatch.lean) 与 [CritLayers.lean](CritLayers.lean) 合并内外区并均匀移动隔离层。固定任一标记点，至多一个层选择会漏掉该点。

以 $J=d^2$ 个隔离位置计，[CritBridge.lean](CritBridge.lean) 使用下界
$$
(1-1/J)\frac{1+(1-2\eta)/K}{2}.
$$
减去 $1/2$ 再乘 $d^2/\ln d$，固定 $\eta$ 后的极限是 $2(1-2\eta)/(1+\eta)$。最后可让 $\eta$ 任意小。系数与取整细节在 [CritScale.lean](CritScale.lean) 和 [CritLimit.lean](CritLimit.lean) 中。最后 [Critical.lean](Critical.lean) 代入全部已证前提。
