# 随机正则二分图态的临界谱隙

**Research preview.** For a uniform labelled simple $d$-regular bipartite graph with $N$ sites per side, let $\gamma_d$ be the supremum of gaps achievable with probability tending to one by nonadaptive local Pauli measurements with perfect completeness. The bound on the number of distinct settings may depend on the degree and gap, and must be fixed before $N$ grows. Each graph may use its own protocol. The formal result below takes the degree limit last. Start with [the direct statement](Direct.lean), [build log](verification.txt) and [prior work](Related.md). AI contributed extensively to the derivation, implementation and checking. This work has not been peer reviewed.

**研究预览，未经同行评审。** AI 深度参与了推导、代码与核验。方法与已有研究有重合，见[文献对照](Related.md)。这里核对的是临界谱隙的渐近常数及两侧概率，不涵盖其他研究笔记中的全部结果。

## 主定理

[Critical.lean](Critical.lean) 中的 `Comb.Critical.critical_gap_constant_two` 证明

$$
\lim_{d\to\infty} \frac{d^2}{\ln d}\left(\gamma_d-\frac12\right)=2.
$$

该声明没有待用户提供的数学前提。下界的随机着色、上界的核心秩与森林估计，以及短圈隔离都包含在源码中。证明路径见 [Proof.md](Proof.md)。

[CritThreshold.lean](CritThreshold.lean) 的 `Comb.Critical.critical_threshold` 还给出了两侧的成功概率。固定任意 $0<\varepsilon<2$，对充分大的 $d$，

- 在 $1/2+(2-\varepsilon)\ln d/d^2$，存在固定预算 $S$，成功概率趋于 1。
- 在 $1/2+(2+\varepsilon)\ln d/d^2$，对每个固定预算 $S$，成功概率趋于 0。

两个概率极限中的变量都是每侧顶点数 $N$。定理不判断首项恰为 2 时的等号情形，也不给出小度数的精确值。

## 定义与范围

- [CritModel.lean](CritModel.lean) 定义 `Regular`、`sample`、`Whp`、`Achieves`、`Attain`、`gamma`。两侧是给定且带标号的两个 $N$ 点集合，样本在简单 $d$ 正则二分图上均匀抽取，无连通性条件。每张图可单独选择方案。预算 $S$ 可以随 $d$ 和目标谱隙改变，必须在 $N$ 趋于无穷前固定。
- [QState.lean](QState.lean)、[Quantum.lean](Quantum.lean) 和 [CritGap.lean](CritGap.lean) 定义复振幅、归一化 Born 概率、实权重、随机接受函数与谱隙。每行是逐点非自适应的 Pauli 设置。目标态必须以概率 1 通过，每个非零正交态的接受率至多为 $1-\nu$。未纳入自适应测量、噪声或一般局部 POVM。
- [CritBaseline.lean](CritBaseline.lean) 的 `distinct_iff` 证明按不同全局设置数计费与允许合并重复行等价。`baseline` 给出两行的 $1/2$ 下界。`gamma` 在 $[0,1]$ 取上确界，显式加入 0 不会改变它。无需假设上确界可达。
- [CritThreshold.lean](CritThreshold.lean) 的 `whp_iff` 将计数式还原为通常的概率趋于 1。均匀样本在 $N\ge d$ 且 $N>0$ 时非空，由循环移位构造保证。
- 此处“常数”只要求与 $N$ 无关。证明允许很大的设置预算，不提供实验可行性或可行运行时间保证。

## 按原问题核对定理

[Direct.lean](Direct.lean) 直接写出下面这个上确界，其中 $s(G,\nu)\le S$ 指存在符合预算的协议。

$$
\sup\{\nu\in\mathbb R\mid\exists S\in\mathbb N,\ \lim_{N\to\infty}\Pr[s(G_{N,d},\nu)\le S]=1\}.
$$

| 要核对的内容 | 可检查的位置 |
|---|---|
| 按出现过的不同全局轴串计数，重复设置只算一次 | `direct` 用 `(univ.image P).card`，配合 [`distinct_iff`](CritBaseline.lean) |
| 允许不等权和按整串结果随机接受，检验所有非零正交向量 | [`Rule`](Quantum.lean)、[`readout`](QState.lean)、`direct`。零权设置可删去 |
| 以满足条件的图数除以全部带标号简单正则二分图数 | `rawProb`、`raw_eq` 与 [`Regular`](CritModel.lean) |
| 在所有实数上取上确界，预算固定在图规模极限之前 | `rawSet`、`raw_supremum` |
| 主极限与两侧概率 | `raw_limit`、`raw_threshold` |

这里的谱隙用正交补上的最大接受率定义。对完美通过目标态的验证算符，这对应于 1 减去按重数计的第二大特征值。Lean 从接受率的变分表述开始，未另证算符谱定理。`raw_supremum` 证明了两个数学定义等价，`raw_limit` 和 `raw_threshold` 复用了主证明。将自然语言与这些定义逐项对照仍需要读者判断。

## 重放

固定 Lean 4.19.0、mathlib v4.19.0、Python 3.9 或更高版本。使用 elan / Lake 的新目录可按下列顺序操作，首次获取依赖需要联网。包中未包含工具链和 mathlib 缓存。

```sh
lake update
lake exe cache get
lake env python verify.py
```

在使用 `python3` 作为命令名的系统上，将最后一行改为 `lake env python3 verify.py`。默认并行度为 3，可用环境变量 `PROOF_JOBS` 调低。审计可能需要较多内存。

[verify.py](verify.py) 在空临时目录内只复制 Lean 源码，逐模块构建，警告视作错误。它还核对模块清单并扫描占位符。[Audit.lean](Audit.lean) 检查本项目定理的公理依赖，再用 Lean 自带的 Replay 将声明送回内核。不同模块的私有辅助定理在去掉模块前缀后可能重名，因此按导入顺序分组，每组加载已构建的依赖，检查该组每条定理在重放前不存在且重放后存在。每条项目定理都计入核对。外部依赖使用已安装的 Lean 和 mathlib。

本版的 [verification.txt](verification.txt) 记录了本地缓存环境下的干净重建和重放。检查覆盖 115 个证明模块，共 1487 条定理声明，计数含自动生成的辅助引理。项目依赖的基础公理为 `propext`、`Classical.choice`、`Quot.sound`。这些数字不表示独立研究成果的数量。

如只需浏览关键定义，先读 [CritModel.lean](CritModel.lean) 和 [CritGap.lean](CritGap.lean)，再打开 [Critical.lean](Critical.lean) 与 [CritThreshold.lean](CritThreshold.lean)。只复制入口文件无法编译。本目录的 [SHA256SUMS.txt](SHA256SUMS.txt) 可用于比对解压后的原始文件。


## 可选的独立小图检验

在本目录使用装有 NumPy 的 Python，保留默认断言设置。下面两项另行计算矩阵，用来排查建模错误，不参与 Lean 证明。

```sh
python check_matrices.py
python check_postprocessing.py
```

- [check_matrices.py](check_matrices.py) 从稳定子投影构造态，再对完整测量矩阵核对规范接受规则，包括非对角项。遍历一至四点全部带标号简单图，另加六圈和 $K_{3,3}$，共 77 张图、6879 个图与设置的组合、171183 次非空标记检验。
- [check_postprocessing.py](check_postprocessing.py) 给出一个两比特例子。指定一种完美接受规则后，正交图基上最大的接受率为 $13/16$，正交补上的最大接受率却为 $(7+\sqrt{37})/16$。用同一组设置和权重改为只接受目标态可能产生的结果，后者降到 $3/4$。这说明 [`gap_iff`](CritGap.lean) 中对接受规则的存在量词为何重要。
