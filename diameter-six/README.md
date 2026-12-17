# 直径六树的最优 Pauli 验证

研究预览 · 2026 年 12 月 17 日 · 尚未经过同行评审

目标是完美完备、精确谱隙 $2/3$，每行在每个点选 X、Y、Z 中的一种，允许任意正实数权重。直径按边计。记 $s(T)$ 为最少设置数，$L(T)$ 为满足必要邻域约束的最少行数。一般只能推出 $s(T)\ge L(T)$。下列范围均证明了等号，范围之间有交集。其余情形仍为猜想。

| 已解范围 | 方法 |
|---|---|
| 最大度不超过 7 | [计算证明](finite.md)。1,221 份代表树证书，共核验 161,869 个 Pauli 行空间。 |
| 中心为最大度点，允许并列 | [通用构造](center.md)及[独立核验](independent/center_audit.md)。 |
| 中心度为 2，分叉数与叶数任意 | [两臂证明](two.md)和[复算](two_flows.py)。含[双扫帚](local.md)。 |
| 超过阈值的分支可以压缩到七度证书，或所有高层容量自动取等 | [同步扩张引理与压缩算法](lift.md)。例如，所有二层点的度数不超过中心度时，一层分叉数可以任意大。 |
| [大参数定理](large-core.md)所覆盖的树，包括所有中心度至少 9 的树 | 给出存在性证明，程序能计算精确行数及权重分布。 |

[局部公式](local.md)的下界允许任意不等权。满足局部规则的具体行表可能漏检跨臂错误。[概率向量与最小抽样熵](probabilities.md)给出取等时每种行概率的重数。三度树任意高度的十二设置问题仍然开放。

**反例范围。** 如果有直径六的树满足 $s(T)>L(T)$，则至少有一棵反例的中心度为 3 至 8、最大度为 8 至 21，顶点数至多 1,289。[证明](large-core.md)用到了[两个边界参数的精确计数](small.md)。这部分范围尚未穷尽。

## 使用

从仓库根目录运行 Python 3.10 或以上版本，使用标准库，保留断言。每个内层数组代表一条臂，每个数是该臂一个二层点的外叶数。空数组代表紧邻中心的一片叶。

~~~sh
python -B diameter-six/solve6.py "[[2],[2]]" --check
python -B diameter-six/solve6.py "[[6],[6],[],[],[],[],[]]" --summary
python -B diameter-six/solve6.py "[[7],[3],[]]" --check
python -B diameter-six/solve6.py "[[9],[9],[8,8,8,8,8,8,8,8]]" --summary
python -B diameter-six/solve6.py "[[7],[7],[5,5,5,5,5],[6],[],[]]" --summary
~~~

依次得到九点双扫帚的 10 行协议、22 点树的 161 行概率分布、压缩扩张得到的 259 行协议、仅证明存在的例子和一个本程序尚未覆盖的例子。

* `--summary` 只计算行数和已证明的概率重数。尚未证明达到下界时，`minimum` 为 `null`。若 `method` 为 `existence-only`，目前只支持此摘要模式。
* 省略 `--summary` 会显式构造已实现的行表，输出边表与 Pauli 串。每行概率为其分子除以公共分母。测量结果的接收规则见[仓库说明](../README.md#acceptance-rule)。
* `--check` 用动态规划验证全部错误，至多 18 点时再用原始稳定子方程复算。构造规模随最大度指数增长。建议先运行摘要。

## 复算入口

以下命令从仓库根目录执行。完整证书检查见[有限证明](finite.md)，其中的命令需要切换到本目录。两个高参数概率界用有理数验证。

~~~sh
python -B diameter-six/regression.py
python -B diameter-six/test_lift.py
python -B diameter-six/check_bounds.py
python -B diameter-six/check_small.py
python -B diameter-six/center.py
python -B diameter-six/independent/center_intersections.py
python -B diameter-six/independent/envelope_audit.py 7
python -B diameter-six/two_flows.py
~~~

## 已有理论和新工作的边界

[Dangniam、Han、Zhu](https://arxiv.org/abs/2007.09713)已建立稳定子验证框架及单点限制。[Li、Wu、Li、Zhu 的补充材料 S3.1](https://arxiv.org/pdf/2612.17315#page=13)已使用共享随机性拼接相邻 GHZ 块。[主序与最小熵耦合](https://arxiv.org/abs/1901.07530)、[向量布尔函数的 Walsh 分析](https://www.math.univ-paris13.fr/~carlet/chap-vectorial-fcts-corr.pdf)本身均为已有数学工具。

本次候选新贡献是直径六的阈值下界、在上述范围内保持这个最小行数同时控制跨臂错误、以及由取等推出的行概率谱。检索未找到同一范围的公开结果。此前材料的[具体文献对照](../prior-results.md)包括重合的小例子和未公开后续工作的风险。此处的独立验证均指同一研究过程中的不同程序与推导。这些结果尚待外部复核。
