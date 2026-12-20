# 树图态最优验证的测量设置数

[English](README.md) · [审查版证明](audit/reviewed_theorem.md) · [下界](audit/inputs/prior_tree_lemmas.md) · [数值复核](audit/README.md) · [文献对比](audit/related_work_delta.md)

**研究预览，未经同行评审。** 下文是经过内部复核的研究结论，仍需外部审稿，不能据此保证文献优先权。

## 随机正则二分图态的临界谱隙

[Lean 证明与复算方法](critical-gap/README.md) · [按原问题写出的命题](critical-gap/Direct.lean) · [证明路线](critical-gap/Proof.md) · [内核重放](critical-gap/verification.txt) · [文献对照](critical-gap/Related.md)

固定 $d$，在每侧有 $N$ 点的带标号简单 $d$ 正则二分图上均匀抽样。要求非自适应局部 Pauli 测量让目标态必过。若存在与 $N$ 无关的设置数上限，使达到某谱隙的概率随 $N$ 增大趋于 1，就把该谱隙计入可达集合。其上确界记为 $\gamma_d$。预算可依赖度数和目标谱隙，方案可依图选择。Lean 证明给出

$$
\lim_{d\to\infty}\frac{d^2}{\ln d}\left(\gamma_d-\frac12\right)=2.
$$

两侧的成功概率极限也已形式化。这里没有给出每个固定度数的精确值。AI 深度参与了推导、代码和复核。

## 度序列相同，最优验证代价可相差无界

[正则图与细分图](regular-graphs/README.md) · [十页证明](regular-graphs/regularnotes.pdf)

新稿提出，在最优谱隙 $2/3$ 下，从一张四正则二分图出发，每条边各插入 96 点，可用 72 行等概率测量。把同样数量的新点集中插入一条边，对于几乎所有这样的基图，所需设置数趋于无穷。两图仍然二分，度序列和圈秩相同。AI 深度参与本稿推导与复核。有限检查已通过，渐近证明仍需独立审阅。

## 含环图与近最优谱隙

[证明与复算入口](extensions/README.md) · [仙人掌图及圈秩上界](extensions/cactusnotes.pdf) · [树与双星的谱隙权衡](extensions/gapnotes.pdf)

新稿提出，对最大度有界的仙人掌图，即使环数和环长都不限，精确达到谱隙 $2/3$ 也有统一有限的设置数上界。证明尚未给出实用数值。把目标谱隙固定在 $1/2$ 与 $2/3$ 之间时，最少设置数随最大度线性增长。一般连通图的上界还依赖圈秩。

AI 深度参与推导、编程和写作。程序核对有限证书与小图例子，无穷图族的证明仍待外部审阅。在仓库根目录使用 Python 3.11 或更新版本及 NumPy 运行 `python -B extensions/verify.py`。原有树求解器不变。

## 问题和结论

设每次实验预先决定所有顶点分别测 $X,Y,Z$ 中的哪一个。这样的一整串选择叫作一种设置。只讨论至少有一条边的有限树，目标态必须每次通过，验证谱隙恰为 $2/3$，允许各种设置的抽取概率不同。记 $s(T)$ 为树 $T$ 所需的最少设置数。对每个整数 $d\ge1$，记 $S(d)$ 为最大度不超过 $d$ 的树中 $s(T)$ 的最大值。

$$
S(d)=3\cdot2^{d-1}\quad(d=1,2\ \text{或}\ d\ge4),\qquad
S(3)\in\{12,14,15,16\}.
$$

例如，最多四个邻居的树，哪怕有一百万个顶点，也只需至多 24 种设置。把两个四度点连起来，各自再挂三片叶子，八个顶点就必须用满 24 种。这个数字限制的是需要切换的全局测量配置。每种配置仍要指定所有顶点的测量轴，实际重复实验次数也要另算。

为什么八个点就够迫使这个下界？在最优谱隙下，一个点只要不测 $Z$，它的每个邻居测不测 $Z$ 的全部组合就必须均匀出现。先看第一个中心不测 $Z$ 的设置，至少有 $2^4=16$ 种。余下设置中第一个中心测 $Z$，第二个中心一定不测 $Z$，它另三个邻居的组合还需要 $2^3=8$ 种。难点是树再怎么长、分叉再怎么多，如何让全树共用这 24 种设置，仍然检出跨分支的错误。

[Li 等的补充材料 S3.1](https://arxiv.org/pdf/2612.17315#page=13) 已有两个 GHZ 袋的拼接法，可以直接得到上述双星的上界。这里值得独立审查的是把相同预算推广到任意大小、指定最大度上限的整个树族。三度树上的 12 种设置猜想仍未证明，也没有由此得到反例。

## 直径六

[专用程序与结论](diameter-six/README.md)给出所有直径六树的局部下界。在最大度至多七、中心恰有两条臂、中心为最大度点等情形，该下界就是最少设置数。新增[同步扩张法](diameter-six/lift.md)允许同时给一层点接小星、给二层点添叶。[大参数证明](diameter-six/large-core.md)表明若有反例，必有一棵反例中心度为 3 至 8、最大度为 8 至 21，且不超过 1,289 个点。任意直径六树的等号仍是猜想。

~~~sh
python -B diameter-six/solve6.py "[[7],[3],[]]" --check
python -B diameter-six/regression.py
~~~

## 新增程序与检查

默认先求[直径不超过四的精确解](radius-two.md)或[直径五的中心边精确解](diameter-five.md)。直径五时，仅有局部均匀性已不足以保证谱隙。新构造另行控制了跨中心边的奇偶条件。详见[文献对照](prior-results.md)。其余树可用[短窗口程序](short.md)和[单指数推导](fast-proof.md)。下方两个命令分别强制使用短窗口并计算超大度数的参数。后者不申请行表内存、不产生测量方案。

~~~sh
python -B tools/solve.py examples/long_fork9.txt --method short --seed 37 --check > fork.json
python -B tools/solve.py --plan 1025
~~~

实测版用真实输入逐项检查远端条件。适用于所有充分大度数的通用模板已经写入程序，但其完整表超出普通计算机的资源，只检验了参数和组件。自动模式会记录未通过的短窗口尝试，必要时改用旧算法。使用 --method classic 可以直接重跑旧算法。

## 如何复现

使用 Python 3.10 或更高版本，在本目录运行以下命令。

```sh
python -B tools/solve.py examples/diameter5.txt --check > five.json
python -B tools/check_five.py
python -B tools/solve.py examples/double_star4.txt --check > protocol.json
python -B tools/solve.py examples/double_star9.txt --seed 37 --check > protocol9.json
python -B -m unittest discover -s tools -v
python -B audit/audit.py
```

输入每行一条边，顶点从 0 连续编号。输出中 `pauli` 按顶点编号排列，抽取概率为 `numerator` 除以公共的 `denominator`。每行要检查该测量基下所有相容稳定子，具体的测量结果符号规则见 [Acceptance rule](README.md#acceptance-rule)。

- 除直径不超过五的精确分支外，最大度 1 至 8 使用已经给出的固定置换证书。最大度 3 的方案最多有 16 种，使用不同权重。
- 对其余最大度从 9 起的树，在输入树上生成匹配，程序必做证明要求的局部事件检查。若检查失败，则重抽相应的边。对每个固定最大度，理论期望时间随顶点数线性增长，常数随最大度迅速增大。随机过程的时间估计假设每次独立抽样。`--seed` 用于复现实例。
- `--check` 额外检查实际输出。至多 18 个顶点时用原始 Pauli 方程穷举全部非零错误。更大时这个选项只追加局部检查。局部频率正确本身不能证明谱隙正确。
- 原始输入保持不变，审查版证明第 7 节已补充联合取参说明。`audit/audit.py` 默认核对已有记录，重算方法见[复核说明](audit/README.md)。

## 本次增加的内容

1. [输入树上的生成算法](algorithm.md) 把原来大度数下的存在证明转成可以实际运行的程序。[Moser–Tardos 定理 1.2](https://arxiv.org/pdf/0903.0544#page=3) 提供重采样的期望次数界。
2. [跨树高共用的有限规则](universal.md) 说明每个固定大度数也能预先选定一套有限置换表，供任意树高复用。整张表可能非常大，目前只给出证明。程序直接处理输入树需要的部分，未构造完整通用表。

以上两项均晚于原审查包。原审查文档提到的大度数仅有存在性证明，描述的是当时的版本。
