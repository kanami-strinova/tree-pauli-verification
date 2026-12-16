# 树图态验证研究及复核包

内部核查版本，2026 年 12 月 16 日。主文件为 [all_degrees.md](all_degrees.md)。本文的“最优”指完美完备、非自适应单比特 Pauli 测量、谱隙恰为 $2/3$，设置数允许不等权。取最大度**不超过**给定上限的树中的最坏值。

本次推导将三度树上界从 18 降到 16。对所有其他最大度上限，所得最坏值为 $3\cdot2^{\Delta-1}$。三度树只剩 $12,14,15,16$ 四个可能值。完整证明仍需外部独立复核。未公开发表，不保证文献优先权。

## 阅读顺序

1. [局部下界](prior_tree_lemmas.md) 推导相邻两点分组及 13 的排除。
2. [有限证书](finite.md) 和 [六、七叉核查](spine_check.md) 给出最大度至多 8 时的构造和全高度归纳。degree2.json 和 degree4.json 至 degree8.json 按最大度命名。三度树使用 rows16.json。17 和 18 行的旧方案一并留作对照。
3. [主证明](all_degrees.md) 第 2 至 8 节处理最大度至少 9 的情形，使用无放回抽样和非对称局部引理。这一段仅证明存在，未提供大度数的具体设置列表。第 7 节需和 check_chain8.py 的整数核查配合阅读。
4. [文献对照](originality_audit.md) 记录已有工作的相关结果及检索局限。小偏差方法可参见 [Naor 和 Naor](https://doi.org/10.1137/0222053)，局部引理可参见 [MIT 概率方法讲义](https://ocw.mit.edu/courses/18-226-probabilistic-methods-in-combinatorics-fall-2022/mit18_226_f22_lec_full.pdf#page=87)。本次候选增量在具体树族极值与全局错误控制。

## 本地复算

Python 3.10 以上，不需要第三方库。请在本目录用默认选项运行，保留断言。

~~~text
python quantum.py
python branches.py
python negative.py
python bounds.py
python check_chain8.py
python recheck_s8.py
~~~

quantum.py 从量子态振幅直接检查小树，并用二元消元检查加权证书。branches.py 用状态集合检查路径、三度树和最大度 4、5、6，默认不处理两个较大实例。negative.py 在临时副本上做故意扰动的负对照。bounds.py 复核数值门槛以及 JSON 与大实例置换的一致性。最后两个程序用两种计数实现复核八叉树的关键概率界。

六、七叉另外使用 C++17、OpenMP、64 位小端环境及 POPCNT。七叉复算需约 1.3 GB 内存。编译器为 g++。

~~~text
g++ -O3 -mpopcnt -fopenmp -std=c++17 -DB=6 check_spine.cpp -o check6.exe
./check6.exe b6.log
g++ -O3 -mpopcnt -fopenmp -std=c++17 -DB=7 check_spine.cpp -o check7.exe
./check7.exe test7.log
~~~

同名 txt 及 spine6.txt、spine7.txt 是实际运行记录。零散的搜索程序和编译所得可执行文件不在压缩包中。SHA256SUMS.txt 用于核对版本，不能证明优先权。
