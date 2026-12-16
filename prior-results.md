# Prior results and scope of the diameter claims

Public sources checked on 17 December 2026. This is a literature comparison, not a certification of priority. We looked for both optimal spectral gap and minimum support at that gap. Minimizing the number of settings with only a positive gap is a different objective.

## Direct overlaps

* [Li, Han and Zhu, Proposition 1](https://arxiv.org/pdf/1909.08979#page=4) give the optimal Pauli protocol and uniqueness for GHZ states. A star is locally Clifford equivalent to GHZ. The star count $1+2^{n-1}$ is known.
* [Dangniam, Han and Zhu, Theorems 2 and 3](https://arxiv.org/pdf/2007.09713#page=10) provide the stabilizer framework and single-site restrictions. Their [Table I](https://arxiv.org/pdf/2007.09713#page=25) includes explicit optimal-gap examples. [Their code](https://github.com/Ninnat/graph-state-verification) is a useful baseline. We do not infer minimum support from a list of feasible protocols.
* [Li, Wu, Li and Zhu, Supplement S3.1](https://arxiv.org/pdf/2612.17315#page=13) couple two adjacent GHZ blocks using shared random bits. With center degrees $d_1,d_2$ their support is $u+v+\max(u,v)$, $u=2^{d_1-1}$ and $v=2^{d_2-1}$. This already gives the double-star upper bound. Their general cut construction uses conditional independence. Our diameter-five construction deliberately couples the arm patterns across the middle edge, so the crossing parity check is needed.
* A common-quantile coupling is a standard extremal coupling, see [Puccetti and Wang, Theorem 2.1](https://arxiv.org/pdf/1512.03232#page=8). Exact packing by divisibility also has classical precedents, including [Coffman, Garey and Johnson (1987)](https://doi.org/10.1016/0885-064X(87)90009-4). Neither device in isolation guarantees the quantum gap. At diameter five, pairing the patterns without protecting the marked-arm parities can fail even on a path.

## Checkable small examples

The middle column gives the number of settings in the published example. The last column gives the minimum by the proofs here. Labels in the tests start at zero.

| Tree in Dangniam, Han and Zhu | Listed | Minimum |
|---|---:|---:|
| [No. 12](https://arxiv.org/pdf/2007.09713#page=26), center neighbor degrees 3 and 2 | 11 | 10 |
| [No. 14](https://arxiv.org/pdf/2007.09713#page=26), six-vertex path | 8 | 6 |
| [No. 23](https://arxiv.org/pdf/2007.09713#page=28), center neighbor degrees 4 and 2 | 19 | 18 |
| [No. 24](https://arxiv.org/pdf/2007.09713#page=28), center neighbor degrees 3 and 3 | 11 | 11 |

These are comparisons to Table I, not a claim of the first protocol for each example. In particular the six-vertex path also follows by pruning the eight-vertex path in [Li et al., Fig. 2](https://arxiv.org/pdf/2612.17315#page=3). The seven-vertex 11-setting construction predates this work. [Unit tests](tools/test_five.py) check the counts and gaps.

## What remains to be checked by others

We have not found a published general statement with the same diameter-four local sufficiency boundary, or the same per-tree optimum for all diameter-four or diameter-five trees. The candidate contribution is the reduction of arbitrary positive weights to matching threshold bounds together with a construction controlling all crossing errors. See [diameter at most four](radius-two.md) and [diameter five](diameter-five.md). The [degree comparison](audit/related_work_delta.md) concerns a separate worst-case theorem.

Coverage is incomplete. [Reference 49 of Li et al.](https://arxiv.org/pdf/2612.17315#page=6) lists unpublished work on cluster states. We did not locate a public manuscript for it. Only the abstract of [Xu et al., Phys. Rev. A 110, 012606](https://journals.aps.org/pra/abstract/10.1103/PhysRevA.110.012606) was available in our review. A constant-setting guarantee for all two-colorable graphs cannot by itself guarantee the exact $2/3$ gap in this model, since stars are two-colorable. More specialized results in inaccessible material remain possible.
