# Exact support for diameter-five trees

[Code](tools/diameter_five.py) · [Independent Pauli check](tools/check_five.py) · [Local constraints](audit/inputs/prior_tree_lemmas.md) · [Diameter at most four](radius-two.md)

This is a research result under review. Settings are nonadaptive strings of single-qubit Pauli measurements with perfect completeness, spectral gap $2/3$, and arbitrary positive weights. Use the canonical compatible-stabilizer test. Strengthening an arbitrary perfect-completeness row to the canonical test preserves the support bound. All lower bounds below apply before imposing any common denominator.

## Inputs and answer

A tree of diameter five has a unique middle edge. Call its endpoints left and right. The $p$ other left neighbors are the left arms. Arm $i$ has $\ell_i$ external leaves. Use $q$ and $r_j$ on the right. Some counts may be zero, but each side has at least one positive count. Define

$$
a=2^p,\quad b=2^q,\quad u_i=2^{\ell_i},\quad v_j=2^{r_j},\quad
U=\max_i u_i,\quad V=\max_j v_j,\quad M=\max(a,b,U,V).
$$

One means active ($X$ or $Y$), zero means blocked ($Z$). Use three sectors $AB=01,10,11$ for the activity of the left and right centers. Set

$$
C_{01}=\max(U,b),\quad C_{10}=\max(a,V),\quad C_{11}=\max(a,b),
\qquad k_A(t)=A\,|\{i:u_i>t\}|,\quad l_B(t)=B\,|\{j:v_j>t\}|.
$$

For each sector let $C=C_{AB}$. The inner sum runs over powers of two starting at $C$ and strictly below $M$. An empty sum contributes zero. The minimum number of distinct settings is

$$
s(T)=\sum_{AB\in\{01,10,11\}}\left[C_{AB}+
\sum_{t=C_{AB},2C_{AB},\ldots<M}
t\left(1-2^{-\max(k_A(t),l_B(t))}\right)\right].
$$

For example, one arm of two leaves on each side gives sector counts 4, 4 and 3, hence 11 settings for the [eight-vertex example](examples/diameter5.txt). The six-vertex path gives 2, 2 and 2. The function `costs([2],[2])` returns the three counts without building any rows.

## Why every protocol needs that many rows

Rescale probabilities by three. Each sector then has mass one by the single-site and adjacent-site constraints. Within a sector, the pattern $x$ of active left arms is uniform over $a$ possibilities if $A=1$, and all arms are active if $A=0$. Similarly write $y$ on the right. These are marginal facts. No independence between $x,y$ is assumed.

On an active arm $i$, fixing its center bit and all its external leaf bits specifies a neighborhood pattern of mass $1/u_i$ across the whole protocol. Thus a row in this sector has mass at most $1/F$, where

$$
F=\max\big(\{C\}\cup\{u_i:x_i=1\}\cup\{v_j:y_j=1\}\big).
$$

A blocked center contributes its largest arm bound because every one of its arms is active. An active center contributes its own pattern bound. Summing mass times $F$ over the sector gives a lower bound on its support. Expand $F=C+\sum_{C\le t<F}t$ over dyadic thresholds. At each $t$, the two sides have masses $1-2^{-k_A(t)}$ and $1-2^{-l_B(t)}$ for exceeding $t$. Their union has mass at least the larger one, which yields the formula.

## Attaining the bound

In a sector with one active center, take its patterns uniformly and split each pattern into rows of mass $1/F$. In sector 11, sort each side's patterns by the largest active arm demand (use 1 for the empty pattern). Replicate the sorted lists to length $D=\max(a,b)$, repeating each item $D/a$ or $D/b$ times. Pair equal positions and split each position into $F/D$ rows of mass $1/F$. Both exceedance events are suffixes of the same list. This simultaneously minimizes their union at every threshold, the elementary discrete case of the [comonotone coupling](https://arxiv.org/pdf/1512.03232#page=8).

**Exception.** If $p=q=1$ and $\min(U,V)=2$, reverse the right list for sector 11. This leaves the cost unchanged because one arm demand never exceeds $C_{11}$. It prevents both arms from being active there.

It remains to assign external leaf patterns. Give blocked arms only active leaves. For a left arm $i$ that is active, proceed as follows, and apply the reflected rule on the right.

* When $A=1$, the arm is active with mass $1/2$ in each of the two sectors. If $u_i<a$, distribute all $u_i$ leaf patterns uniformly within each sector. This is feasible since $1/(2u_i)\ge1/a$. If $u_i\ge a$, call the arm large. Fix one distinguished leaf bit equal to $B$ and distribute the remaining bits uniformly. Each pattern used in that sector receives mass $1/u_i$.
* When $A=0$, the arm is always active. Use all its leaf patterns uniformly. For a large arm outside the exception, additionally make its distinguished bit balanced conditional on each $y_j=1$. If $q\ge2$, use $y_1\oplus y_2$. If $q=1$, a large left arm implies $U\ge4$ outside the exception. Each of the two $y$ values then has an even number of equal-weight rows. Split each list in half for the distinguished bit.

Each uniform allocation can be made independently for each arm. Process rows from largest mass to smallest inside the appropriate group. Fill one leaf-pattern quota before proceeding to the next. The current row mass divides the quota and every previous row mass, so no boundary can be crossed. This is the divisible-size packing principle, also studied in [Coffman, Garey and Johnson](https://doi.org/10.1016/0885-064X(87)90009-4). All local constraints now hold, including at the leaves. These constraints alone do not guarantee the gap at diameter five.

## The cross-edge test

A nonzero graph-basis error is a set of marked vertices. It passes exactly when every active component contains an even number of marks. If one side has no marked external leaves, prune all external leaves on that side. This preserves the parity tests and projects the local distributions to a tree of diameter at most four. Its [local sufficiency proof](radius-two.md) bounds passing mass by one.

Now both sides have marked external leaves. Every arm containing one must be active. If at least two such arms are on the left, sectors 10 and 11 each pass at most $1/4$ by joint uniformity at the left center. In sector 01 the isolated component of either marked arm has even parity at most half the time. The right-hand case is symmetric. If a side has just one such arm but another arm root is marked, blocking that center forces an odd component. Each remaining sector passes at most $1/2$.

Only one marked arm per side remains, possibly including marks on the centers and the roots of the two arms. In the exception, sector 11 always fails, and the other two sectors pass at most $1/2$ each. Otherwise let $P,Q$ be the marked parities inside the two active arms, including their respective roots. Write $\alpha,\beta$ for the two center marks. In addition to both arms being active we need

| Sector | Necessary parities |
|---|---|
| 01 | $P=0,\ Q=\beta$ |
| 10 | $P=\alpha,\ Q=0$ |
| 11 | $P\oplus Q=\alpha\oplus\beta$ |

On a side with its center and arm active, a marked arm parity is either balanced in both sectors or constant in each sector with opposite values across the two. Only a large arm with the distinguished leaf as its sole marked external leaf can be of the second type.

* If both parities are balanced, 01 and 10 each pass at most $1/4$, and 11 passes at most $1/2$.
* If $P$ is balanced and $Q$ is constant, 01 may have zero passing rows, in which case the other two bounds of $1/2$ suffice. Otherwise $Q=\beta$ on the relevant rows in 01, hence $Q\ne\beta$ in 11. Bound 10 by the mass of the active left arm with $P=\alpha$ and 11 by its mass with $P\ne\alpha$. Each is $1/4$. This step does not condition the balanced parity on the opposite arm. The reflected case has identical bounds.
* If both are constant, the distinguished-bit rule in 01 makes $P$ balanced given that the opposite arm is active. This gives $1/4$. Likewise 10 gives $1/4$ and 11 gives at most $1/2$.

Total passing mass is at most one in every case. A single mark attains one, giving the exact gap. Together with the support lower bound, this proves minimality.

## Checks

Run `python -B tools/check_five.py`. It enumerates pairs of integer partitions of the side sizes, unordered under exchange of the two sides. With the default limit of 16 vertices this covers 2,091 non-isomorphic trees and 79,408,149 nonzero graph-basis errors summed across them. The checker computes compatibility from the actual Pauli strings by binary elimination, independently of the component argument. It compares the number of generated rows to the sorted-list cost. Exhaustive finite checks test the implementation. The all-size lower bound comes from the argument above.
