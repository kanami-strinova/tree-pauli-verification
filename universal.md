# A finite transition table for all tree heights

**Claim.** Fix a maximum degree bound $\Delta\ge9$ and put

$$
b=\Delta-1,\qquad C=b+2,\qquad m=2^b,\qquad N=3m,\qquad R=C b^{C-1}.
$$

A single table of $bR$ permutations of $N$ slots works for every finite tree with at least one edge and maximum degree at most $\Delta$. It gives $N$ equally likely Pauli measurement rows with perfect completeness and spectral gap $2/3$. Identical rows can be merged by adding their weights. The resulting upper bound is sharp in the worst case, by the double-star lower bound in the [tree lemmas](audit/inputs/prior_tree_lemmas.md).

The table can be found by randomized preprocessing in expected $b^{O(b)}$ time, independently of the input tree. For $b\ge10$, conditional on a valid local age table, one random draw of the full permutation table fails with probability less than $10^{-10}$. A deterministic check of all the constraints is still needed to certify a draw.

This extends the per-tree existence argument in [Sections 2–8 of the audited proof](audit/reviewed_theorem.md). It uses the local probability estimates there. The extension gives a bounded memory rule for reusing the same permutations at all heights. No high-degree permutation table has been generated here.

## Local data and the events to check

Use the same local age table at every vertex as in Sections 2–3 of the audited proof. Each of the $N$ local slots carries an age $i$ and a word $x\in\{0,1\}^b$. Age zero means inactive. For child direction $d\in[b]=\{1,\ldots,b\}$ the required child age is zero if $x_d=0$, and $i+1$ otherwise. The last age has $x=0$. For each direction the required ages have exactly the multiplicities in the local table.

A random transition for direction $d$ matches the parent slots requiring each age to the child slots of that age by independent uniform bijections. Together these bijections form one permutation. We treat this tuple as one random variable.

In a complete ordered $b$-ary tree, consider a window consisting of $C$ levels of edges below a vertex $r$. Sections 4–7 reduce a possible violation of the pass bound to one of two types of bad event within the window.

* **Chain.** Choose a path of length $C$ ending at $p$, a nonzero marked-child vector at $p$, the mark bits at $p$ and its parent $u$, and a distance $3\le j\le C$. Test $X_1+X_2<D_*$ for $b=8$ or $X_1+X'_2<D$ for $b\ge9$, using the counts in Sections 6–7. For the adjustment defining $X'_2$, fix the additions or deletions by local slot order at $p$ before sampling any transitions.
* **Two branches.** Choose the path to $p$ as above and a path of length $1$ to $C$ ending at $q$ outside the subtree of $u$, with $p,q$ incomparable. Choose two nonzero marked-child vectors and the three mark bits at $p,u,q$. Test whether the relaxed pass count in Section 5 exceeds $m$, including its age-two test for $b=8$.

These tests use only transitions along the chosen paths. In particular, child activity is recorded in the slot at the parent. No outgoing transition from a path endpoint is needed. The counts are invariant under any common relabeling of the rows at $r$.

Per window the respective numbers of events are bounded by

$$
M_1=C b^C 2^{b+2},\qquad M_2=2 b^{2C}2^{2b+3}.
$$

Here the choices of the second path are bounded by $\sum_{\ell=1}^C b^\ell\le 2 b^C$. With independent transitions on distinct edges of the paths, Sections 5–8 give the probability bounds

$$
(p_1,p_2)=
\begin{cases}
(2^{-60},e^{-64}) & b=8,\\
(e^{-0.09m},e^{-0.15m}) & b\ge9,
\end{cases}
\qquad 16C^2M_i p_i<1\quad (i=1,2).
$$

## Reusing transitions

A vertex carries a control state $(t,w)$ where $t\in\mathbb Z/C\mathbb Z$ is a phase and $w\in[b]^{C-1}$ remembers the most recent directions. There are $R$ states. Sample one independent transition $P_{s,z}$ for each phase $s$ and each word $z\in[b]^C$, using the last letter of $z$ as its direction. On descending from $(t,w)$ in direction $d$, use

$$
P_{t+1,wd}\quad\text{and move to}\quad
(t+1,\operatorname{suffix}_{C-1}(wd)).
$$

All phases are read modulo $C$. Each repeated index denotes exactly the same permutation.

**Distinct edges in a window have distinct indices.** Edges at steps $k=1,\ldots,C$ from its root have different phases for different $k$. At a fixed step $k$, the last $k$ letters recover the entire path from the window root. Thus two paths share variables exactly on their common prefix. Each individual event has the same distribution as in the independent-edge argument.

The row permutation accumulated on the way to $r$ can depend on variables reused inside its window. For every realization it simply permutes the rows being counted. Evaluate the event using the local slot numbers at $r$ directly, without conditioning on the incoming permutation. This makes each event a function only of its listed path variables.

It suffices to check all events for each of the $R$ possible window-root states. This is a finite family of at most $R M_i$ events of type $i$, independent of the actual tree.

## Counting dependencies and finding the table

Fix one variable $P_{s,z}$ and suppose it occurs at step $k$ along a path of length $\ell\ge k$. The root phase must be $s-k$. The final $C-k$ letters of the root memory are fixed by the beginning of $z$, leaving $b^{k-1}$ possible memories. The first $k$ directions of the path are fixed by the end of $z$, leaving $b^{\ell-k}$ continuations. Hence the number of pairs of a root state and this path is at most

$$
b^{k-1} b^{\ell-k}=b^{\ell-1}.
$$

This replaces the factor $b^\ell$ in the per-window count by $b^{\ell-1}$, already accounting for all possible root states. Sum over at most $C$ steps and, for the second event type, over which path contains the variable. The other path can be counted without restrictions. A variable occurs in at most $CM_1/b$ chain events and $2CM_2/b$ two-branch events.

An event uses at most $2C$ variables. Join events that share a variable. Each event therefore has at most $4C^2M_i/b\le 2C^2 M_i$ neighbors of type $i$, and it is independent of the joint collection of its nonneighbors. Set $z_i=1/(8C^2 M_i)$. The sum of the neighbor parameters is at most $1/2$, so the product of their $1-z_i$ factors is at least $1/2$. The probability bound $p_i<z_i/2$ verifies the asymmetric local lemma condition.

Start with an independent draw of all $bR$ variables. While a bad event holds, resample all its path variables independently, including every age group of each selected variable. By [Moser and Tardos, Theorem 1.2](https://arxiv.org/pdf/0903.0544#page=3), the algorithm terminates almost surely with a valid table. Its expected number of resampling steps is at most

$$
\sum_{i=1}^2 R M_i\frac{z_i}{1-z_i}
\le \frac{R}{2 C^2}.
$$

Each step may affect many events. This bound counts resamplings only.

## A simpler sampling argument for $b\ge10$

For this range even the union bound on all root states gives

$$
\Pr(\text{some bad event})\le
R M_1 e^{-0.09m}+R M_2 e^{-0.15m}<10^{-10}.
$$

Indeed, with natural logarithms,

$$
\begin{aligned}
\log(RM_1)&=2\log C+(2C-1)\log b+(b+2)\log 2,\\
\log(RM_2)&=\log C+(3C-1)\log b+(2b+4)\log 2.
\end{aligned}
$$

At $b=10$, the upper bounds $\log 12<2.485$, $\log 10<2.303$, $\log 2<0.694$ give respective values below $66.27$ and $99.75$. These logarithm bounds follow by summing the positive exponential series through degree 15. Subtracting $92.16$ and $153.6$ gives exponents below $-25$ and $-53$. At each subsequent increment of $b$, every positive summand in the two logarithms grows by a factor less than two. Indeed each linear factor and each logarithmic factor grows by at most $1.1$ for $b\ge10$. The subtracted quantities double. Thus the upper bound stays below $e^{-25}+e^{-53}<10^{-10}$.

One can therefore sample the entire table, check every constraint, and start over on failure. The probability estimate concerns the table draw after fixing the local age data.

## Preprocessing cost and use on a tree

Use the [supplied local age data](audit/inputs/) for $8\le b\le12$. For $b\ge13$ uniformly permute the nonspecial complement pairs into the prescribed groups and check $D(h)\le m/14$ for every nonzero $h$. The failure bound $2^{2b-2}e^{-m/210}$ from Section 3 is below $1/2$ already at $b=13$ and decreases. Direct checking costs $O(bm^2)$ operations per draw.

For clarity, a conservative time bound suffices. Write $M=M_1+M_2$. Use a word RAM with words large enough for table indices, event indices and local slots, of order $\log(bNRM)$ bits. Uniform draws from bounded integer ranges can be implemented by rejection from random words in expected constant time. A full transition draw costs $O(N)$ expected operations with precomputed age groups. One event can be checked by tracing $N$ slots along at most two paths and computing the local parities, in $O(CbN)$ operations. Enumerating all candidates, even counting unused choices in the bounds, uses at most $O(CbNRM)$ operations per full scan.

A simple implementation restarts the entire scan after each resampling. Including the initial draw, its expected preprocessing time is at most

$$
O\!\left(bm^2+bRN+
\left(1+\frac{R}{2C^2}\right)CbNRM\right)
=b^{O(b)}.
$$

The term for a scan also covers redrawing up to $2C$ transitions. For $b\ge10$ the full-table retry method needs fewer than $(1-10^{-10})^{-1}$ draws in expectation if the strict probability bound is used. These are theoretical expected bounds. Even one scan is extremely large. The validity check is exact and a successful table can be retained indefinitely.

For a given tree, root it at a leaf and assign distinct directions to the children at each vertex. Choose any starting control state and identify the global rows with the root slots. Propagate slot numbers by the fixed permutations. Each row measures $Z$ at inactive vertices and $X$ or $Y$ at active vertices according as their number of active neighbors **in the given tree** is even or odd. Use the component stabilizer tests of Section 1.

To justify the boundary, add at least $C+1$ virtual ancestors and complete the needed child positions. The last $C-1$ directions into the chosen root can realize any starting memory, and the initial phase can be adjusted freely. A common relabeling realizes the desired root slot order. Extend every mark set by zeros. The full windows then give pass count at most $m$ by Sections 4–7. Every active component intersects the retained tree in a connected set or the empty set, by uniqueness of paths. Restriction preserves the parity tests after recomputing the Pauli labels. A single mark passes exactly $m$ rows, proving equality of the gap.

After preprocessing the transition table occupies $O(bRN)$ words. The $R$ control states select transitions. Generating one global row also requires its current local slot, with $N$ possibilities. Generating all row labels on an $n$-vertex tree takes $O(nN)$ operations by a traversal followed by active-degree parity counts along the edges.

The result covers the specified Pauli protocol on finite trees. The small-degree constructions in Section 1 are separate. In particular this argument leaves open whether twelve rows suffice for every subcubic tree.
