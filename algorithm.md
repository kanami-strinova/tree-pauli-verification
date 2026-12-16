# Generating the protocol on one tree

[Main proof, Sections 2–8](audit/reviewed_theorem.md) · [Implementation](tools/large.py) · [Alternative universal table](universal.md)

## Result and cost

For a finite tree on $n\ge2$ vertices with maximum degree $\Delta\ge9$, put
$b=\Delta-1$, $m=2^b$, $N=3m$, $C=b+2$. Under the probability estimates in the main proof, there is an always-checked randomized construction with expected time $n\,b^{O(b)}$ and at most $N$ global Pauli settings. In particular the dependence on $n$ is linear at each fixed degree. The constant can be very large. This is an expected algorithmic bound in the random word RAM model with words large enough for the relevant indices. It is not a wall-clock or memory guarantee.

The smaller degrees use precomputed certificates and take linear time for fixed degree. The degree-three guarantee is 16, with unequal probabilities allowed. The output count is a worst-case guarantee. There is no minimization step for the individual tree beyond merging identical words.

## Keeping only relevant paths

Root at a leaf. Number the real children at each vertex from zero. Use the full age table of the main proof even if some child positions are missing. Add $C+1$ ancestors above the root using direction zero. No added vertex carries a mark. A possible parent $p$ of a deepest mark must have at least one **real** child. Thus there are at most $n$ choices of $p$, including the first added ancestor. For each, store the path from $p$ up to its ancestor $r$ at distance $C$. At most $2b^C$ vertices are strictly below $r$ within this window. In the second branch, retain candidate parents $q$ among these vertices only if they have real children, are incomparable with $p$, and are outside the subtree of the parent $u$ of $p$. Use only nonzero mark vectors on real children. A lack of marks on the added vertices can only reduce the set of potential witnesses.

The proof in Section 4 handles siblings, immediate-neighborhood marks and distance two without random events. Every other possible failure is covered by a stored path or a stored pair of paths. In a completed tree all other independent matchings can be supplied arbitrarily once these events are excluded. Activity of a leaf is a bit in the parent word. Virtual ancestors change only the common indexing at the actual root. Recompute active degrees in the original tree to assign $X,Y$.

## What the checker calculates

Use the definitions of $h,W_i(h),X_1,X_2,j$ and $G$ from the main proof. All computations are on bitsets of rows, in the local coordinates of $p$. Matching variables are whole permutations with independent bijections for the different age groups. An upward step uses the inverse permutation. Going up to $r$ and back down to $q$ gives the row order for comparing the two branches. The common prefix cancels, although it may still be declared part of the event scope.

The table stores $2W_i(h)$ by the integer Walsh–Hadamard transform. The special $b=8$ input is fixed by digest. For $b\ge9$ the code checks $7\sum_i |2W_i(h)|\le m$ for all $h\ne0$. At $b\ge13$ repeat the table draw until that condition holds. The Section 3 bound gives fewer than two independent draws in expectation.

* A chain event uses a nonzero $h$, two mark bits and a distance $3\le j\le C$. In the set of rows with $v_j$ blocked, count the age-one and age-two rows meeting their respective parity tests. Take the smaller of the two possible age-one counts since either age-one bit is possible for either age-two bit. With $\sigma=+1$ for the even age-two test and $-1$ for odd, reject the matching when
$$
X_1+X_2 < \sigma\sum_{i=2}^{\ell} W_i+\sum_{i=\ell+1}^{C}|W_i|,
\qquad
\ell=\begin{cases}\min(j-1,4)& b=8,\\ 2 & b\ge9.\end{cases}
$$
  The code doubles both sides. For $b\ge9$ this is the unadjusted sufficient check of Section 6. Write $D=\sum_{i\ge2}|W_i|$. If $\sigma W_2\ge0$, the adjusted $X'_2$ in the proof is at most $X_2$. Otherwise the right side is $D-2|W_2|$ and $X'_2\le X_2+|W_2|$. In either case a violation implies $X_1+X'_2<D$. Thus the probability estimate still applies.
* For two branches, $G$ consists of the age-at-least-two rows of $q$ and its age-one rows satisfying the prescribed parity. At $p$ keep ages at least three and require the appropriate parity at both ages one and two. Reject the matching if the intersection with $G$ exceeds $m$ for any of the two nonempty child vectors and three mark bits. For $b\ge9$ Section 5 drops the age-two parity test in its probability bound, so this event is a subset of the event estimated there. For $b=8$ it is exactly the stated test.

## Resampling

Index a group by $p$ or by $(p,q)$. Each individual event in a group has the same declared variables, namely all edges of its path or path pair. Extending an event's scope to both full paths only enlarges the dependency graph up to the bounds already used in Section 8. The code detects the existence of a violated individual event, then resamples **all** edge variables in that scope, including their age-zero groups. This is equivalent to selecting the first violated individual event in the group. The probability bound for an individual event is never applied to a union of events.

A queue tracks groups that may have changed. The reverse index lists every group touching each edge. Every resampling requeues all such groups, including the one just resampled. An additional full scan precedes output. Acceptance of the local constraints is deterministic for each candidate. A seed switches to a reproducible pseudorandom example. The expected-time proof assumes fresh independent random draws.

There are at most $n$ window roots relevant to marked children. Let $M_i$ and $z_i=1/(8C^2 M_i)$ be as in Section 8. By [Moser and Tardos, Theorem 1.2](https://arxiv.org/pdf/0903.0544#page=3), the expected number of resamplings is at most

$$
n\sum_{i=1}^2 M_i\,\frac{z_i}{1-z_i}\le \frac{n}{2C^2}.
$$

For each $p$, the path lists and the groups generated by querying the descendants of its window root cost $b^{O(b)}$ operations. The number of groups affected by one resampling and the work of checking each group are also $b^{O(b)}$, by the shared-edge bound and direct enumeration. Thus construction, rescans and output fit the claimed expected bound. Crucially, no full scan is required after each repair.

## A bound on the first draw

Conditional on a valid age table, write $p_1,p_2$ for the per-event probability bounds of Sections 5–7. Counting actual candidates by $p$ gives

$$
\Pr(\text{at least one violation})\le
n\left(4Cm\,p_1+16b^C m^2\,p_2\right)<2\cdot10^{-13}n .
$$

For $b=8$, the terms in parentheses are bounded above by $8.89\cdot10^{-15}$ and $1.806\cdot10^{-13}$, using $2^{-60}$ and $e^{-64}$. For $b=9$ they are below $2.20\cdot10^{-16}$ and $5.84\cdot10^{-17}$ using $e^{-0.09m}$ and $e^{-0.15m}$. For larger $b$, the positive logarithms of the prefactors grow by factors less than two at each step while the negative exponents double. Each term is therefore at most the square of the preceding one. This is only a first-draw bound. The algorithm checks every candidate and does not rely on a failure probability being small for a particular input size.

## Validation boundary

The implemented high-degree algorithm always runs its proof-based checks. The extra `--check` option independently checks the actual Pauli words and computes the full graph-basis spectrum only for $n\le18$. For larger $n$, the extra checks are local. The special small-degree certificates are checked separately in the [audit](audit/README.md). None of these checks replaces external mathematical review.
