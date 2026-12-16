# Short-window generator and verification boundaries

[Parameter proof](fast-proof.md) · [Original event bounds](audit/reviewed_theorem.md) · [Per-tree long-window algorithm](algorithm.md) · [Exact small-radius solution](radius-two.md)

## How to run

~~~sh
python -B tools/solve.py examples/long_fork9.txt --method short --seed 37 --check > fork.json
python -B tools/solve.py examples/double_star9.txt --method short --seed 37 --check > star.json
python -B tools/solve.py examples/seven.txt --check > seven.json
python -B tools/solve.py --plan 1025
python -B -m unittest discover -s tools -v
~~~

The default mode first checks if the diameter is at most five. If so, it produces a minimum-support solution using [the radius-two formula](radius-two.md) or [the central-edge formula](diameter-five.md). For the remaining trees it uses the existing certificates at degrees up to eight. At higher degree it tries the short construction, with the finite-size safeguard below. The old generator is accessible with `--method classic`. The option `--method short` forces one short attempt, reports failure if its certificate fails and never switches algorithms. Diagnostics on stderr describe the actual path taken. The separately labelled `--plan` command only computes sizes and checks parameters.

## Common steps

Use $b=\Delta-1$, $m=2^b$, $C=b+2$. There are $3m$ local slots. The virtual chain has $C+3$ ancestors above a real leaf. The search radius is $R$, and the number of slots at ages greater than $R$ is $H=m2^{1-R}$. Fixed global rows, called probes, are assigned local slots before any ordinary edge permutations are drawn. At each vertex, each age group of free probes is drawn jointly without replacement. Failed balance tests redraw the entire free group. Every forced probe at ages 1 through $R$ gets a remaining slot with its required bit. Age zero automatically has all child bits set. The assignment at a child respects the age prescribed by the parent, including the two virtual levels used to force the far endpoint.

Each edge permutation fixes every designated probe pair. The remaining slots within each age are matched uniformly. After a failed local test, resample all ordinary slots of every edge in its scope while keeping the same probes. Only affected groups return to the queue. All groups are rescanned before accepting. Use fresh independent draws in the expected-time argument. A user seed is a reproducible test facility.

The age-two test in the code works with the unadjusted sum and a signed threshold, as in [the original algorithm](algorithm.md). Adding the same margin to the threshold preserves its comparison to the adjusted random variable. Requiring parity at age two on the first branch makes the bad fork event a subset of the event bounded by the proof.

For a fork let $P_i,Q_i$ be rows of age $i$ on the two branches. Age one at $p$ and age two at $p$ share the same child vector $h$ but have independent required signs. Let $U(D)$ be the maximum allowed count for $p$ in region $D$, treating $P_{\ge3}$ as always allowed. Let $V(D)$ be the maximum allowed count from $Q_1$ inside $D$. Two upper bounds on the joint count are

$$
U(Q_{\ge2})+V(P_{\ge1}),\qquad
U(Q_{\ge1})-|P_{\ge3}\cap Q_1|+V(P_{\ge3}).
$$

The first relaxes the $p$ parity on $Q_1$. The second relaxes the $q$ parity on $P_1\cup P_2$. If either bound certifies a group, no pairwise scan is needed. Otherwise the exact original intersection loop runs. A loose bound alone never causes resampling.

## Finite-size branch

For $8\le b<1024$, the program uses $R=\min(b,\max(6,\lceil\log_2 b\rceil+2))$. It selects two templates for actual target pairs, checks short chains with margin $H$ and short forks with threshold $m$. The exact near witnesses obey the proof with the high-age tail charged at most $H$. Every distant obligation is checked directly over **all rows**, including probes, in a common ordering. The code checks every chain ancestor at distances $R+1,\ldots,C$ and each incomparable marked-child parent outside the short window but within the full window and no deeper than $p$. Real child masks suffice since all auxiliary marks are zero.

For every such $(p,z)$, every nonzero child mask and both parity signs, require at least $H$ rows with $p$ of age one, the chosen parity and $z$ blocked. In the no-near-interference case the closed-neighborhood count is $m$. The rows just counted would pass the age-one test but must fail at the remote obstruction. Even if all higher ages cost $H$ extra passes, the final count is at most $m+H-H=m$. Thus no probabilistic extrapolation from these two templates is needed. The diagnostic `min_far` is the minimum of these counts. It includes the unlocked rows.

This branch limits free-injection retries and local resamplings. In auto mode two failed attempts cause a fresh full-window run, with both reasons reported. A failure is inconclusive about optimal verification. The finite-size far-pair list can be quadratic in the number of vertices and is bounded by $n\,b^{O(b)}$. Since this branch operates on a bounded range of $b$, $\log_2 b\le10$ there. It is not an asymptotic demonstration on arbitrarily large degrees.

## Universal branch

For $b\ge1024$ the [sufficient bounds](fast-proof.md) apply. The code defines a slightly smaller complete template family. All five distinct colors can be separated by at most four coordinates, which can be padded to exactly four. The four forced roles $w,a,x,y$ use fixed bits 1,0,1,0. The phases for $a,y$ are determined by their respective parents $w,x$. Thus it suffices to enumerate

$$
S=\binom{\ell}{4}(16\cdot15\cdot14\cdot13)(2C+7)^2 b^4 .
$$

This family satisfies the same polynomial upper bound. The code constructs $t,R,\lambda$ from this actual $S$ by integer arithmetic. It uses a margin of $m/32$ on both short tests, without enumerating any far pairs or capping repairs. Both this count and the finite branch give the stated expected $n\,2^{O(\Delta)}$ bound on the abstract random-access machine of the proof. This is an upper bound, not a speed comparison on a given tree.

**Resource limit.** At $\Delta=1025$ even a single array of $3\cdot 2^{1024}$ slots cannot be indexed by ordinary Python on current hardware. The CLI checks the array index limit, and actual memory limits occur much earlier. The universal algorithm is expressed in source but cannot be run end to end at that scale here. Tests exercise template selection, parameter guards, injections, residual matching, repair and direct checks on reduced inputs. Only the finite branch has been used to output full short-window protocols. In particular no speedup has been experimentally measured at $\Delta=1025$.
