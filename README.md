# Optimal Pauli verification on trees

[Short-window code and limits](short.md) · [Diameter ≤ 4](radius-two.md) · [Diameter 5](diameter-five.md) · [Diameter 6](diameter-six/README.md) · [中文概要](README.zh.md) · [Proof in Chinese](audit/reviewed_theorem.md) · [Algorithm](algorithm.md) · [Reusable tables](universal.md) · [Audit](audit/README.md)

**Research preview. Not peer reviewed.** This repository contains a proposed extremal theorem, finite certificates, verification logs and a protocol generator. The derivations and computations have been internally checked. External peer review and literature priority remain open.

## Critical gap on random regular bipartite graphs

[Lean proof and reproduction](critical-gap/README.md) · [Direct statement](critical-gap/Direct.lean) · [Kernel replay](critical-gap/verification.txt) · [Related work](critical-gap/Related.md)

Fix $d$ and draw a uniform labelled simple $d$-regular bipartite graph with $N$ vertices per side. Let $\gamma_d$ be the supremum of gaps achievable with probability tending to one as $N$ grows, with a fixed budget of distinct nonadaptive local Pauli settings and perfect completeness. The budget may depend on the degree and gap. Each graph may use a different protocol. The Lean proof gives

$$
\lim_{d\to\infty}\frac{d^2}{\ln d}\left(\gamma_d-\frac12\right)=2.
$$

The proof also establishes the probability limits on both sides of the leading coefficient. AI contributed extensively to the mathematics, code and checks. This result does not give an exact value for each fixed degree.

## Same degree sequence, unbounded separation

[Regular graphs and subdivisions](regular-graphs/README.md) · [Proof in Chinese](regular-graphs/regularnotes.pdf)

At gap $2/3$, the new proof proposes an unbounded setting count for typical 4-regular bipartite graphs. Start from the same such graph and insert 96 vertices on each edge, or put all those vertices on a single edge. Both graphs are bipartite with the same degree sequence and cycle rank. The first admits 72 equally weighted rows. The second retains the asymptotic lower bound. The proof uses an entropy argument for the lower bound and finite rank certificates for the construction. The accompanying programs check finite steps. AI contributed substantially to the research and writing.

## Verification beyond trees and at smaller gaps

[Proofs and reproduction guide](extensions/README.md) · [Cactus graphs and cycle rank (PDF)](extensions/cactusnotes.pdf) · [Tree tradeoffs and double stars (PDF)](extensions/gapnotes.pdf)

The new notes propose a uniform finite setting bound at gap $2/3$ for cactus graphs of bounded maximum degree, with no bound on cycle count or length. The argument does not provide a practical value of the bound. At every fixed gap strictly between $1/2$ and $2/3$, the proposed cost on cactus graphs is linear in maximum degree. For arbitrary connected graphs, the upper bound also depends on the cycle rank $k=|E|-|V|+1$.

AI contributed substantially to the derivations, code and exposition. The finite checks cover local certificates and examples. The uniform bounds rely on mathematical arguments that need independent review. To rerun the new checks with Python 3.11 or later and NumPy, run `python -B extensions/verify.py`. The original tree solver is unchanged.

## What is being counted?

Consider finite trees with at least one edge. A setting specifies an $X$, $Y$ or $Z$ measurement at every vertex. We count distinct positive-probability settings in a nonadaptive protocol with perfect completeness and spectral gap exactly $2/3$. Unequal probabilities are allowed. This count does not determine how many experimental repetitions are needed.

Let $s(T)$ be the minimum support of such a protocol and let $S(d)$ be the worst value of $s(T)$ over trees of maximum degree at most $d$.

$$
S(d)=3\cdot 2^{d-1}\quad(d=1,2\ \text{or}\ d\ge4),
\qquad S(3)\in\{12,14,15,16\}.
$$

For example, every tree of maximum degree at most four admits at most 24 settings. Two adjacent centers with three leaves each already require all 24. Extending one leaf by an arbitrarily long path preserves that exact answer. The theorem gives a worst-case value. Different trees with the same maximum degree can require different numbers of settings.

The lower bound uses uniformity of all neighbor patterns whenever the center is active. Adjacent degree-$d$ vertices force $2^d+2^{d-1}$ disjoint positive-weight groups. The main upper-bound issue is to control errors that span several branches at arbitrary heights. The [proof](audit/reviewed_theorem.md) uses finite recursive certificates at degrees up to eight and local random matchings above that. The [algorithm](algorithm.md) makes the higher-degree construction effective on an input tree. A [separate argument](universal.md) shows that a finite reusable transition table suffices for each higher degree. Its preprocessing cost is very large. The generator avoids building this full table.

## Exact counts for individual trees

[Diameter at most four](radius-two.md) admits a closed formula. The local tests alone cease to guarantee the optimal gap at diameter five. We give a [separate exact construction for diameter five](diameter-five.md) using the central edge and an explicit check of crossing parities. The automatic solver returns a minimum-support protocol in both ranges. For larger diameters it provides an upper bound. See [prior results and overlaps](prior-results.md) before attributing novelty to any special case.

### Diameter six

The separate [diameter-six solver](diameter-six/solve6.py) accepts a list of arms. Each number in an arm counts the leaves of one second-level vertex. An empty arm is a leaf adjacent to the center. The [local formula](diameter-six/local.md) bounds the number of settings even with arbitrary positive weights. We prove equality for all trees of diameter six with maximum degree at most seven, for every two-arm center and for several unbounded-degree families. The [finite proof](diameter-six/finite.md) uses 1,221 representative trees. The [lifting argument](diameter-six/lift.md) preserves the gap while growing branches. The [large-parameter proof](diameter-six/large-core.md) gives a finite bound on the size of a possible counterexample. The general equality is still open. If it fails, [a counterexample exists](diameter-six/large-core.md) with center degree 3 to 8, maximum degree 8 to 21 and at most 1,289 vertices.

The solver reports `minimum: null` outside the proved cases. For a probabilistic existence proof, use `--summary` to obtain the minimum and the forced [probability distribution](diameter-six/probabilities.md). The solver does not generate a table in that branch. The new proofs are in Chinese and the Python code uses English. See the [verification instructions](diameter-six/README.md).

## Try it

Use Python 3.10 or later with the standard library. Run from this directory.

```sh
python -B tools/solve.py examples/diameter5.txt --check > five.json
python -B tools/check_five.py
python -B diameter-six/solve6.py "[[7],[3],[]]" --check > d6.json
python -B diameter-six/solve6.py "[[7],[7],[5,5,5,5,5],[6],[],[]]" --summary
python -B tools/solve.py examples/double_star4.txt --check > protocol.json
python -B tools/solve.py examples/double_star9.txt --seed 37 --check > protocol9.json
python -B tools/solve.py examples/fork9.txt --check > fork.json
python -B -m unittest discover -s tools -v
python -B audit/audit.py
```

For `tools/solve.py`, an edge list has one pair of whitespace-separated integers per line, labels $0$ through $n-1$, and optional `#` comments. Omit the filename to read standard input. JSON goes to standard output. Diagnostics go to standard error. Positions in each `pauli` string follow vertex order. Each probability equals its integer `numerator` divided by the common `denominator`. Identical words are merged.

* Auto mode first solves diameter at most five exactly, including the minimum number of settings. Otherwise at degrees 1–8 it uses fixed certificates. At degree 3 it uses a 16-slot unequal-weight construction. The 12-setting question for all subcubic trees is open.
* For the remaining trees at degrees 9 and above, the generator checks the local conditions of the proof on the actual tree and repairs violations by resampling. The optional seed is for reproducible pseudorandom examples. Resource demands increase rapidly with degree and with the number of nearby branches.
* With `--check` the output is additionally checked using the binary Pauli equations on **all** nonzero graph-basis errors for $n\le18$. Larger trees get additional local checks only. The 18-vertex double star gives 768 words and 262,143 nonzero errors. The eight-vertex example gives 24 words and 255 errors.
* `audit/audit.py` checks archived results and the input manifest. To rebuild the computational audit, see the [instructions](audit/README.md) for `--rerun` and the C++ toolchain. This can be much more expensive. Keep the file bytes in `audit/` intact for digest checks.

## Acceptance rule

For each measured word take the forest induced by vertices measured in $X$ or $Y$. For every component $A$ test the product of its graph-state stabilizer generators $K_v=X_v\prod_{u\sim v}Z_u$. The protocol accepts if all these products have eigenvalue $+1$.

In terms of measured outcomes in $\{-1,+1\}$, multiply the outcomes in $A$ and those at outside vertices with an odd number of neighbors in $A$. Require the product to equal $(-1)^{|E(A)|+t/2}$, where $t$ counts the odd-degree vertices in $A$. The sign follows by moving all $X$ factors to the left, then using $XZ=-iY$ at those $t$ vertices. See the [component lemma](audit/inputs/prior_tree_lemmas.md).

## Relation to previous work

[Li, Wu, Li and Zhu, Supplement S3.1](https://arxiv.org/pdf/2612.17315#page=13) already give a joining rule yielding the double-star upper bound. The question here is whether the same budget works for **all** trees with bounded maximum degree, irrespective of size. See the [literature comparison and its limitations](audit/related_work_delta.md). The resampling argument uses [Moser and Tardos, Theorem 1.2](https://arxiv.org/pdf/0903.0544#page=3).

See the [short-window option](short.md) for the execution report and resource limits. The archived audit predates the algorithmic extensions. Its statement that the high-degree argument is existential describes that earlier version. The [short-window implementation](short.md) includes a finite-size check. The formal universal branch exceeds physical memory and Python indexing limits at its stated threshold.
