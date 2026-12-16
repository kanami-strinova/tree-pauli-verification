"""Generate a gap-2/3 verification protocol for a tree of maximum degree <= 8.

Example (from the repository root):
    echo "0 1" | python tools/generate.py --check
    python tools/generate.py edges.txt --check > protocol.json

Each Pauli word uses vertex order 0,...,n-1 and has probability numerator /
denominator. Use the canonical test of all compatible stabilizers for each word.
The construction guarantees a bound on support, not minimum support per tree.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys


INPUTS = Path(__file__).resolve().parents[1] / "audit" / "inputs"
EXACT_LIMIT = 18


def read_edges(lines):
    """Read one whitespace-separated pair per line, ignoring # comments."""
    edges = []
    for line_no, line in enumerate(lines, 1):
        parts = line.lstrip("\ufeff").partition("#")[0].split()
        if parts:
            try:
                u, v = map(int, parts)
            except ValueError as exc:
                raise ValueError(f"line {line_no}: expected two integer endpoints") from exc
            edges.append((u, v))
    return edges


def adjacency(edges):
    """Validate the edge list and return sorted neighbor lists of a tree."""
    edges = list(edges)
    if not edges:
        raise ValueError("the tree must contain at least one edge")
    n = len(edges) + 1
    adj = [set() for _ in range(n)]
    for u, v in edges:
        if not all(type(i) is int and 0 <= i < n for i in (u, v)):
            raise ValueError(f"expected contiguous vertex labels 0 through {n-1}")
        if u == v or v in adj[u]:
            raise ValueError("self-loops and duplicate edges are not allowed")
        adj[u].add(v)
        adj[v].add(u)
    seen = {0}
    queue = [0]
    for v in queue:
        for u in adj[v]:
            if u not in seen:
                seen.add(u)
                queue.append(u)
    if len(seen) != n:  # Connectivity with n-1 distinct edges implies a tree.
        raise ValueError("edge list does not describe a connected tree")
    return [sorted(row) for row in adj]


def rooted(adj):
    """List (vertex, parent, port at parent, depth), starting at the first leaf."""
    root = next(i for i, row in enumerate(adj) if len(row) == 1)
    order = [(root, -1, -1, 0)]
    for v, parent, _, depth in order:
        for port, child in enumerate(u for u in adj[v] if u != parent):
            order.append((child, v, port, depth + 1))
    return order


def make_result(adj, certificate, weights):
    """Merge identical words. Accept a mapping or an iterable of (word, weight)."""
    totals = Counter()
    entries = weights.items() if hasattr(weights, "items") else weights
    for word, num in entries:
        if type(num) is not int or num < 1:
            raise ValueError("expected a positive integer weight")
        totals[word] += num
    if not totals:
        raise ValueError("empty protocol")
    return {
        "vertices": len(adj),
        "maximum_degree": max(map(len, adj)),
        "certificate": str(certificate),
        "denominator": sum(totals.values()),
        "settings": [{"pauli": w, "numerator": totals[w]} for w in sorted(totals)],
    }


def generate(edges):
    """Return JSON-ready settings in the original vertex order."""
    adj = adjacency(edges)
    degree = max(map(len, adj))
    if degree > 8:
        raise ValueError("fixed certificates cover maximum degree 1 through 8")
    if degree == 1:
        return make_result(adj, "single-edge", {"XZ": 1, "ZX": 1, "YY": 1})
    source = "rows16.json" if degree == 3 else f"degree{degree}.json"
    data = json.loads((INPUTS / source).read_text(encoding="utf-8"))
    weights, rules = data["weights"], data["rules"]
    # Invert each local permutation once. A child row is then a lookup
    # in the parent's port table at the current parent row.
    inverse = []
    for rule in rules:
        ports = []
        for permutation in rule["permutations"]:
            if sorted(permutation) != list(range(len(weights))):
                raise ValueError("invalid certificate permutation")
            mapping = [0] * len(weights)
            for i, j in enumerate(permutation):
                if weights[i] != weights[j]:
                    raise ValueError("permutation does not preserve weights")
                mapping[j] = i
            ports.append(mapping)
        inverse.append(ports)
    masks = [int(r["active"]) for r in rules]
    order = rooted(adj)
    local = [0] * len(adj)
    active = bytearray(len(adj))
    words = Counter()
    for row, weight in enumerate(weights):
        for v, parent, port, depth in order:
            t = depth % len(rules)
            local[v] = row if parent < 0 else inverse[t - 1][port][local[parent]]
            active[v] = (masks[t] >> local[v]) & 1
        word = "".join("XY"[sum(active[u] for u in adj[v]) % 2] if on else "Z"
                       for v, on in enumerate(active))
        words[word] += weight
    return make_result(adj, source, words)


def _syndrome_check(adj, rows, denominator):
    """Compute all acceptance probabilities from binary Pauli equations."""
    n = len(adj)
    neighbors = [sum(1 << u for u in row) for row in adj]
    counts = [0] * (1 << n)
    for word, num in rows:
        # Compatible stabilizers form the kernel of these constraints.
        # Accepted syndromes are precisely their row space.
        basis = {}
        for v, a in enumerate(word):
            x = {"Z": 1 << v, "X": neighbors[v], "Y": neighbors[v] ^ (1 << v)}[a]
            while x:
                pivot = x.bit_length()
                if pivot not in basis:
                    basis[pivot] = x
                    break
                x ^= basis[pivot]
        span = [0]
        for vector in basis.values():
            span += [s ^ vector for s in span]
        for syndrome in span:
            counts[syndrome] += num
    if counts[0] != denominator or 3 * max(counts[1:]) != denominator:
        raise ValueError("failed the exact gap-2/3 test")


def verify(adj, result):
    """Validate axes and probabilities. Enumerate all syndromes for small trees."""
    n = len(adj)
    total = result["denominator"]
    rows = [(s["pauli"], s["numerator"]) for s in result["settings"]]
    if result["vertices"] != n or result["maximum_degree"] != max(map(len, adj)):
        raise ValueError("tree metadata mismatch")
    if (not rows or type(total) is not int or len({w for w, _ in rows}) != len(rows)
            or any(type(v) is not int or v <= 0 for _, v in rows)
            or sum(v for _, v in rows) != total):
        raise ValueError("invalid weights or duplicate words")
    marginals = [[0, 0, 0] for _ in adj]
    for word, num in rows:
        if len(word) != n or set(word) - set("XYZ"):
            raise ValueError("invalid Pauli word")
        for v, a in enumerate(word):
            marginals[v]["XYZ".index(a)] += num
            if a == "Z":
                if any(word[u] == "Z" for u in adj[v]):
                    raise ValueError("adjacent Z measurements")
            elif (a == "Y") != bool(sum(word[u] != "Z" for u in adj[v]) % 2):
                raise ValueError("incorrect active-degree parity")
    if any(3 * x != total for v in marginals for x in v):
        raise ValueError("nonuniform Pauli marginals")
    if n > EXACT_LIMIT:
        return "Local checks passed. Global gap not recomputed (tree exceeds 18 vertices)."
    _syndrome_check(adj, rows, total)
    return f"Exact gap 2/3 confirmed over {(1 << n) - 1} nonzero syndromes."


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("edges", nargs="?", default="-",
                        help="edge list with labels 0..n-1, one pair per line (default stdin)")
    parser.add_argument("--check", action="store_true",
                        help="check local conditions, plus exact gap for at most 18 vertices")
    args = parser.parse_args()
    try:
        if args.edges == "-":
            edges = read_edges(sys.stdin)
        else:
            with open(args.edges, encoding="utf-8-sig") as file:
                edges = read_edges(file)
        result = generate(edges)
        if args.check:
            print(verify(adjacency(edges), result), file=sys.stderr)
        print(json.dumps(result, indent=2))
    except (OSError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
