"""Exact minimum support on trees of diameter at most four, with arbitrary weights."""
if __package__:
    from .generate import make_result
else:
    from generate import make_result


def center(adj):
    """Return a radius-at-most-two center or None. Input is a validated tree."""
    def far(v):
        order = [v]
        parent = {v: None}
        for x in order:
            for y in adj[x]:
                if y != parent[x]:
                    order.append(y)
                    parent[y] = x
        return order[-1], parent
    tip, _ = far(0)
    x, prev = far(tip)
    path = []
    while x is not None:
        path.append(x)
        if len(path) > 5:
            return None
        x = prev[x]
    return path[len(path)//2]


def minimum(adj, c):
    """Exact number, computed without allocating a measurement table."""
    f = sorted((len(adj[v]) for v in adj[c]), reverse=True)
    d = len(f)
    return (1 << (f[0]-1)) + 1 + sum(1 << (max(d,t)-j) for j,t in enumerate(f,1))


def optimal(adj, c):
    """Pack dyadic row masses independently for the active neighbors of c."""
    n = len(adj)
    arms = sorted(adj[c], key=lambda u: (-len(adj[u]), u))
    leaves = [[x for x in adj[u] if x != c] for u in arms]
    if 1 + len(arms) + sum(map(len,leaves)) != n:
        raise ValueError("center does not have radius at most two")
    a = 1 << (len(arms)-1)
    B = [1 << len(row) for row in leaves]
    M = max(a, B[0])
    bins = [M//b for b in B]
    used = [0]*len(arms)

    def word(c_on, mask, patterns):
        active = bytearray(n)
        active[c] = c_on
        for i, v in enumerate(arms):
            active[v] = mask >> i & 1
            for j, x in enumerate(leaves[i]):
                active[x] = (patterns[i] >> j) & 1 if active[v] else 1
        return "".join("XY"[sum(active[y] for y in adj[v]) % 2] if on else "Z"
                       for v, on in enumerate(active))

    def entries():
        for row in range(B[0]):
            yield word(0, 2*a-1, [row % b for b in B]), M//B[0]
        # Decreasing mass. Since each mass divides all earlier masses and its
        # destination's bin capacity, no row crosses any relevant bin boundary.
        masks = []
        for mask in range(2*a):
            greatest = B[(mask & -mask).bit_length()-1] if mask else 1
            masks.append((M//max(a,greatest),mask))
        for mass, mask in sorted(masks,reverse=True):
            for _ in range((M//a)//mass):
                label = [0]*len(arms)
                for i, size in enumerate(bins):
                    if mask >> i & 1:
                        label[i] = used[i]//size
                        used[i] += mass
                        if used[i] > (label[i]+1)*size:
                            raise ArithmeticError("dyadic bin crossed")
                yield word(1,mask,label), mass

    result = make_result(adj, "exact-radius-two", entries())
    if (any(x != M for x in used) or result["denominator"] != 3*M or
            len(result["settings"]) != minimum(adj,c)):
        raise ArithmeticError("support or capacity mismatch")
    return result
