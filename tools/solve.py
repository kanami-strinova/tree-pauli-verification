"""Generate a tree-state verification protocol, or inspect the proposed parameters."""
import argparse
import json
from pathlib import Path
import random
import sys
if __package__:
    from . import diameter_five
    from .generate import adjacency, generate, read_edges, verify
    from .large import Construction
    from .radius_two import center, minimum, optimal
    from .short import Short
    from .probes import Plan, Retry
else:
    import diameter_five
    from generate import adjacency, generate, read_edges, verify
    from large import Construction
    from radius_two import center, minimum, optimal
    from short import Short
    from probes import Plan, Retry


def describe(degree):
    if degree < 1:
        raise ValueError("minimum degree bound is 1")
    if degree < 9:
        return {"maximum_degree": degree, "mode": "fixed",
                "rows": 16 if degree == 3 else 3 << (degree-1)}
    b = degree-1
    p = Plan.build(b)
    certified = p.universal()
    radius = p.radius if certified else min(b, max(6, (b-1).bit_length()+2))
    info = dict(maximum_degree=degree, b=b, rows=3 << b, full_radius=b+2,
                short_radius=radius, template_count=p.seeds, template_radius=p.radius,
                universal_guards=certified, mode="templates" if certified else "direct distances",
                tail_rows=(1 << b) >> (radius-1), plan_only=True)
    if certified:
        info.update(rows_per_template=p.t, locked_rows=p.t*p.seeds)
    return info


def construct(edges, method="auto", seed=None):
    """Return (protocol, explicit execution record). No silent fallback."""
    if method not in ("auto", "short", "classic"):
        raise ValueError("unknown construction method")
    edges = list(edges)
    adj = adjacency(edges)
    degree = max(map(len, adj))
    if method == "auto":
        c = center(adj)
        if c is not None:
            return optimal(adj,c), {"mode":"exact-radius-two", "center":c, "minimum":minimum(adj,c)}
        edge = diameter_five.middle_edge(adj)
        if edge is not None:
            result = diameter_five.optimal(adj, edge)
            return result, {"mode": "exact-diameter-five", "edge": edge,
                            "minimum": diameter_five.minimum(adj,edge)}
    if degree < 9:
        if method == "short":
            raise ValueError("short windows need maximum degree >= 9")
        return generate(edges), {"mode": "fixed"}
    if (3 << (degree-1)) > sys.maxsize:
        raise OverflowError("a single row table exceeds this Python build's indexing limit. "
                            "Use --plan DEGREE to inspect parameters without allocation")
    source = None if seed is None else random.Random(seed)
    failed = []
    if method != "classic":
        for _ in range(2 if method == "auto" else 1):
            solver = Short(adj, source)
            try:
                result = solver.solve()
            except Retry as exc:
                if solver.universal:
                    raise RuntimeError("universal construction requested fallback") from exc
                failed.append(str(exc))
                if method == "short":
                    raise ValueError(f"short certificate failed: {exc}") from exc
                continue
            return result, dict(mode=result["certificate"], rejected=failed, **solver.report())
    solver = Construction(adj, source)
    result = solver.solve()
    return result, dict(mode="classic", rejected=failed, groups=len(solver.groups),
                        resamplings=solver.resamplings)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("edges", nargs="?", default="-", help="edge-list file or - for stdin")
    parser.add_argument("--seed", type=int, help="pseudorandom demonstration seed for degree >= 9")
    parser.add_argument("--check", action="store_true",
                        help="extra local checks and a full gap check for n <= 18")
    parser.add_argument("--method", choices=["auto", "short", "classic"], default="auto",
                        help="auto uses exact diameter-at-most-five solutions where possible, short never falls back")
    parser.add_argument("--plan", type=int, metavar="DEGREE",
                        help="print parameters only, without allocating tables or reading edges")
    args = parser.parse_args()
    try:
        if args.plan is not None:
            print(json.dumps(describe(args.plan), indent=2))
            return
        if args.edges == "-":
            edges = read_edges(sys.stdin)
        else:
            with Path(args.edges).open(encoding="utf-8-sig") as file:
                edges = read_edges(file)
        result, report = construct(edges, args.method, args.seed)
        print(json.dumps(report), file=sys.stderr)
        if args.check:
            print(verify(adjacency(edges), result), file=sys.stderr)
        print(json.dumps(result, indent=2))
    except (ValueError, OSError, OverflowError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
