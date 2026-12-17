"""Exact diameter-six generator in the certified families.

python -B solve6.py "[[6],[6],[],[],[],[],[]]" --check
python -B solve6.py "[[2,1],[2,0],[3]]" --summary
python -B solve6.py "[[3,2,2],[4,3,0],[2,1],[3,1,0]]" --check
"""
if not __debug__:
    raise RuntimeError("Verification requires Python assertions. Do not use -O.")

import argparse,json,sys
from functools import lru_cache
from collections import Counter
from subcubic import here, graph, size, pauli, test
from degree4 import encode,check_dp
from d6_local import formula,constants,good
from center import construct as centered
from lift import levels, lift, restore_order
from two_base import solve as two_arms

def degree(T):
    return max(len(T),max(1+len(a) for a in T),max((1+k for a in T for k in a),default=1))

def validate(data):
    if not isinstance(data,(tuple,list)) or not all(isinstance(a,(tuple,list)) for a in data):
        raise ValueError("expected a list of lists")
    if any(type(k)!=int or k<0 for a in data for k in a) or sum(map(any,data))<2:
        raise ValueError("need nonnegative integer counts and at least two arms with external leaves")
    return tuple(map(tuple,data))

def distribution(T):
    a,b,c,B,M=constants(T)
    # Count rows of mass 1/t in both sectors by differencing cumulative bounds.
    out=Counter()
    for lo,root in ((a,1),(B,0)):
        previous=0
        t=lo
        while t<=M:
            slots=good(t,b,c) if root else (t>>max(sum(z>t for z in row) for row in c))
            assert slots>=2*previous
            if slots>2*previous: out[M//t]+=slots-2*previous
            previous=slots
            t*=2
    assert sum(out.values())==formula(T) and sum(k*v for k,v in out.items())==3*M
    return 3*M,out

def broom(T):
    # Double broom with both terminal leaf counts positive, at least one >1.
    M=1<<max(a[0] for a in T)
    assert M>=4
    rows=[[0,3,M//2,[0,0],{}],[1,3,M//2,[0,0],{}]]
    for a,x in ((0,3),(1,0),(1,1),(1,2)):
        for r in range(M//2):
            z={}
            for i,(h,) in enumerate(T):
                if x>>i&1: v=(r<<1)|a
                elif h>=2: v=((r>>1)<<2)|(((x>>(1-i))&1)<<1)|(r&1)
                else: v=r&1
                z[i,0]=v% (1<<h)
            rows.append([a,x,1,[1,1],z])
    return encode(T,rows)

def mapping(T,U):
    # Root fixed. Match arms injectively, and each arm's children in descending size.
    a,_=graph(T)
    b,_=graph(U)
    opts=[]
    for i,x in enumerate(T):
        order=sorted(range(len(x)),key=lambda j:-x[j])
        opts.append([(h,order,inds) for h,y in enumerate(U) if len(y)>=len(x)
            for inds in [sorted(range(len(y)),key=lambda j:-y[j])]
            if all(x[j]<=y[k] for j,k in zip(order,inds))])
    queue=sorted(range(len(T)),key=lambda i:len(opts[i]))
    result=[0]*len(a)
    def assign(k,used):
        if k==len(T): return True
        i=queue[k]
        for h,order,inds in opts[i]:
            if used>>h&1: continue
            u,v=a[0][i],b[0][h]
            result[u]=v
            for j,l in zip(order,inds):
                m,n=a[u][j],b[v][l]
                result[m]=n
                for w,z in zip(a[m],b[n]): result[w]=z
            if assign(k+1,used|(1<<h)): return True
        return False
    if assign(0,0):
        assert len(set(result))==len(result)
        return result
    return None

@lru_cache(None)
def database(D):
    raw=json.loads((here/f'degree{max(4,D)}.json').read_text())
    out={}
    for U,rows in raw:
        out.setdefault(len(rows),[]).append((U,rows))
    return out

def project(T,D):
    for U,cert in database(D)[formula(T)]:
        if len(T)>len(U): continue
        f=mapping(T,U)
        if f is None: continue
        out=Counter()
        for w,m in cert:
            out[sum(((m>>u)&1)<<v for v,u in enumerate(f))]+=w
        return [(w,m) for m,w in out.items()]
    raise ArithmeticError("missing certificate")

def mode(T):
    D=degree(T)
    if D<=7: return "finite"
    if len(T)==D: return "maximum-degree-center"
    if len(T)==2 and all(len(a)==1 for a in T): return "double-broom"
    if len(T)==2: return "two-arms"
    m,keep=levels(T)
    if not keep or m+len(keep)<=6: return "threshold-lift"
    if m>=8: return "existence-only"
    return None

def construct(T,check=False):
    T=validate(T)
    branch=mode(T)
    if branch=="finite": rows=project(T,degree(T))
    elif branch=="maximum-degree-center": rows=centered(T)
    elif branch=="double-broom": rows=broom(T)
    elif branch=="two-arms":
        order=[sorted(range(len(a)),key=lambda j:-a[j]) for a in T]
        sorted_shape=tuple(tuple(a[j] for j in inds) for a,inds in zip(T,order))
        rows=restore_order(T,order,two_arms(sorted_shape))
    elif branch=="threshold-lift": rows=lift(T,project)
    elif branch=="existence-only": raise ValueError("probabilistic proof only, use --summary")
    else: raise ValueError("only a local lower bound is certified in this family, use --summary")
    den,hist=distribution(T)
    assert Counter(w for w,m in rows)==hist
    if check:
        assert check_dp(T,rows)
        if size(T)<=18: assert test(T,rows)
    return rows,den

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("shape",help="JSON array, one array of leaf counts per arm")
    choices=p.add_mutually_exclusive_group()
    choices.add_argument("--check",action="store_true",help="exact DP plus direct spectrum if <=18 vertices")
    choices.add_argument("--summary",action="store_true",help="count only, without constructing the rows")
    a=p.parse_args()
    try:
        T=validate(json.loads(a.shape))
    except ValueError as exc:
        p.error(str(exc))
    branch=mode(T)
    den,hist=distribution(T)
    out=dict(vertices=size(T),center_degree=len(T),maximum_degree=degree(T),method=branch,
             local_bound=formula(T),minimum=formula(T) if branch else None)
    if branch:
        out.update(denominator=den,counts_by_numerator=dict(hist))
    m,keep=levels(T)
    out.update(core_exponent=m,retained_threshold_exponents=keep)
    if not a.summary:
        if branch=="existence-only": p.error("probabilistic proof only, use --summary")
        if not branch: p.error("only a local lower bound is certified here, use --summary")
        rows,den=construct(T,a.check)
        ch,nb=graph(T)
        out.update(edges=[[u,v] for u,L in enumerate(ch) for v in L],
                   settings=[dict(numerator=w,pauli=pauli(nb,m)) for w,m in rows])
    print(json.dumps(out,indent=2))
if __name__=='__main__': main()
