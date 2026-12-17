if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
"""Constrained two-arm base certificates. Uses masks for non-Z vertices."""
from pathlib import Path
import sys,random
from degree4 import check_dp,encode
from subcubic import test

def value(seed,forms):
    return sum(((seed&m).bit_count()%2)<<i for i,m in enumerate(forms))
def base(n):
    return [1<<i for i in range(n)]
def other(n):
    assert n>=3
    return [1|(1<<i) for i in range(1,n)]+[7]
def removebit(word,j):
    mask=(1<<j)-1
    return (word&mask)|((word>>(j+1))<<j)

def rows_lh(m):
    n=m-1
    records=[]
    for r in range(1<<m):
        records.append((0,3,1,[r,value(r,other(m))],r))
    for x in range(4):
        A=x&1
        B=x>>1
        for r in range(1<<n):
            records.append((1,x,1,[(r<<1)|B if A else (1<<m)-1, (value(r,other(n))<<1)|(1-A) if B else (1<<m)-1],r))
    rows=[]
    for c,x,w,y,r in records:
        z={}
        for i in range(2):
            if x>>i&1:
                for j in range(m):
                    if y[i]>>j&1: z[i,j]=(removebit(y[i],j)<<1)|c
            else:
                vals=value(r,[6,1]+base(n)[2:])
                for j in range(m):
                    z[i,j]=(vals&1)|(((x>>(1-i))&1)<<1)|((vals>>1)<<2)
        rows.append([c,x,w,y,z])
    return rows

def tree(m): return ((m,)*m,)*2

def check(m,rows):
    T=tree(m)
    masks=encode(T,rows)
    return check_dp(T,masks) and (m>=3 or test(T,masks))


def rows_hh(m):
    n=m-1
    records=[]
    for r in range(1<<m):
        records.append((0,3,1,[r,r],r))
    for x in range(4):
        A=x&1
        B=x>>1
        for r in range(1<<n):
            records.append((1,x,1,[(r<<1)|(1-B) if A else (1<<m)-1,(r<<1)|(1-A) if B else (1<<m)-1],r))
    rows=[]
    for c,x,w,y,r in records:
        z={}
        for i in range(2):
            if x>>i&1:
                for j in range(m):
                    if y[i]>>j&1: z[i,j]=(removebit(y[i],j)<<1)|c
            else:
                vals=value(r,[6,1]+base(n)[2:])
                for j in range(m):
                    z[i,j]=(vals&1)|(((x>>(1-i))&1)<<1)|((vals>>1)<<2)
        rows.append([c,x,w,y,z])
    return rows


SMALL={
(2,False):[28122,24014,27578,5110,6693,12909,24283,30267,16309,28157,26567,32127],
(2,True):[28122,25542,23866,30638,22053,6773,32471,13055,28653,15293,28123,7547],
(3,False):[123337658,125270950,28179194,16219102,116916154,44005254,124963962,122645846,99270221,10204229,111974373,62893437,42580923,33405819,81303483,130983419,121595741,67061205,133487853,76271349,125270927,124844671,100091831,124706031],
(3,True):[125270970,124910478,125794426,118487414,32982970,66508718,48195578,79490534,44931013,67024509,77301237,15507293,29932439,114997831,129998783,92911327,124976365,119262549,99675237,13493965,125270971,124745979,116871099,128941947]}
M1={
((2,),(2,)): [(2,442),(2,443)]+[(1,r) for r in [110,502,455,229,351,221,77,373]],
((2,),(1,1)): [(2,987)]+[(1,r) for r in [378,954,694,750,333,501,325,615,959,701]],
((1,),(1,)): [(1,r) for r in [94,122,61,103,37,91]]}

def decode(T, raw):
    rows=[]
    for w,r in raw:
        c=r&1
        x=0; y=[0,0]; z={}; h=1
        for i,arm in enumerate(T):
            x|=((r>>h)&1)<<i
            h+=1
            for j,k in enumerate(arm):
                y[i]|=((r>>h)&1)<<j
                h+=1
                z[i,j]=(r>>h)&((1<<k)-1)
                h+=k
        rows.append([c,x,w,y,z])
    return rows

def aligned(T,rows,hh):
    # For the retained high children, the prefixes are nested in D and J.
    for c,x,w,y,z in rows:
        if hh:
            if not c: assert y[0]==y[1]
            elif x==3: assert y[0]==y[1] and not y[0]&1
        elif c and x==1: assert not y[0]&1
        if c and x==3 and not hh: assert y[0]&1

def initial(m,hh):
    T=tree(m)
    if m<=3: rows=decode(T,[(1,r) for r in SMALL[m,hh]])
    else: rows=rows_hh(m) if hh else rows_lh(m)
    aligned(T,rows,hh)
    return rows

def grow(T,k,rows):
    nxt=[]
    rows.sort(key=lambda row:-row[2])
    for i,arm in enumerate(T):
        if len(arm)<=k:continue
        allot=1<<(k-arm[k])
        used=0
        for c,x,w,y,z in rows:
            if not x>>i&1:
                assert used%allot+w<=allot
                z[i,k]=used//allot
                used+=w
        assert used==1<<k
    for c,x,w,y,z in rows:
        old=[[j for j,q in enumerate(arm[:k]) if q>k] for arm in T]
        more=[len(arm)>k for arm in T]
        split=any(more[i] and x>>i&1 or any(y[i]>>j&1 for j in old[i]) for i in range(2))
        if split: assert w==1
        for b in range(2 if split else 1):
            Y=y[:]; Z=z.copy()
            for i in range(2):
                if more[i]:
                    assert y[i]<1<<k
                    Y[i]|=(b if x>>i&1 else 1)<<k
                for j in old[i]:
                    Z[i,j]=(Z.get((i,j),-1)&((1<<k)-1))|((b if y[i]>>j&1 else 1)<<k)
            nxt.append([c,x,w if split else 2*w,Y,Z])
    nxt.sort(key=lambda row:-row[2])
    for i,arm in enumerate(T):
        if len(arm)<=k: continue
        cap=1<<(k-arm[k])
        loads=[0,0,0]
        for c,x,w,y,z in nxt:
            if not y[i]>>k&1 or not x>>i&1:continue
            t=c if x>>i&1 else 2
            a,b=divmod(loads[t],cap)
            assert b+w<=cap
            z[i,k]=a
            loads[t]+=w
        assert loads==[1<<k,1<<k,0]
    return nxt

def solve(T):
    T=tuple(map(tuple,T))
    assert len(T)==2 and all(a and a[0]>0 and tuple(sorted(a,reverse=True))==a for a in T)
    m=max(min(len(a),a[0]) for a in T)
    swap=T[1][0]>m and T[0][0]<=m
    if swap:T=T[::-1]
    hh=T[0][0]>m and T[1][0]>m
    maxk=max(max(len(a),a[0]) for a in T)
    if m==1:
        U=((2,),(2,)) if hh else ((2,),(1,1)) if T[0][0]>1 and len(T[1])>1 else ((1,),(1,))
        start=2 if U!=((1,),(1,)) else 1
        rows=decode(U,M1[U])
        if start==2:aligned(U,rows,hh)
    else:
        start=m
        rows=initial(m,hh)
    for k in range(start,maxk):rows=grow(T,k,rows)
    if swap:
        T=T[::-1]
        rows=[[c,(x>>1)|((x&1)<<1),w,y[::-1],{(1-i,j):b for (i,j),b in z.items()}] for c,x,w,y,z in rows]
    for c,x,w,y,z in rows:
        for i,arm in enumerate(T):
            for j,q in enumerate(arm):
                if (i,j) in z:z[i,j]&=(1<<q)-1
    return encode(T,rows)

if __name__=='__main__':
    for U,rr in M1.items():assert check_dp(U,rr)
    for m in range(2,8):
        for hh in (False,True):
            rows=initial(m,hh)
            assert check(m,rows)
            print(m,'HH' if hh else 'LH','passed',len(rows),flush=True)
    import itertools
    arms=[a[::-1] for k in range(1,4) for a in itertools.combinations_with_replacement(range(4),k) if a[-1]]
    for T in itertools.product(arms,repeat=2):
        r=solve(T)
        assert check_dp(T,r)
    print('all D<=4 pairs',len(arms)**2)
    for T in [((8,8,6,4),(7,6,6,4)),((7,5,4,4),(4,4,3,2,1,1)),((4,3,2,2,1,1,1),(7,6,3,1)),((7,),(1,)*6),((6,),(6,)),((1,)*6,(1,)*7)]:
        r=solve(T)
        assert check_dp(T,r)
        print(T,len(r),'passed',flush=True)
