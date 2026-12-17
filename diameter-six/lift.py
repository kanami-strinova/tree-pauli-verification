"""Lift exact diameter-six certificates through repeated threshold constraints.

Only highest-demand children need to be retained when shortening an arm.
Input vertex order is preserved in the returned masks.
"""
if not __debug__:
    raise RuntimeError("Verification requires Python assertions. Do not use -O.")

from collections import Counter
from bisect import bisect_left
from subcubic import graph
from d6_local import formula
from center import construct as centered


def floor_level(T):
    return max(len(T)-1, max(min(len(a),max(a,default=0)) for a in T))


def levels(T):
    """Keep the first threshold in each nonautomatic capacity class."""
    m=floor_level(T)
    possible={m}
    for arm in T:
        possible.update([len(arm),*arm])
    previous=None
    keep=[]
    for e in sorted(z for z in possible if z>=m):
        p=sum(len(arm)>e for arm in T)
        h=[sum(c>e for c in arm) for arm in T]
        r=sum(bool(k) for k in h)
        if not r or (not p and r==1):
            break
        k=max(p+r-1,max(h))
        pair=(None if p else max(h),k)
        if pair!=previous:
            keep.append(e)
            previous=pair
    assert len(keep)<=2*m
    return m,tuple(keep)


def core(T,m,keep):
    def shrink(k):
        return k if k<=m else m+bisect_left(keep,k)
    return tuple(tuple(shrink(q) for q in arm[:shrink(len(arm))]) for arm in T)


def add_step(T,U,rows,unit):
    """Pass from old profile T to U by adding a star or leaf per selected vertex."""
    ch,nb=graph(T)
    new,_=graph(U)
    images=[0]*len(nb)
    stars=[]
    leaves=[]
    parents=0
    for i,(x,y) in enumerate(zip(ch[0],new[0])):
        images[x]=y
        for v,w in zip(ch[x],new[y]):
            images[v]=w
            for a,b in zip(ch[v],new[w]):
                images[a]=b
            if len(new[w])!=len(ch[v]):
                assert len(new[w])==len(ch[v])+1
                leaves.append((v,new[w][-1]))
                parents |= 1<<v
        if len(new[y])!=len(ch[x]):
            assert len(new[y])==len(ch[x])+1
            v=new[y][-1]
            stars.append((x,v,len(new[v])))
            parents |= 1<<x
    assert parents and len(set(images))==len(images)
    # Pre-assign the outer leaf labels on old rows, in the three mass-one groups.
    # For active x a label will only be used when the shared new bit is one.
    rows=sorted(rows,key=lambda z:-z[0])
    load=[[0]*3 for _ in stars]
    out=[]
    for weight,mask in rows:
        base=0
        old=mask
        while old:
            bit=old & -old
            base |= 1<<images[bit.bit_length()-1]
            old-=bit
        for v,f in leaves:
            if not (mask>>v)&1: base |= 1<<f
        extra0=extra1=0
        for v,f in leaves:
            if (mask>>v)&1: extra1 |= 1<<f
        for index,(x,v,q) in enumerate(stars):
            active=(mask>>x)&1
            group=1+(mask&1) if active else 0
            cap=unit>>q
            label,r=divmod(load[index][group],cap)
            assert label<1<<q and weight+r<=cap
            load[index][group]+=weight
            live=(1|(label<<1))<<v
            if active:
                extra0 |= ((1<<q)-1)<<(v+1)
                extra1 |= live
            else:
                base |= live
        if mask&parents:
            out.extend(((weight,base|extra0),(weight,base|extra1)))
        else:
            assert not extra0 and not extra1
            out.append((2*weight,base))
    assert all(vals==[unit]*3 for vals in load)
    assert len(out)==formula(U)==len(set(z for _,z in out))
    assert sum(w for w,z in out)==6*unit
    return out,2*unit


def restore_order(T,order,rows):
    old,_=graph(tuple(tuple(a[j] for j in inds) for a,inds in zip(T,order)))
    new,_=graph(T)
    f=list(range(len(new)))
    for x,y,inds in zip(old[0],new[0],order):
        f[x]=y
        for v,j in zip(old[x],inds):
            w=new[y][j]
            f[v]=w
            for a,b in zip(old[v],new[w]): f[a]=b
    assert sorted(f)==list(range(len(f)))
    if f==sorted(f): return rows
    return [(w,sum(((mask>>i)&1)<<v for i,v in enumerate(f))) for w,mask in rows]


def lift(T,project):
    order=[sorted(range(len(a)),key=lambda j:-a[j]) for a in T]
    goal=tuple(tuple(a[j] for j in indices) for a,indices in zip(T,order))
    m,keep=levels(goal)
    T0=core(goal,m,keep)
    level=m+len(keep)
    assert level==max(len(T0)-1,max(map(len,T0)),max(v for a in T0 for v in a))
    if level<=6:
        rows=project(T0,level+1)
    else:
        if keep: raise ValueError("No small certificate available for this core")
        padded=T0+((),)*(m+1-len(T0))
        rows=centered(padded)
        mask=(1<<len(graph(T0)[0]))-1
        rows=[(w,z&mask) for w,z in rows]
    unit=1<<level
    assert sum(w for w,z in rows)==3*unit and len(rows)==formula(T0)
    top=max(len(goal)-1,max(map(len,goal)),max(v for a in goal for v in a))
    for e in range(m,top):
        if e in keep: continue
        U=[]
        for arm,full in zip(T0,goal):
            a=tuple(v+int(full[j]>e) for j,v in enumerate(arm))
            if len(full)>e:
                assert len(arm)<len(full) and full[len(arm)]<=m
                a+=(full[len(arm)],)
            U.append(a)
        U=tuple(U)
        rows,unit=add_step(T0,U,rows,unit)
        T0=U
        # A retained constraint may have been crossed now: all earlier
        # prefixes stay aligned because old x and all retained y are unchanged.
    assert T0==goal and unit==1<<top
    return restore_order(T,order,rows)
