"""Five-sign product estimate. Polarize the noise polynomial on each interval."""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, isqrt
if not __debug__:raise RuntimeError("Enable assertions")

R=1<<110
words=range(32)

def tables():
    above=[sum(1<<y for y in words if (x|y)==y) for x in words]
    def extend(first,A):
        yield A
        for j in range(first,32):
            if not (A>>j)&1:
                yield from extend(j+1,A|above[j])
    all5=list(extend(0,0))
    assert len(all5)==len(set(all5))==7581
    def shifted(A):
        return all((A>>(x-(1<<j)))&1 for x in words if (A>>x)&1
                   for j in range(4) if (x>>j)&3==2)
    return [A for A in all5 if shifted(A)]

def beta(u,d):
    assert 0<=u<=d and d>0
    a=isqrt(u*R*R//d)
    b=isqrt((d-u)*R*R//d)
    return max(0,2*(a+b-R)),2*(a+b+2-R)

def reflected(u,d):
    # Lower numerators at scale R for G(u/d) and G(1-u/d).
    a,b=beta(u,d)
    lo=a*(672*R*R-174*b*R+197*a*a)
    hi=b*(672*R*R-174*a*R+197*b*b)
    D=1000*R**3
    assert 0<=lo<=hi
    return tuple(a*(2*x*D+lo*d)//((D+hi)*d) for x in (u,d-u))

@lru_cache(maxsize=16384)
def basis(l,r,d):
    ans=[]
    for j in range(6):
        pol=[1]
        for p in [l]*(5-j)+[r]*j:
            pol=[v*(d-p)+u*p for v,u in zip(pol+[0],[0]+pol)]
        assert sum(pol)==d**5
        ans.append([v*(10//comb(5,k)) for k,v in enumerate(pol)])
    return ans

@lru_cache(maxsize=16384)
def bounds(l,r,d,h):
    vals=[sum(a*b for a,b in zip(row,h,strict=True)) for row in basis(l,r,d)]
    den=10*d**5
    return tuple(map(min,zip(reflected(min(vals),den),reflected(max(vals),den))))

def run(profile):
    cases=tables()
    exact={0,(1<<32)-1,sum(1<<x for x in words if x&1)}
    assert len(cases)==119 and exact<=set(cases)
    nodes=leaves=depth=0
    def visit(l,r,d,n):
        nonlocal nodes,leaves,depth
        assert n<=30 and 0<l<r and 2*r<d
        nodes+=1
        depth=max(n,depth)
        Y,Z=map(sum,zip(*(bounds(l,r,d,h) for h in shells)))
        if Y*Z>(32*beta(r,d)[1]*s)**2:
            leaves+=1
            return
        visit(2*l,l+r,2*d,n+1)
        visit(l+r,2*r,2*d,n+1)
    for A in cases:
        if A in exact:continue
        m=A.bit_count()
        s=profile(Q(min(m,32-m),32))[0]
        assert 0<s<=1
        shells=[]
        for x in words:
            h=[0]*6
            for y in words:
                if (A>>y)&1:h[(x^y).bit_count()]+=1
            shells.append(tuple(h))
        visit(1,25,500,0)
    assert leaves>=116 and nodes==2*leaves-116
    print("Product Boolean n=5 tables 119 strict 116 nodes",nodes,"leaves",leaves,"depth",depth,flush=True)
