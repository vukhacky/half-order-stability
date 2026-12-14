"""A symmetric cubic Hermite spline with dyadic data. The file proposes a
function. All required inequalities are checked here with rational arithmetic."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
from bisect import bisect_right
if not __debug__:raise RuntimeError('Enable assertions')

def evaluate(poly,t):
    b=0
    for a in reversed(poly):b=a+t*b
    return b

def bernstein(v):
    n=len(v)-1
    return [sum(v[j]*Q(comb(k,j),comb(n,j))for j in range(k+1)) for k in range(n+1)]

def profile():
    knots=[Q(8+i,8*2**j)for j in range(8,1,-1)for i in range(8)]+[Q(1,2)]
    rows=[tuple(Q(int(t),2**58)for t in raw.split())for raw in Path('models/spline.txt').read_text('ascii').splitlines()]
    assert len(rows)==len(knots)==57 and all(len(v)==2 for v in rows)
    slope=rows[0][1]
    assert rows[0][0]==slope/256 and 0<slope<8 and rows[-1]==(1,0)
    pieces=[]
    for i,(l,r) in enumerate(zip(knots,knots[1:])):
        a,u=rows[i];b,v=rows[i+1]
        h=r-l
        p=[a,h*u,3*(b-a)-h*(2*u+v),2*(a-b)+h*(u+v)]
        d=[p[1],2*p[2],3*p[3]]
        dd=[d[1],2*d[2]]
        assert evaluate(p,1)==b and evaluate(d,1)==h*v
        assert min(bernstein(d))>=0 and max(bernstein(dd))<0
        bound=Q(792304 if l<Q(1,4) else 786461,10**6)
        cost=[0]*5
        for j,z in enumerate(p):
            for k,w in enumerate(dd):cost[j+k]-=z*w/(8*h*h)
        assert max(bernstein(cost))<bound
        pieces.append((l,h,p,d))
    def pair(x):
        assert 0<=x<=Q(1,2)
        if x<=knots[0]:return slope*x,slope
        a,h,p,d=pieces[min(len(pieces)-1,bisect_right(knots,x)-1)]
        t=(x-a)/h
        assert 0<=t<=1
        return evaluate(p,t),evaluate(d,t)/h
    return pair

def make(path):
    pair=profile()
    scale=2**46
    with path.open('w') as f:
        for i in range(1025):
            c=Q(128+i%128,2**(16-i//128))
            s,t=pair(c)
            assert (c*scale).denominator==1
            print(int(c*scale),s*scale//1,-(-s*scale//1),t*scale//1,-(-t*scale//1),file=f)
    print('Profile: 56 cubic pieces and 1025 value/slope enclosures',flush=True)
