"""Exact rational verification of the JMW-profile extension to unbalanced Tsallis stability.
Run python3 verify.py [bands.json] using standard Python 3.10+ with optimization disabled.
The only imported analytic bound is the JMW pair inequality (Lemma 4.15(S1)).
"""
from math import comb, isqrt
from functools import lru_cache
from itertools import product
from collections import Counter
from pathlib import Path
import sys,json
if not __debug__:
    raise RuntimeError('Run Python without -O.')
D=10**11                    # denominator of profile coefficients
H=10**6                     # denominator for c = S(p)-1
# (c limits, 1000 alpha, 1000 Lambda, 10^5 mu, allowed 4096d limits)
CELLS={2:(155000,200000,634,1248,20755,117,209),
       3:(200000,260000,609,1227,20877,208,391),
       4:(260000,305000,577,1226,20991,390,592),
       5:(305000,330000,559,1207,21050,591,759)}
counts=Counter()

def add(a,b):
    r=a.copy()
    for k,v in b.items():r[k]=r.get(k,0)+v
    return {k:v for k,v in r.items() if v}
def shift(a,s=1,i=0,j=0):
    return {(u+i,v+j):s*t for (u,v),t in a.items() if s*t}
def mul(a,b):
    r={}
    for (i,j),x in a.items():
        for (k,l),y in b.items():
            t=i+k,j+l
            r[t]=r.get(t,0)+x*y
    return {k:v for k,v in r.items() if v}
def K(v):return {(0,0):v}
def deriv(a):
    return {(i-1,j):v*i for (i,j),v in a.items() if i}
def polynomial(v):
    prev,cur=K(1),{(1,0):1}
    p=K(D)
    for c in v:
        p=add(p,shift({k:w for k,w in cur.items() if k!=(0,0)},c))
        prev,cur=cur,add(shift(cur,2,1),shift(prev,-1))
    return p,add(p,shift(p,-1,2))
def divided(B):
    A,C={},{}
    for (i,j),v in B.items():
        assert j==0
        for k in range(1,i+1):
            if k%2:C[i-k,k-1]=v*comb(i,k)
            else:A[i-k,k-2]=-v*comb(i,k)
    return A,C
def homogenized(M,L,R,U=0,V=0,q=1):
    """Return coefficients of [q(1+s)(1+t)]^N M(m,x) up to a positive factor,
    m=(L+R*s)/(q*(1+s)), x=(U+V*s)*t/(q*(1+s)*(1+t)).
    Use degree deg_x(M) instead of N in the t direction."""
    N=max(i+j for i,j in M)
    nx=max(j for i,j in M)
    rows=[[0]*(N+1) for _ in range(nx+1)]
    for j in range(nx+1):
        u=[M.get((N-j,j),0)]
        for a in range(1,N-j+1):
            h=M.get((N-j-a,j),0)*q**a
            u=[L*i+R*k+h*comb(a,r) for r,(i,k) in enumerate(zip(u+[0],[0]+u))]
        for k in range(j):
            u=[U*i+V*l for i,l in zip(u+[0],[0]+u)]
        for k in range(j,nx+1):
            d=comb(nx-j,k-j)
            rows[k]=[i+d*l for i,l in zip(rows[k],u)]
    return rows
def split(M):
    """De Casteljau midpoint subdivision with binomial factors included.
    For each row f(s), return (2+s)^N f(s/(2+s)) and f(1+2s)."""
    n=len(M[0])-1
    left=[];right=[]
    for v in M:
        a=v.copy()
        for j in range(1,n+1):
            for i in range(n-j,n):a[i]+=a[i+1]
        b=v.copy()
        for j in range(1,n+1):
            for i in range(j,0,-1):b[i]+=b[i-1]
        left.append([u<<(n-i) for i,u in enumerate(b)])
        right.append([u<<i for i,u in enumerate(a)])
    return left,right
def check(M,depth=0):
    if all(min(row)>0 for row in M):return 1
    assert depth<40 and min(M[0][0],M[0][-1],M[-1][0],M[-1][-1])>0,('bad sign',depth)
    if len(M)>1: # alternate axes
        A,B=split(M)
        return check([list(r) for r in zip(*A)],depth+1)+check([list(r) for r in zip(*B)],depth+1)
    A,B=split(M)
    return check(A,depth+1)+check(B,depth+1)
def check1(a,key,L=-1,R=1):
    counts[key]+=check(homogenized(a,L,R))
def compare(B,b,relative=None):
    # y=m^2; even part B(m)/D=1-y G(y)/D. Verify the square twice with upper sqrt(2).
    assert B[0,0]==D
    G={(i//2-1,0):-v for (i,j),v in B.items() if i>=2 and i%2==0}
    check1(G,'Ts',0,1)
    g=shift(G,b)
    den=D*H
    if relative:
        a,rates=relative
        # delta=sqrt(2)-1-c <= (414214-a)/H. Rates per thousand, y=m^2.
        assert all(i>=1 and w>=0 for i,w in rates.items())
        g=add(g,{(i-1,0):(414214-a)*w*(D//1000) for i,w in rates.items()})
    check1(add(K(den),shift(g,-1,1)),'Ts',0,1) # b*yG/D<1 where b here stands for b/H
    R=1414214
    assert R*R>2*H*H
    A=add(shift(g,2*R*den//H),shift(mul(g,g),-1,1))
    W=add(K(den**2),shift(A,-1,1))
    check1(W,'Ts',0,1)
    P=add(add(K(den**4),shift(A,-2*den**2)),shift(mul(A,A),1,1))
    check1(P,'Ts',0,1)
def closure(B,a,b,alpha,lam,mu,X=4):
    check1(add(K(654*H*D),shift(deriv(B),-1000*b)),'C')
    A,C=divided(B)
    Q=add(add(shift(B,1000),shift(C,2*alpha-1000,0,1)),shift(A,lam-1000,0,2))
    R=shift(mul(A,Q),-100*654**2*H**4)
    unit=2**X
    # Cumulative top layers for the average of X unbiased signs.
    nodes=[(unit,0)]
    for k in range((X+1)//2):
        L,U=nodes[-1]
        nodes.append((L-2*comb(X,k), U+2*(comb(X,k)-(2*comb(X-1,k-1) if k else 0))))
    if nodes[-1][0]>0:nodes.append((0,nodes[-1][1]))
    charts=[(-v,w) for v,w in nodes]+list(reversed(nodes[:-1]))
    for c in [a,b]:
        W=add(K(654*H*D),shift(C,-1000*c))
        P=add(shift(mul(W,W),mu*(2*H+c)**2),R)
        for (L,U),(R0,V) in zip(charts,charts[1:]):
            counts['S3']+=check(homogenized(P,L,R0,U,V,unit))

# All interval endpoints in this part have denominator F.
F=10**18
def ceildiv(a,b):
    assert b>0
    return -((-a)//b)
def d_interval(c):
    # s=c(2+c) and rho^2=1-s^2.
    s=c*(2*H+c)*(F//(H*H))
    r=isqrt(F*F-s*s)
    return (F-r-1)//2,ceildiv(F-r,2)
@lru_cache(None)
def masks(n):
    if n==0:return [0,1]
    M=masks(n-1)
    return [u|(v<<(1<<(n-1))) for u in M for v in M if (u&v)==u]
@lru_cache(None)
def baseclasses(n):
    N=1<<n
    skip={0,(1<<N)-1}|{sum(((j>>k)&1)<<j for j in range(N)) for k in range(n)}
    shells=[[sum(1<<j for j in range(N) if (j^x).bit_count()==k) for k in range(n+1)] for x in range(N)]
    seen=set()
    assert len(masks(n))=={3:20,4:168,5:7581}[n]
    for mask in masks(n):
        if mask in skip:continue
        hist=tuple(sorted(tuple((mask&shell).bit_count() for shell in row) for row in shells))
        seen.add((mask.bit_count()-N//2,hist))
    return sorted(seen)
def g_lower(l,h):
    # t in [l,h]/F
    assert 0<l<=h<F
    fl=isqrt(l*F)+isqrt((F-h)*F)-F
    fu=isqrt(h*F)+isqrt((F-l)*F)-F+2
    lo=2*isqrt(l*(F-h))
    hi=2*isqrt(h*(F-l))+2
    # h0=2sqrt(t(1-t)), lambda=0.654-0.240*h0+0.113*h0^2
    al=(654*F-240*hi+113*lo*lo//F)//1000
    au=ceildiv(654*F-240*lo+ceildiv(113*hi*hi,F),1000)
    if fl<=0 or al<=0:return 0
    il=F+lo*al//F
    iu=F+ceildiv(hi*au,F)
    r=F+(2*l-F)*F//(il if 2*l<F else iu)
    return fl*r//F
def base(B,a,b,n=3):
    L0=2**(n-1)
    N=max(i for i,j in B)
    rhs=[(sum(v*m**i*L0**(N-i) for (i,j),v in B.items()),hist) for m,hist in baseclasses(n)]
    def good(L,R):
        power=[(L**k*(F-R)**(n-k),R**k*(F-L)**(n-k)) for k in range(n+1)]
        s=2*(isqrt(R*(F-L))+1)
        c=isqrt((F+s)*F)+1-F
        table={}
        for val,hist in rhs:
            tot=0
            for v in hist:
                if v not in table:
                    lo=sum(n*p[0] for n,p in zip(v,power))//(F**(n-1))
                    hi=ceildiv(sum(n*p[1] for n,p in zip(v,power)),F**(n-1))
                    if not 0<lo<=hi<F:return False
                    table[v]=g_lower(lo,hi)
                tot+=table[v]
            if tot*D*L0**N<=2**n*c*val:return False
        return True
    def recurse(L,R,depth=0):
        if good(L,R):return 1
        assert depth<35
        M=(L+R)//2
        return recurse(L,M,depth+1)+recurse(M,R,depth+1)
    counts['S4']+=recurse(d_interval(a)[0],d_interval(b)[1])
def certify(row):
    i,a,b,v,*optional=row
    X=optional[0] if optional else 4
    assert X in (4,5) and 2<=i<=5
    assert all(type(t) is int for t in [i,a,b,X]+v)
    c0,c1,alpha,lam,mu,d0,d1=CELLS[i]
    assert c0<=a<b<=c1
    assert d_interval(a)[0]*4096>=d0*F and d_interval(b)[1]*4096<=d1*F
    # S5: 1 - alpha/lambda > s/L_G sqrt(mu/lambda)
    assert alpha>=500 and (lam-alpha)**2*654**2*H**4>10000*b**2*(2*H+b)**2*mu*lam
    p,B=polynomial(v)
    counts.clear()
    check1(p,'S2')
    compare(B,b,relative=(a,{1:1}))
    base(B,a,b,X-1)
    closure(B,a,b,alpha,lam,mu,X)
    print('OK',i,a,b,'degree',len(v)+2,dict(counts),flush=True)
    return counts.copy()
if __name__=='__main__':
    rows=json.loads(Path(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('bands.json')).read_text())
    b0=rows[0][1]
    assert b0==155000
    end=b0
    total=Counter()
    for row in rows:
        assert row[1]==end and row[2]>end
        total.update(certify(row))
        end=row[2]
    assert end==330000
    print('ALL PASS',b0,end,dict(total))
