"""Exact tests of the polynomial hypotheses for the near-identity region."""
from fractions import Fraction as Rat
from functools import lru_cache
from math import comb, lcm
from pathlib import Path

if not __debug__:
    raise RuntimeError("assertions must be enabled")

class P(dict):
    """Sparse rational power polynomial in up to three variables."""
    def __init__(self, val):
        if not isinstance(val, dict):
            val = {(0,0,0):val}
        super().__init__((e,c) for e,c in val.items() if c)
    def __add__(self, b):
        t = self.copy()
        for e,c in P(b).items():
            t[e] = t.get(e,0)+c
        return P(t)
    __radd__ = __add__
    def __mul__(self,b):
        t = {}
        if not isinstance(b,dict):
            return P({e:c*b for e,c in self.items()})
        for (i,j,k),c in self.items():
            for (l,m,n),d in b.items():
                e = i+l,j+m,k+n
                t[e] = t.get(e,0)+c*d
        return P(t)
    __rmul__ = __mul__
    def __neg__(self):
        return self*(-1)
    def __sub__(self,b):
        return self+(-b)
    def __rsub__(self,b):
        return -self+b
    def __pow__(self,k):
        assert isinstance(k,int) and k>=0
        if not k:
            return P(1)
        if k%2:
            return self*(self**(k-1))
        t = self**(k//2)
        return t*t
    def factor_out(self, var, n):
        q = {}
        for e,c in self.items():
            t=list(e)
            t[var]-=n
            assert t[var]>=0
            q[tuple(t)]=c
        return P(q)
    def univariate(self):
        assert all((j,k)==(0,0) for i,j,k in self)
        return [self.get((i,0,0),0) for i in range(max((e[0] for e in self),default=0)+1)]
    def at(self,x,y=None,z=None):
        return sum(v*x**i*(y**j if j else 1)*(z**k if k else 1)
                   for (i,j,k),v in self.items())

X,Y,Zvar = [P({e:1}) for e in [(1,0,0),(0,1,0),(0,0,1)]]

def ev(row,x):
    y=0
    for a in reversed(row):
        y=y*x+a
    return y

def diff(row):
    return [i*a for i,a in enumerate(row) if i]

@lru_cache(None)
def matrix(n):
    d=lcm(*(comb(n,i) for i in range(n+1)))
    return [[comb(j,i)*(d//comb(n,i)) for i in range(j+1)] for j in range(n+1)]

def controls(p):
    """Unit-cube Bernstein form up to a common positive factor."""
    if not p:
        return [[0]]
    f=lcm(*(c.denominator for c in p.values()))
    t={e:int(c*f) for e,c in p.items()}
    nx,ny,nz=tuple(max(a) for a in zip(*p))
    for n in [nx,ny,nz]:
        rows=matrix(n)
        r={}
        for (i,j,k),c in t.items():
            for h in range(i,n+1):
                e=j,k,h
                r[e]=r.get(e,0)+c*rows[h][i]
        t=r
    # Third variable only used for scalar tests, never subdivided here.
    return [[t.get((i,j,k),0) for j in range(ny+1) for k in range(nz+1)]
                for i in range(nx+1)]

def bisect(A,axis):
    """Subdivide the selected variable, keeping both closed halves."""
    if not axis:
        A=list(zip(*A))
    L,R=[],[]
    for row in A:
        a,b=[],[]
        while row:
            n=len(row)-1
            a.append(row[0]<<n)
            b.append(row[-1]<<n)
            row=[x+y for x,y in zip(row,row[1:])]
        L.append(a)
        R.append(b[::-1])
    if not axis:
        return list(zip(*L)),list(zip(*R))
    return L,R

def verify(p,needed=None):
    """Prove p >= 0 whenever needed > 0, or everywhere if no condition."""
    assert all(k==0 for i,j,k in p)
    if needed is not None:
        assert all(k==0 for i,j,k in needed)
    leaves=0
    work=[(controls(p),None if needed is None else controls(needed),0)]
    while work:
        a,b,h=work.pop()
        if min(map(min,a))>=0 or (b and max(map(max,b))<=0):
            leaves+=1
            continue
        if b and min(map(min,b))>=0:
            b=None
        if h>=38 or (b is None and max(map(max,a))<0):
            raise ValueError("unresolved polynomial")
        axis=(h%2) if len(a[0])>1 else 0
        al,ar=bisect(a,axis)
        bl,br=bisect(b,axis) if b else (None,None)
        work.append((al,bl,h+1))
        work.append((ar,br,h+1))
    return leaves

QK=10**9
QU=10**12
GAMMAS=(0,20,35,50)
def coefficients():
    rows=[list(map(int,line.split())) for line in
          Path(__file__).with_name('data').joinpath('profiles').read_text().splitlines()]
    assert [len(r) for r in rows]==[11,9]+[24]*(len(GAMMAS)-1)
    assert all(abs(x)<10**16 for row in rows for x in row)
    assert rows[0][0]==QU
    ks=[1000*ev(rows[1],X)]
    for g,row in zip(GAMMAS[1:],rows[2:],strict=True):
        assert g==row[0]
        # Chebyshev recurrence.
        t=[P(1),X]
        for _ in range(2,23):
            t.append(2*X*t[-1]-t[-2])
        ks.append(sum(ti*ci for ti,ci in zip(t,row[1:],strict=True)))
    return rows[0],[(k*(1-X**2)).univariate() for k in ks]
L,K=coefficients()

def calibration():
    # M(u)=ell(1-u), with ell and M scaled by QU.
    M=ev(L,1-X).univariate()
    derivative=[(3+2*i)*c for i,c in enumerate(M)]
    n=verify(ev(derivative,X))
    r=1-X**2
    W=QU-X**3*ev(M,X**2) # QU U
    n+=verify(W-QU*(r**2)-Rat(57,40)*QU*r*(1-r))
    n+=verify(QU*(r**2)+2*QU*r*(1-r)-W)
    for a,h in [(1090,1530)]:
        n+=verify(2*QU*(2*a*r+h*(1-2*r))-1000*X*ev(derivative,X**2))
    # Two charts at the corner of the edge test. After cancelling (1-v)
    # from 1-v^(2i+3), the quotient is a geometric series.
    u,v=X,Y
    H=sum(c*u**i*sum(v**k for k in range(2*i+3)) for i,c in enumerate(M))
    r,R=1-u,1-u*v*v
    e=QU**2*(1+v)**2*(r+R)*(256*r+49*R*v*v)-256*r*R*H**2
    e=e.at(1-X,1-Y)
    for x,y in [(X,X*Y),(X*Y,X)]:
        n+=verify(e.at(x,y).factor_out(0,2))
    return n

def posterior(c):
    """Upper tangent to the concave K, on each dyadic interval in sqrt(1-r)."""
    r=1-X**2
    y=QU-2*X**3*ev(L,r)
    rhs=53**2*(r*(1-r))**2*(1+r)
    count=0
    work=[(0,2),(1,2)]
    while work:
        i,n=work.pop()
        assert 2<=n<=2**20
        u=Rat(0) if i==0 else Rat(1) if i==n-1 else Rat(2*i+1,2*n)
        w=y.at(u)/QU
        assert isinstance(w,Rat) and -1<=w<=1
        T=ev(c,w)+ev(diff(c),w)*(Rat(1,QU)*y-w)
        gap=QK**2*rhs-100*(1+17*r)*T**2
        local=gap.at((X+i)*Rat(1,n))
        if min(map(min,controls(local)))>=0:
            count+=1
        else:
            work.extend([(2*i,n*2),(2*i+1,n*2)])
    return count

def local(i):
    g=GAMMAS[i]
    f=K[i]
    y=2*X-1
    n=verify(-ev(diff(diff(f)),y))
    n+=verify(ev(f,y))+verify(52*QK//100-ev(f,y))
    assert ev(f,1)==ev(f,-1)==0
    assert 2*ev(diff(f),1)>=(-4*QK if i else -245*QK//100)
    m=posterior(f)
    # First form the centered second difference as a polynomial in y,d.
    delta=2*ev(f,X)-ev(f,X+Y)-ev(f,X-Y)
    g2=delta.factor_out(1,2)
    assert g2*Y**2==delta
    g2series={}
    for (j,k,_),v in g2.items():
        g2series.setdefault(k,[0]*len(f))[j]=v
    for y in [X,-X]:
        d=(1-X)*Y
        G=sum(ev(c,y)*d**k for k,c in g2series.items())
        l,r=ev(f,y-d),ev(f,y+d)
        assert G*d**2==2*ev(f,y)-l-r
        gate=None
        if i:
            gate=ev(f,y)-ev(K[i-1],y)-(g-GAMMAS[i-1])*(QK//100)*d
        for add in [0,49]:
            p=256*(l*2+d**2*G)+2*add*(r-2*g*(QK//100)*d)
            n+=verify(256*QK**2-G*p,gate)
    return n,m

def comparison():
    # Independent variables k,z,u with u later specialized to cz.
    k,z,u=X,Y,Zvar
    d=1+Rat(9,10)*u
    t=(1-Rat(2,3)*k*z+(k*k*Rat(1,4)-Rat(67,10))*z*z)*d+Rat(28,5)*u*z*z
    # V=d^2(H+zH'), differentiating u=cz along a ray.
    def ray(f):
        return P({(i,j,l):(j+l)*c for (i,j,l),c in f.items()})
    v=t*d+d*ray(t)-t*ray(d)
    gap=d*(d-k*z*t)**2*(d+u*t)-Rat(2809,100)*z**2*t**2*d**2-(1-2*z**2)*t*v*(d+u*t)
    ps=[t-Rat(63,100)*d,d-k*z*t,gap.factor_out(1,2)]
    n=0
    work=[(Rat(-5),Rat(12))]
    while work:
        a,b=work.pop()
        assert b-a>=Rat(1,4096)
        for test in ps:
            f=test.at(a+(b-a)*X,Rat(1,20)*Y,Rat(16,5)*Zvar)
            if min(map(min,controls(f)))<=0:
                work.extend([(a,(a+b)/2),((a+b)/2,b)])
                break
        else:
            n+=1
    return n

def check():
    print("C scalar boxes",comparison(),"calibration leaves",calibration(),flush=True)
    for i,g in enumerate(GAMMAS):
        print("C heat gamma*100",g,"polynomial leaves and posterior intervals",local(i),flush=True)

if __name__=='__main__':
    check()
