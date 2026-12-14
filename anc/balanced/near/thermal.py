"""Rational supports from the verified heat inequality and convex tangencies."""
from fractions import Fraction as F
from functools import lru_cache
from math import floor, isqrt, lcm

from algebra import K, QK, GAMMAS, diff

if not __debug__:
    raise RuntimeError("enable assertions")

D=1<<46
UNIT=1<<44
Z=F(4473,100000)
Q=1-Z*Z
ZERO,ONE=F(0),F(1)
VARIANTS=((ONE,0),(F('1.09'),F('3.06')))
G=tuple(F(g,100) for g in GAMMAS)
KP=[diff(k) for k in K]

def down(x):
    return F(floor(x*10**10),10**10)

def knots():
    out=[]
    for i in range(-96,97):
        m=F(i,96)
        value=F(19993,20000)*Z*(1-m*m)*(7*m*m-14*m)/20
        out.append(F(16*floor(UNIT*value/16),UNIT))
    assert out[0]==out[96]==out[-1]==0 and max(map(abs,out))<1
    return out
J=knots()

def tilt(N,i):
    a,r=divmod(i+N,N//96)
    t=F(r,N//96)
    b=J[a]+t*(J[a+1]-J[a]) if r else J[a]
    assert (b*UNIT).denominator==1
    return b

def poly(p,x):
    # p(x) divided by QK, Horner scheme with one final fraction.
    a,b=x.numerator,x.denominator
    t=p[-1]
    h=1
    for v in p[-2::-1]:
        h*=b
        t=t*a+v*h
    return F(t,h*QK)

@lru_cache(50000)
def value(j,a):
    return poly(K[j],a)

def low(j,interval):
    a,b=interval
    return min(value(j,a),value(j,b))

def H(k,z,c):
    assert -5<=k<=12 and 0<=c<=64
    return 1-2*k*z/3+z*z*(k*k/4-F('6.7')+56*c*z/(10+9*c*z))

def constants():
    assert Z<=F(1,20)
    assert H(F('4.9'),Z,0)>=F('.852')
    C,M=F('.500251'),F('1.02392')
    assert C*C*Q>=(1-C)**2
    assert M*(1+Q)*(1-Z*C)>=2
    assert 12*Z<=F(6,10) and 2*F('.95')*Q>1

def price(t):
    return min(2*t,57*t/40)

class Comparison:
    def __init__(self,interval,x0,x1,j,L):
        a,b=interval
        assert -1<=a<b<=1 and 0<=x0<=x1 and L>=0
        self.a,self.b=a,b
        self.L=L
        self.j=j
        self.x0,self.x1=x0,x1
        self.g=G[j]
        self.lo=low(j,interval)
        self.hi=min(F('.52'),value(j,a)+max(0,poly(KP[j],a))*(b-a))
        assert self.hi>0 and self.hi>=self.lo>=0
        self.cache={}

    def rates(self,ell,Bmax):
        key=ell,Bmax
        if key not in self.cache:
            j,b=self.j,self.b
            factor=max(1-2*ell*Z/3,H(ell,Z,64))
            M=down(Bmax*factor)+F(1,10**10)
            assert M>=Bmax*factor and M>0
            y=min(ONE,b+4*Z*M)
            sec=poly(KP[j],b) if b==y else (value(j,y)-value(j,b))/(y-b)
            r=down(2*sec)
            ratio=down(min(ONE,Q*self.L/M))
            assert 0<=ratio<=1 and r>=F('-4.01')
            self.cache[key]=(r,ratio)
        return self.cache[key]

    def select(self,A,factor):
        g=self.g
        Bmax=max(F(1,10**6),self.hi-A*g*self.x0)
        def penalty(ell):
            r,R=self.rates(ell,Bmax)
            if A==1:
                p1,p2=price(r-2*g),price(r+2*g)
                return -p1-R*(p2-p1)/2
            return factor*g*(1-R)-price(r)
        ell=max(F(-5),min(ZERO,penalty(ZERO)))
        k=max(ell,penalty(ell))
        c=down(32*max(0,self.lo-A*g*self.x1)/(1-self.a))
        assert -5<=k<=12 and 0<=c<=64
        return k,c

    def slopes(self,A):
        # Possible extrema of u+[1-Au]_+ R with u=gamma*x/K(m).
        # K(m)=0 needs no ratio. For all other m the checked hi>0
        # yields the left bound. At lo=0 the right endpoint is infinite.
        left=self.g*self.x0/self.hi
        right=1/A if not self.lo else min(1/A,self.g*self.x1/self.lo)
        return [left,right] if left<right else [left]

def power(k,c):
    # P/(1+t xi)=H(k,Z xi,c), P/Q = H/(1-Z xi/2).
    t=F(9,10)*c*Z
    a=-2*k*Z/3
    b=Z*Z*(k*k/4-F(67,10))
    return (ONE,a+t,b+a*t,t*(b+F(56,9)*Z*Z)),(ONE,t-Z/2,-t*Z/2,ZERO),t

def controls(row,l=0,n=1):
    # Cubic Bernstein coefficients on [l/n,(l+1)/n], scaled by 3*n^3.
    a,b,c,d=row
    a,b,c=a*n**3,b*n**2,c*n
    a,b,c=a+l*(b+l*(c+l*d)),b+l*(2*c+3*l*d),c+3*l*d
    return (3*a,3*a+b,3*a+2*b+c,3*(a+b+c+d))

def child(k,c):
    # t>=0 by select, so all controls of 1+t*xi are positive.
    p,_,t=power(k,c)
    return min(a/b for a,b in zip(controls(p),controls((ONE,t,0,0))))

def offer(p,q,K,A,u,J):
    # Numerator of D*(K*R_A(u,xi)-xi*J), expressed over q.
    # Multiplication by xi shifts the q coefficients by one place.
    x=K*max(0,1-A*u)
    y=K*u
    h=tuple(D*(x*a+y*b-J*q[i-1]) for i,(a,b) in enumerate(zip(p,q))) # q[-1]=0
    scale=lcm(*(v.denominator for v in h+q))
    return tuple(tuple(v.numerator*(scale//v.denominator) for v in row) for row in (h,q))

def ordinate(options,l,n):
    # Choose one A for the entire interval. Every required ratio
    # extremum and every Bernstein coefficient must pass for that A.
    def lower(p,q):
        a,b=controls(p,l,n),controls(q,l,n)
        assert min(b)>0
        return min(h//k for h,k in zip(a,b))
    return max(min(lower(p,q) for p,q in choice) for choice in options)

def supports(n,i,x0,x1):
    a=max(-ONE,F(i-1,n))
    b=min(ONE,F(i+1,n))
    y=F(i,n)
    bias=tilt(n,i)
    box=(max(-ONE,a-x1),b-x0)
    deep=(max(-ONE,a-3*x1),b-x0)
    assert box[0]<box[1]
    l2=F('.852')*low(0,deep)
    l1=ZERO
    for j,g in enumerate(G):
        trial=Comparison(box,ZERO,2*x1,j,l2)
        k,c=trial.select(ONE,0)
        l1=max(l1,down(max(0,low(j,box)-2*g*x1)*child(k,c)))
    intervals=[(0,2),(3,6),(4,6),(5,6)]
    rows=[[] for _ in intervals]
    for j,g in enumerate(G):
        trial=Comparison((a,b),x0,x1,j,l1)
        options=[]
        for A,factor in VARIANTS if j else VARIANTS[:1]:
            k,c=trial.select(A,factor)
            p,q,_=power(k,c)
            options.append([offer(p,q,value(j,y),A,u,bias) for u in trial.slopes(A)])
        for row,(l,n0) in zip(rows,intervals,strict=True):
            row.append(ordinate(options,l,n0))
    rows[0]=[min(col) for col in zip(*rows,strict=True)]
    assert all(abs(t)<=D for row in rows for t in row)
    return rows

def heat(folder,n):
    count=0
    with (folder/f'heat{n}').open('w') as f:
        for i in range(-n,n+1):
            print(int(D*tilt(n,i)),file=f)
        if n>=384:
            for k in range(0 if n==768 else 8,16,2):
                for i in range(k-n,n-k+1):
                    rows=supports(n,i,F(k,n),F(k+2,n))
                    print(k,i,*(v for row in rows for v in row),file=f)
                    count+=1
    print("C heat supports N",n,"nodes",2*n+1,"panel nodes",count,flush=True)

def root(x):
    b=1<<92
    a=isqrt(x.numerator*b*b//x.denominator)
    assert a*a*x.denominator<=x.numerator*b*b<(a+1)**2*x.denominator
    return F(a,b),F(a+1,b)

def tangent(k,j,den,second):
    # Locate a trial point using integer-only square roots. Only the final
    # value and derivative enclosures are used in the certificate.
    a=4473*(j+1)
    b=100000*den
    p=F(a*a,b*b)
    q=1-p
    lam=F(k*k,1024)
    assert 0<lam*p<1
    d=1<<60
    lo,hi=0,d
    while hi-lo>1:
        y=(lo+hi)//2
        g=isqrt((b*b-a*a)*y*y+a*a*d*d)
        if second:
            positive=k*k*g*(g+b*y)**2>1024*b*(d+y)**2*(b*g+(b*b-a*a)*y)
        else:
            h=isqrt((b*b-a*a)*d*d+a*a*y*y)
            positive=(1024*b*b-k*k*a*a)*g*h<1024*b*y*((b*b-a*a)*h+a*a*g)
        if positive:
            hi=y
        else:
            lo=y
    y=F(lo,d)
    gl,gu=root(p+q*y*y)
    if second:
        x=y/(1+y)
        end=F(1,2)
        val=lam*x+1/(gu+y)-1/(1+root(q)[0])
        def derivative(g):
            return lam-(1+y)**2*(g+q*y)/(g*(g+y)**2)
        dl=derivative(gl)
        du=derivative(gu)
    else:
        hl,hu=root(q+p*y*y)
        x=y
        end=ONE
        val=lam*x+(gl+hl-1-y)/p
        dl=lam+(q*y/gu+p*y/hu-1)/p
        du=lam+(q*y/gl+p*y/hl-1)/p
    assert 0<=x<=end and dl<=du
    return max(0,floor(D*(val+min(-x*du,(end-x)*dl))))

def tangents(folder):
    with (folder/'tangents').open('w') as f:
        groups=[(24*2**i,range(24,2*24)) for i in (5,4,3,2)]
        groups.append((6,range(3,6)))
        for den,indices in groups:
            for j in indices:
                for k in range(1,513):
                    print(den,j,k,tangent(k,j,den,False),tangent(k,j,den,True),file=f)
    print("C tangent pairs",(4*24+3)*512,flush=True)

if __name__=='__main__':
    from pathlib import Path
    import sys
    constants()
    out=Path(sys.argv[1])
    tangents(out)
    for n in (96,192,384,768):
        heat(out,n)
