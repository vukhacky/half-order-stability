"""Exact check of the two scalar inequalities in the strip .07 <= m <= .90.
Pure Python integer arithmetic. Parameters are fixed, with no optimizer in this verifier.
The other verifiers establish the level-one and rho=16/25 inputs independently.
"""
from math import isqrt, comb
from functools import lru_cache
from pathlib import Path
import json
if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

L=10**6
B=10**7
D=L*2**42
N=2**15
step=D//N
assert step*N==D and step%2==0
folder=Path(__file__).parent
read=lambda name:json.loads((folder/name).read_text())
wtable=read('w1_data.json')
def ceil(n,d):
    assert d>0
    return -((-n)//d)

# Q(t)=sqrt(2+2*t^6/(2-t^4)^(3/2)).
# On 0<=t<=1 it is convex, as an increasing convex function of
# t^3/(2-t^4)^(3/4), which is convex. Fixed point unit 1/D.
def qbounds(z):
    assert 0<=z<=D
    v=2*D**4-z**4
    u=isqrt(v)
    a=2*D*D*z**6
    return isqrt(2*D*D+a//(v*(u+1))),isqrt(2*D*D+a//(v*u))+1
lower=[0]*(N+1)
upper=[0]*(N+1)
for i in range(N-1,-1,-1):
    lower[i]=lower[i+1]+qbounds(i*step+step//2)[0]*2*step
    upper[i]=upper[i+1]+(qbounds(i*step)[1]+qbounds((i+1)*step)[1])*step

def integral(t):
    # integral from t/D to 1, bounded in units 1/(2 D^2)
    k=ceil(t,step)
    if k*step==t:
        return lower[k],upper[k]
    a,b=t,k*step
    lo=qbounds((a+b)//2)[0]
    hi=qbounds(a)[1]+qbounds(b)[1]
    return lower[k]+2*(b-a)*lo, upper[k]+(b-a)*hi

@lru_cache(maxsize=100000)
def primitive(x):
    assert -D<=x<=D
    if x<0:
        a,b=primitive(-x)
        return -b,-a
    t=isqrt(isqrt((D-x)*D**3))
    return integral(min(D,t+1))[0],integral(t)[1]

@lru_cache(maxsize=100000)
def root_p(x):
    return isqrt((D+x)*D)

def phi(x):
    # sqrt(psi''(x)) for psi(t)=1-(sqrt(1+t)+sqrt(1-t))/2
    assert -D<x<D
    w=D**4
    return (isqrt((w//((D+x)*(root_p(x)+1))+w//((D-x)*(root_p(-x)+1)))//8),
            isqrt((w//((D+x)*root_p(x))+w//((D-x)*root_p(-x))+2)//8)+1)

@lru_cache(maxsize=300000)
def sec(m,x):
    if x==m:
        return phi(m)
    a,b=sorted((m,x))
    l,r=primitive(a)
    u,v=primitive(b)
    lo=(u-r)//(2*(b-a))
    hi=ceil(v-l,2*(b-a))
    if b-a<D//100:
        # use a convexity bound as well when the interval is short
        y=abs(a+b)//2
        lo=max(lo,phi(y)[0])
        hi=min(hi,ceil(phi(a)[1]+phi(b)[1],2))
    assert 0<lo<=hi
    return lo,hi

@lru_cache(maxsize=300000)
def jbounds(m,x):
    upper=lower=0
    for s in (1,-1):
        u=root_p(s*m)
        v=root_p(s*x)
        upper+=ceil(D**4,4*u*(u+v)**2)
        lower+=D**4//(4*(u+1)*(u+v+2)**2)
    return lower,upper

def check_point(row):
    l,h,b,c,alpha,eta=row
    stack=[(l*(D//L),h*(D//L),-D,D,0)]
    passed=0; maximum=0
    while stack:
        a,e,x,y,depth=stack.pop()
        assert (a+e)%2==0 and (x+y)%2==0
        u,v=(a+e)//2,(x+y)//2
        mid=sec(u,v)[0]
        vertices=[(a,x),(a,y),(e,x),(e,y)]
        js=[jbounds(m,z) for m,z in vertices]
        osc=max(j[1] for j in js)-min(j[0] for j in js)
        # |z-m| interpolates from above and oscillates by at most (y-x)+(e-a).
        adj=ceil(osc*((y-x)+(e-a)),4*D)
        flag=True
        for (m,z),(_,j) in zip(vertices,js):
            q=2*mid-sec(a+e-m,x+y-z)[1]
            w=ceil(abs(z-m)*j,D)+adj
            if (2*b*q+c*D-alpha*j)*D<=eta*w*w:
                flag=False
                break
        if flag:
            passed+=1;maximum=max(maximum,depth)
            continue
        if depth>=35:raise ArithmeticError(('scalar',row,a/D,e/D,x/D,y/D))
        if y-x>=e-a:
            stack.extend(((a,e,x,v,depth+1),(a,e,v,y,depth+1)))
        else:
            stack.extend(((a,u,x,y,depth+1),(u,e,x,y,depth+1)))
    return passed,maximum

# Polynomials in u with integer coefficients, low powers first.
def plus(*terms):
    out=[0]*max(len(t) for t in terms)
    for t in terms:
        for i,z in enumerate(t):
            out[i]+=z
    return out

def scale(a,k):
    return [t*k for t in a]
def prod(a,*args):
    for b in args:
        c=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b):
                    if y:c[i+j]+=x*y
        a=c
    return a

U=[-1,0,2]       # 2u^2-1
V=[0,1,1]        # u(1+u)
R=[0,0,4,0,-4]   # rho^2
sig=[0,0,4,4]    # 4u^2(1+u)
S2=scale(prod(R,R),625**2)
den=1000*L**16*256**2
def change(X):
    # den * [m^2/1000+(tau(m)-m^2/1000)*(rho/.64)^4], m=X/L
    return plus([X**2*L**14*256**2],scale(S2,39*X**2*L**14+100*X**8*L**8+300*X**16))
def weight(X):
    p=L-X
    return min([p*L**3]+[max(k*p,y*L+l*p)**2 for k,y,l,*_ in wtable])

def energy(row,a,h):
    l0,h0,b,c,alpha,eta=row
    # bound increasing positive terms from below with P(a) and decreasing ones with P(h)
    lo=change(a)
    omlo=plus([den],scale(lo,-1))
    omhi=plus([den],scale(change(h),-1))
    part=plus([alpha*den**2-4*B*(h**2*L**14*256**2)*den],scale(lo,(4*B-alpha)*den),
              scale(prod([1,-1],omhi,omhi),eta))
    # common denominator B^2 L^4 den^2
    positive=scale(prod(U,part),B*L**4)
    first=scale(prod(V,omlo),B**2*L**4*den)
    W=weight(a)
    W0=L**4-a*a*L**2
    assert 0<=W<=W0
    penalty=plus([2*(b*b+c*B)*W],scale(R,(b*b+2*c*B)*(W0-W)))
    # factor 2 to remove the half on second-level residual
    return plus(scale(positive,2),scale(first,-2),scale(prod(sig,U,penalty),-den**2))

def positive_on_u(pol):
    # u=(u0+z)/(1+z), 0<=z, u0=9403124/10^7.
    # Homogeneous Horner transform with positive denominator.
    d,e=9403124,10**7
    assert e*e<2*d*d and (2*d*d-e*e)**2*625<369*e**4
    t=[pol[-1]]
    for i,p in enumerate(reversed(pol[:-1]),1):
        h=p*e**i
        t=[d*x+e*y+h*comb(i,j) for j,(x,y) in enumerate(zip(t+[0],[0]+t))]
    return min(t)>0

def check_energy(row):
    stack=[tuple(row[:2])]
    passed=0
    while stack:
        l,h=stack.pop()
        if positive_on_u(energy(row,l,h)):
            passed+=1
        elif h-l>1:
            mid=(l+h)//2
            stack.extend(((l,mid),(mid,h)))
        else:
            raise ArithmeticError(('energy',row,l,h))
    return passed

def main():
    rows=read('params.json')
    assert len(rows)==105 and all(type(v) is int for row in rows for v in row)
    assert len(wtable)==15 and all(min(r[:3])>0 for r in wtable)
    h=70000
    total=tot_e=0
    for row in rows:
        l,t,b,c,alpha,eta=row
        assert l==h and l<t<=900000 and b>0 and b*b+2*c*B>=0 and 0<alpha<4*B and eta>=0
        h=t
        count=check_energy(row)
        tot_e+=count
        n,depth=check_point(row)
        total+=n
        print(l,t,n,depth,count,flush=True)
    assert h==900000
    central=[0,70000,6000000,-1800000,33440000,30000000]
    k,dep=check_point(central)
    print('Central scalar',k,'leaves, depth',dep)
    print('Contact OK',len(rows),'strips',total,'point leaves',tot_e,'energy leaves')

if __name__=='__main__':main()
