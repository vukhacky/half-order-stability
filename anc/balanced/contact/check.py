"""Contact lemma. Exact polynomial computations over Q(sqrt(2)).
The sole numerical input is weights.txt. All integer operations are unbounded.
"""
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, gcd, lcm
from pathlib import Path

if not __debug__:raise RuntimeError("Enable assertions")
low,high=[list(map(int,row.split())) for row in
          Path(__file__).with_name('weights.txt').read_text('ascii').splitlines()]
assert len(low)==len(high)==21
vmax=Q(23,80)
assert min(low[0],high[0])>=1600 and all(10000<=r[15]<=15000 for r in (low,high))

# Pairs (a,b) represent a+b sqrt(2). A sparse polynomial key gives the
# powers of (v,x,u). Its denominator consists of a positive integer
# and the powers of A, B, C, 25 rho_*^2, and the numerator of alpha.
def positive(z):
    a,b=z
    if a>=0 and b>=0:return a+b>0
    if a<=0 and b<=0:return False
    return a*a>2*b*b if a>0 else a*a<2*b*b

def add(d,k,a,b):
    c,e=d.get(k,(0,0))
    if a+c or b+e:d[k]=a+c,b+e
    else:d.pop(k,None)

def times(f,g):
    h={}
    for (i,j,k),(a,b) in f.items():
        for (s,t,u),(c,d) in g.items():
            add(h,(i+s,j+t,k+u),a*c+2*b*d,a*d+b*c)
    return h

origin=(0,0,0)
one={origin:(1,0)}
trivial=(1,0,0,0,0,0)
# A=1-v^2, B=1+v^2, C=A^2-4v^2, 25 rho_*^2, numerator of alpha
factors=[]
@cache
def factor(i,n):
    assert n>=0
    if n==0:return one
    return times(factor(i,n-1),factors[i])

def lift(p,d):
    """Scale the numerator of p up to a given common denominator d."""
    m,r=divmod(d[0],p.d[0])
    assert not r and m>0
    z=p.n
    for i,(a,b) in enumerate(zip(d[1:],p.d[1:],strict=True)):
        if a!=b:z=times(z,factor(i,a-b))
    return z if m==1 else {k:(a*m,b*m) for k,(a,b) in z.items()}

def common(ps):
    return (lcm(*(p.d[0] for p in ps)),)+tuple(map(max,zip(*(p.d[1:] for p in ps))))

class P:
    def __init__(self,x,d=trivial):
        self.n=({origin:(x,0)} if x else {}) if type(x) is int else x
        self.d=d if self.n else trivial
    def __neg__(p):
        return P({k:(-a,-b) for k,(a,b) in p.n.items()},p.d)
    def __add__(p,q):
        if type(q) is int:q=P(q)
        if not q.n:return p
        if not p.n:return q
        d=common([p,q])
        h=lift(p,d).copy()
        for k,(a,b) in lift(q,d).items():add(h,k,a,b)
        return P(h,d)
    __radd__=__add__
    def __sub__(p,q):return p+(-q)
    def __rsub__(p,q):return q+(-p)
    def __mul__(p,q):
        if type(q) is int:
            if not q:return P(0)
            return P({k:(a*q,b*q) for k,(a,b) in p.n.items()},p.d)
        d=(p.d[0]*q.d[0],)+tuple(a+b for a,b in zip(p.d[1:],q.d[1:],strict=True))
        return P(times(p.n,q.n),d)
    __rmul__=__mul__
    def __truediv__(p,n):
        assert type(n) is int and n>0
        return P(p.n,(n*p.d[0],)+p.d[1:])
    def __pow__(p,n):
        assert type(n) is int and n>=0
        if not n:return P(1)
        if n==1:return p
        q=p**(n//2)
        return q*q if n%2==0 else q*q*p

v,x,u=(P({tuple(int(i==j) for i in range(3)):(1,0)}) for j in range(3))
rt=P({origin:(0,1)})
A=1-v*v
B=1+v*v
C=A*A-4*v*v
F=12+100*v*v
factors.extend([A.n,B.n,C.n,F.n])
aInv,bInv,cInv,fInv,alphaInv=(P(one,(1,)+tuple(int(i==j) for i in range(5))) for j in range(5))

def set_alpha(p):
    assert len(factors)==4 and p.d[-1]==0
    assert all(k[1:]==(0,0) for k in p.n)
    factors.append(p.n)

def drop_gcd(f):
    g=gcd(*(k for pair in f.values() for k in pair))
    return {j:(a//g,b//g) for j,(a,b) in f.items()} if g>1 else f

def scalar(p):
    assert all(k[1:]==(0,0) for k in p.n)
    return drop_gcd({(k[0],):a for k,a in p.n.items()})

def matrix(M):
    """Associate a jointly scaled polynomial to every upper triangle entry."""
    assert M and all(i<=j for i,j in M)
    d=common(list(M.values()))
    entries={}
    for (i,j),p in M.items():
        for (a,b,c),val in lift(p,d).items():
            assert c==0 and b<=2
            entries[a,b,i,j]=val
    return drop_gcd(entries)

@cache
def line(n,l,r,d):
    """Rows of coefficients of (l+r z)^i (d+d z)^(n-i)."""
    assert n>=0 and 0<=l<r<=d
    rows=[]
    for i in range(n+1):
        w=[0]*(n+1)
        for j in range(i+1):
            a=comb(i,j)*pow(l,i-j)*pow(r,j)*pow(d,n-i)
            for k in range(n+1-i):w[j+k]+=a*comb(n-i,k)
        rows.append(w)
    return rows

def project(f,segment,n=None):
    """Eliminate the first axis, returning every homogeneous coefficient."""
    assert f
    if n is None:n=max(k[0] for k in f)
    rows=line(n,*segment)
    h=[{} for _ in range(n+1)]
    for k,(a,b) in f.items():
        for m,w in zip(h,rows[k[0]],strict=True):
            if w:add(m,k[1:],a*w,b*w)
    return h

def halves(segment):
    l,r,d=segment
    return (2*l,l+r,2*d),(l+r,2*r,2*d)

def posdef(M,n):
    # Signed sum over injective assignments of columns to successive rows.
    rows=[[] for _ in range(n)]
    for (i,j),z in M.items():
        rows[i].append((j,z))
        if i!=j:rows[j].append((i,z))
    state={0:(1,0)}
    for i,row in enumerate(rows):
        new={}
        for mask,(a,b) in state.items():
            for j,(c,d) in row:
                bit=1<<j
                if mask&bit:continue
                s=-1 if (mask>>(j+1)).bit_count()%2 else 1
                add(new,mask|bit,s*(a*c+2*b*d),s*(a*d+b*c))
        if not positive(new.get((2<<i)-1,(0,0))):return False
        state=new
    return True

# rho=4v(1-v^2)/(1+v^2)^2, R=C/B^2, L=A/B
rho=4*v*A*bInv**2
L=A*bInv
sd=2*v*aInv
r=rt*C*aInv*bInv/2
rInv=rt*A*B*cInv
sigma=rt*B*aInv/2
reciprocal=A*A*cInv
D=sd*sd
w=x*sd
xi=w*w*reciprocal
assert not (1-r*rInv).n and not (1-(1-D)*reciprocal).n
assert not (1-rho*rho-(C*bInv**2)**2).n
assert not (2*L*L-1-C*bInv**2).n

def assertions():
    tau=(vmax.denominator*v)**2/vmax.numerator**2
    par=[(l+(h-l)*tau)/10000 for l,h in zip(low,high,strict=True)]
    g0,kappa,alpha,T,d1,d2,s2,s3,s4,s5,s6,q3,q4,q5,q6,t,G,d3,d5,d6,d7=par
    yield 'alpha',scalar(alpha)
    # Positive diagonal of the pointwise matrix at v=e=o=0.
    assert low[4]<0 and low[18]<0 and low[17]==0
    assert low[2]*low[5]+low[3]**2<0
    set_alpha(alpha)
    inv_alpha=P(lift(P(1),alpha.d))*alphaInv
    assert not (1-alpha*inv_alpha).n
    gamma=g0+xi/4
    ell=(t+s2*rt/2)*reciprocal/2-G*rInv/2
    nu=t-t*t/4
    M=rt+t*(rt/2-L)
    yield 'C0 at zero',scalar(g0+d6+r*(ell-ell*ell*inv_alpha))
    yield 'majorant',scalar(F-25*rho**2)
    rho_inv_sq=25*fInv
    assert not (rho_inv_sq*F-25).n
    s=[None,None,s2,s3,s4,s5,s6]+[P(19)/10]*3
    q=[None,None,P(0),q3,q4,q5,q6]+[P(0)]*3

    # Cross term at lower input (Y,Q) and higher input (J,K), with
    # sqrt(i+1) omitted. beta is the Y coefficient of V_{i+1}/(i+1).
    def cross(i,beta,J,K,Y,Q):
        W=beta*J+q[i+1]*K/(i+1)
        return w*(r*L*(t*Y*W+kappa*J*Y)+r*reciprocal*Q*(t*J+rt*W)-G*(J*Q+K*Y))

    def form(i,beta,Y,Q):
        z=((d2 if i%2 else d1)-1)*Y*Y
        if i%2:z+=(1-r*L*(t*s2+kappa)/2-d7)*Y*Q
        else:z+=(-2+12*g0+r*L*t*s2/2+d3)*Y*Q
        z+=(gamma+(d6 if i%2 else d5))*Q*Q
        z+=gamma*(rho_inv_sq**(i-1)-1)*(2*Y+Q)**2
        V=s[i]*Y+q[i]*Q
        z+=r*(nu*i*Y*Y+M*Y*V-t*L*Q*V/2-V*V/(2*i))
        if i>=6:
            a=cross(i,beta,1,0,Y,Q)
            b=cross(i,beta,0,1,Y,Q)
            z-=rInv*(a*a-4*a*b+9*b*b)/2
        if i>=7:z-=r*i*(P(Y*Y)+P((2*Y+Q)**2)/5)/2
        return z

    block={}
    for i in range(2,9):
        beta=s[i+1]/(i+1)
        for b in ([P(0),beta] if i>=7 else [beta]):
            a=form(i,b,1,0)
            d=form(i,b,0,1)
            c=(form(i,b,1,1)-a-d)/2
            if i>=7:
                label='tail %s %s'%(i,'right' if b.n else 'left')
                yield label,matrix({(0,0):a,(0,1):c,(1,1):d})
            else:
                # Congruence scaling each degree by sqrt(6!/i!).
                m=factorial(6)//factorial(i)
                k=2*(i-2)
                block[k,k]=m*a
                block[k,k+1]=m*c
                block[k+1,k+1]=m*d
                if i<6:
                    for j in range(2):
                        for l in range(2):
                            block[k+j,k+2+l]=m*cross(i,b,1-l,l,1-j,j)/2
    yield 'block',matrix(block)

    # x and u now parametrize the pointwise triangle.
    e=sigma-1+sigma*(1-u)*(2*x-1)
    o=sigma*u
    z=e*e+o*o-D
    d4=8*g0+r*L*t*s2/2-2
    a=r*(L*(t*s2/2+kappa)*e-alpha*e*e-2*T*e-T*T*inv_alpha)-G*z-d2
    b=o*(d7-G*e)
    d=o*G/2
    n=(2*G-4*d6)*o*o-d4*e-d1
    # A rank-one addition annihilates the input (H,e,z).
    h=n+16*z*z
    j=-d3/2-16*e*z
    k=-d5+16*e*e
    yield 'determinant',drop_gcd((a*(h*k-j*j)+2*b*d*j-d*d*h-b*b*k).n)

unit=(0,1,1)

def chi_test(f,n,seg=unit,depth=0):
    a,b,d=project(f,seg,2)
    assert posdef(a,n) and posdef(d,n)
    if posdef(b,n):return 1,depth
    assert depth<8
    left,right=(chi_test(f,n,h,depth+1) for h in halves(seg))
    return left[0]+right[0],max(left[1],right[1])

def square_test(f,a=unit,b=unit,depth=0):
    m=max(k[1] for k in f)
    grid=[[positive(c.get((),(0,0))) for c in project(row,b,m)]
          for row in project(f,a)]
    if all(all(row) for row in grid):return 1,depth
    assert depth<18 and all(grid[i][j] for i in [0,-1] for j in [0,-1])
    if depth%2:
        left,right=(square_test(f,h,b,depth+1) for h in halves(a))
    else:
        left,right=(square_test(f,a,h,depth+1) for h in halves(b))
    return left[0]+right[0],max(left[1],right[1])

def run():
    assert 0<vmax<Q(3,10) and 4*vmax*(1-vmax**2)/(1+vmax**2)**2>Q(9,10)
    # The scalar part of the tail argument uses rho_*^2<.82.
    bound=Q(41,50)
    assert Q(12,25)+4*vmax**2<bound
    assert Q(4,25)*bound**(-6)*(bound**(-2)-1)>Q(1,5)
    scalar_tests={'alpha','majorant','C0 at zero'}
    matrices={'block':10,'tail 7 left':2,'tail 7 right':2,
              'tail 8 left':2,'tail 8 right':2}
    pending=scalar_tests|matrices.keys()|{'determinant'}
    scores=[0]*3
    for label,f in assertions():
        pending.remove(label)
        controls=project(f,(0,vmax.numerator,vmax.denominator))
        if label in scalar_tests:
            assert all(positive(c.get((),(0,0))) for c in controls),label
            counts=[(1,0)]*len(controls)
            k=0
        elif label in matrices:
            counts=[chi_test(c,matrices[label]) for c in controls]
            k=1
        else:
            assert label=='determinant' and all(j<=6 and h<=6 for i,j,h in f)
            counts=[square_test(c) for c in controls]
            k=2
        size=sum(a for a,b in counts)
        scores[k]+=size
        print('contact',label,'controls',len(controls),
              'leaves',size,'depth',max(b for a,b in counts),flush=True)
    assert not pending
    print('contact verified: 1 band, %d scalar coefficients, %d matrix intervals, %d point rectangles'%tuple(scores))

if __name__=='__main__':run()
