"""Alternate exact profile checker for order-half Tsallis mutual information.

Use Python 3.10+. Run python checks/profiles_again.py [profiles/bands.json profiles/anchor.json].
No numerical or symbolic package is required. No routines from the primary
profile verifier are called. Errors abort the run regardless of -O.

Methods:
 - Interpolate the polynomials from their rational evaluations at interior
   nodes and convert to true Bernstein coefficients using Lagrange basis.
 - Test symmetric comparison with the variable
         u = sqrt((1+sqrt(1-m^2))/2).
 - Derive all basis tables by brute-force isotonicity tests and Walsh sums.
 - Bound each base posterior polynomial at the center of a crossover
   interval by the sum of absolute higher Taylor terms on that interval.
"""
import sys, json, hashlib
from math import factorial, comb, isqrt, gcd, lcm
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from pathlib import Path

# Decimal constants written as exact rational strings.
def cell(left,right,alpha,lam,beta,p0,p1):
    return Q(left),Q(right),Q(alpha),Q(lam),Q(beta),Q(p0,4096),Q(p1,4096)


data={
 2:cell('.155','.200','.634','1.248','.20755',117,209),
 3:cell('.200','.260','.609','1.227','.20877',208,391),
 4:cell('.260','.305','.577','1.226','.20991',390,592),
 5:cell('.305','.330','.559','1.207','.21050',591,759),
}
L=Q('.654')
R_LO=Q('1.41421356237309504880')
R_HI=Q('1.41421356237309504881')
if not R_LO**2<2<R_HI**2:
    raise ArithmeticError("sqrt(2)")
den=10**11


def check(test,*context):
    if not test:
        raise ArithmeticError(context)


def clear(values):
    """Clear one shared positive denominator."""
    d=lcm(*(t.denominator for t in values))
    return [t.numerator*(d//t.denominator) for t in values]


def normalized(values):
    g=gcd(*values)
    if not g:
        raise ArithmeticError("null polynomial")
    return [v//g for v in values]


@lru_cache(maxsize=None)
def interpolation(degree):
    """Input samples P(i/(d+2)), i=1,...,d+1.
    Return matrix giving Bernstein coefficients of degree d up to a shared
    positive scale. In degree n, multiplying sum b_j t^j(1-t)^(n-j) by
    ((d+2)t-i) updates the unnormalized coefficient vector linearly.
    """
    d=degree
    H=d+2
    fac=lcm(*(comb(d,i) for i in range(d+1)))
    rows=[]
    for i in range(1,H):
        v=[1]
        for j in range(1,H):
            if j!=i:
                v=[(H-j)*w-j*u for u,w in zip(v+[0],[0]+v)]
        # Multiply by d!/prod_{j != i}(i-j) and normalize binomials.
        s=(-1)**(d+1-i)*comb(d,i-1)
        rows.append([z*s*(fac//comb(d,k)) for k,z in enumerate(v)])
    return tuple(zip(*rows))


def to_bern(values):
    d=len(values)-1
    return [sum(a*b for a,b in zip(row,values)) for row in interpolation(d)]


@lru_cache(maxsize=None)
def half_matrix(n):
    # Sequence of left halves b'_j=2^{-j} sum_{k=0}^j binom(j,k)b_k.
    return tuple(tuple(comb(j,k) for k in range(j+1)) for j in range(n+1))


def halves(row):
    d=len(row)-1
    def left(v):
        return [sum(a*b for a,b in zip(line,v))<<(d-j)
                for j,line in enumerate(half_matrix(d))]
    return left(row),left(row[::-1])[::-1]


def positive1(values):
    init=normalized(to_bern(clear(values)))
    stack=[(init,0)]
    leaves=0
    while stack:
        row,depth=stack.pop()
        if min(row)>0:
            leaves+=1
            continue
        check(depth<30 and row[0]>0 and row[-1]>0,"univariate",depth)
        a,b=halves(row)
        stack.extend([(a,depth+1),(b,depth+1)])
    return leaves


def positive2(values):
    # Tensor interpolation. Inner lists initially index the x direction.
    temp=[to_bern(v) for v in values]
    table=[to_bern(v) for v in zip(*temp)]
    g=gcd(*(gcd(*v) for v in table))
    check(g>0,"null polynomial")
    table=[[u//g for u in v] for v in table]
    stack=[(table,0)]
    leaves=0
    while stack:
        box,depth=stack.pop()
        if min(map(min,box))>0:
            leaves+=1
            continue
        check(depth<40 and min(box[i][j] for i in [0,-1] for j in [0,-1])>0,
              "bivariate",depth)
        lft,rgt=zip(*(halves(v) for v in box))
        stack.extend([(list(zip(*lft)),depth+1),(list(zip(*rgt)),depth+1)])
    return leaves


def cheb(v,x,derivative=False):
    # Direct evaluation by differentiation of T_n, including endpoints.
    old,cur=1,x
    op,cp=0,1
    y,dy=Q(1),Q(0)
    for j,c in enumerate(v,1):
        y+=Q(c,den)*(cur-(0 if j%2 else (-1)**(j//2)))
        dy+=Q(c,den)*cp
        old,cur=cur,2*x*cur-old
        op,cp=cp,2*old+2*x*cp-op
    if derivative:
        return dy*(1-x*x)-2*x*y
    return y


def B(v,x):
    return (1-x*x)*cheb(v,x)


def cheb_coeff(v):
    """Chebyshev coefficients via the explicit power formula
        [x^(j-2s)]T_j(x)=(-1)^s j (j-s-1)! 2^(j-2s-1)/(s!(j-2s)!).
    Return ordinary coefficients of 10^11 B(x), including zero powers.
    """
    a=[den]+[0]*len(v)
    for j,t in enumerate(v,1):
        for s in range((j+1)//2):
            k=j-2*s
            q=Q(j*factorial(j-s-1)*2**(k-1),factorial(s)*factorial(k))
            check(q.denominator==1,"integer Chebyshev coefficient")
            a[k]+=(-1)**s*t*q.numerator
    return [v-u for v,u in zip(a+[0,0],[0,0]+a)]


def univariate(v,a,b,anchor):
    d=len(v)+2
    nodes=[Q(2*i,d+2)-1 for i in range(1,d+2)]
    leaves=positive1([cheb(v,x) for x in nodes])
    leaves+=positive1([L-b*cheb(v,x,True) for x in nodes])
    # Compare at each c-endpoint separately. y=m^2=4u^2(1-u^2)
    # and (sqrt(2)-S(mu))/y = sqrt(2)/(4u^2(1+u)).
    P=cheb_coeff(v)
    even=[-Q(P[j],den) for j in range(2,d+1,2)]
    # Upper degree 4*(d//2-1)+3 or the degree of the anchor term.
    degree=4*max(len(even)-1,8 if anchor else 0)+3
    u0=Q('.70710678118654')
    check(2*u0*u0<1,"u domain")
    for c in (a,b):
        values=[]
        for i in range(1,degree+2):
            u=u0+(1-u0)*Q(i,degree+2)
            y=4*u*u*(1-u*u)
            P0=sum(z*y**j for j,z in enumerate(even))
            r=(Q('.04')+Q('.10')*y**3+Q('.30')*y**7) if anchor else Q('.001')
            values.append(R_LO-4*u*u*(1+u)*(c*P0+(R_HI-1-c)*r))
        leaves+=positive1(values)
    return leaves


@lru_cache(maxsize=None)
def cap_pieces(n):
    # Linear interpolation of optimal odd-sign correlation by filling the
    # descending levels of the average of n independent signs.
    levels=sorted([sum(z) for z in product([-1,1],repeat=n)],reverse=True)
    pts=[(-1,0)]
    for i,s in enumerate(levels,1):
        if i<len(levels) and s==levels[i]:
            continue
        pts.append((Q(2*i,len(levels))-1,Q(2*sum(levels[:i]),n*len(levels))))
    return list(zip(pts,pts[1:]))


def closure(v,a,b,n,alpha,lam,beta):
    # Evaluate B(m),B(m-x),B(m+x) at interior points. For either c
    # use a scaled polynomial identity with no recursive divided differences.
    coeffs=cheb_coeff(v)
    d=len(v)+2
    degree=2*d-2
    H=degree+2
    leaves=0
    coef=[]
    for c in (a,b):
        u=c/L
        k=beta*(2+c)**2
        coef.append(clear([4*k,-4*k*u,k*u*u,-2*lam,
                           lam-2*alpha,lam-2*(1-alpha)]))
    for (u,z),(w,y) in cap_pieces(n):
        R=H*H*lcm(u.denominator,z.denominator,w.denominator,y.denominator)
        mul=[t*R**(d-i) for i,t in enumerate(coeffs)]
        @lru_cache(maxsize=None)
        def f(k):
            t=0
            for c in reversed(mul):
                t=k*t+c
            return t
        norm=den*R**d
        tables=[[],[]]
        for i in range(1,H):
            m=u+(w-u)*Q(i,H)
            cap=z+(y-z)*Q(i,H)
            check((R*m).denominator==(R*cap/H).denominator==1,"grid")
            k=int(R*m)
            p=int(R*cap/H)
            check(p>0,"positive splitting cap")
            center=f(k)
            if i==1:
                check(Q(center,norm)==B(v,m),"two polynomial expansions")
            lines=[[],[]]
            for j in range(1,H):
                l=j*p
                hi,lo=f(k+l),f(k-l)
                delta,r1=divmod(hi-lo,l)
                curve,r2=divmod(2*center-hi-lo,l*l)
                check(r1==r2==0,"divisibility")
                Z=R*delta
                T=curve*R*R
                for line,(aa,bb,cc,dd,ee,hh) in zip(lines,coef):
                    line.append(aa*norm**2+bb*norm*Z+cc*Z**2+T*(dd*center+ee*hi+hh*lo))
            for tab,line in zip(tables,lines):
                tab.append(line)
        leaves+=sum(positive2(tab) for tab in tables)
    return leaves


@lru_cache(maxsize=None)
def base_functions(n):
    # Exhaust all truth tables directly, including the 65536 cases on 4 inputs.
    N=1<<n
    col=range(N)
    edges=[(j,j+2**i) for j in col for i in range(n) if ((j>>i)&1)==0]
    skipped={0,(1<<N)-1}
    for i in range(n):
        skipped.add(sum(((x>>i)&1)<<x for x in col))
    W=[[(-1)**((s&x).bit_count()) for x in col] for s in col]
    out=[]
    for mask in range(1<<N):
        if mask in skipped or any(((mask>>a)&1)>((mask>>b)&1) for a,b in edges):
            continue
        table=[(mask>>x)&1 for x in col]
        spectrum=[sum(t*w for t,w in zip(table,row)) for row in W]
        rows=[]
        for x in col:
            coeff=[0]*(n+1)
            for s in col:
                coeff[s.bit_count()] += spectrum[s]*W[s][x]
            check(sum(coeff)==N*table[x],"Walsh inverse")
            rows.append(tuple(coeff))
        out.append((Q(2*sum(table)-N,N),rows))
    check(len(out)+len(skipped)=={3:20,4:168}[n],"truth tables")
    return out


FINE=2**80


def posterior_range(coefs,l,h):
    # Polynomial sum a_j rho^j / 2^n, rho in [l,h]/FINE.
    # Expand about rho=(l+h)/(2*FINE), keep constant and bound others.
    n=len(coefs)-1
    scale=2*FINE
    norm=(2*scale)**n
    terms=[sum(comb(j,k)*coefs[j]*(l+h)**(j-k)*scale**(n-j)
               for j in range(k,n+1))*(h-l)**k for k in range(n+1)]
    d=sum(abs(z) for z in terms[1:])
    return (max(0,FINE*(terms[0]-d)//norm),
            min(FINE,-(-FINE*(terms[0]+d)//norm)))


def cost_floor(a,b):
    # t in [a,b]/FINE. H=2 sqrt(t(1-t)), G(t)=(sqrt(1+H)-1)
    # times [1+(2t-1)/(1+H*lambda(H))]. The denominator increases.
    check(0<=a<=b<=FINE,"posterior range")
    Hlo=2*isqrt(min(a*(FINE-a),b*(FINE-b)))
    Hhi=FINE if 2*a<=FINE<=2*b else min(FINE,2+2*isqrt(max(a*(FINE-a),b*(FINE-b))))
    z=isqrt((FINE+Hlo)*FINE)-FINE
    H=Hlo if 2*a<FINE else Hhi
    d=1000*FINE**3+H*(654*FINE**2-240*FINE*H+113*H**2)
    return z+z*(2*a-FINE)*1000*FINE**2//d


def base(v,a,b,n):
    N=2**n
    check(2<=n<=4,"size")
    known=[(B(v,m),rows) for m,rows in base_functions(n)]
    check(min(w for w,t in known)>0,"positive base values")
    def rho_floor(c):
        z=1-(c*(2+c))**2
        return isqrt(FINE**2*z.numerator//z.denominator)
    def good(l,h):
        s=isqrt(FINE**2-l*l)+1
        cost=isqrt((FINE+s)*FINE)+1-FINE
        table={}
        for w,rows in known:
            total=0
            for coefs in rows:
                if coefs not in table:
                    table[coefs]=cost_floor(*posterior_range(coefs,l,h))
                total+=table[coefs]
            if total*w.denominator<=cost*N*w.numerator:
                return False
        return True
    check(Q(0)<a<b<Q('.4'),"c domain")
    stack=[(rho_floor(b),rho_floor(a)+1,0)]
    count=0
    while stack:
        l,h,depth=stack.pop()
        if good(l,h):
            count+=1
            continue
        check(depth<32,"unresolved base interval")
        t=(l+h)//2
        stack.extend([(l,t,depth+1),(t,h,depth+1)])
    return count


def read(path):
    b=Path(path).read_bytes()
    print(Path(path).name,hashlib.sha256(b).hexdigest(),flush=True)
    return json.loads(b)


def certified_bands(main,anchor):
    stats=[0,0,0]
    for filename,is_anchor in [(main,False),(anchor,True)]:
        rows=read(filename)
        check(len(rows)==(1 if is_anchor else 13),"band count")
        lo=329802 if is_anchor else 155000
        for cell_id,m,h,v,*rest in rows:
            n=rest[0] if rest else 4
            check(n in [4,5] and len(rest)<=1 and lo==m<h,"coverage or active count")
            check(all(isinstance(j,int) for j in [m,h,*v]),"integer data")
            lo=h
            a,b=Q(m,10**6),Q(h,10**6)
            l0,h0,alpha,lam,beta,pmin,pmax=data[cell_id]
            check(l0<=a<b<=h0,"cell")
            check(4*pmin*(1-pmin)<=(a*(2+a))**2<(b*(2+b))**2<=4*pmax*(1-pmax),
                  "crossover range")
            check(Q(1,2)<=alpha<1 and lam>alpha and beta>0,"pair constants")
            check((1-alpha/lam)**2 > (b*(2+b)/L)**2*beta/lam,"R monotonicity")
            if is_anchor:
                check((a*(2+a))**2<1-Q(16,25)**2<(b*(2+b))**2,"anchor")
            tests=[univariate(v,a,b,is_anchor),closure(v,a,b,n,alpha,lam,beta),base(v,a,b,n-1)]
            stats=[s+t for s,t in zip(stats,tests)]
            print("verified",cell_id,m,h,*tests,flush=True)
        check(lo==(329803 if is_anchor else 330000),"end of domain")
    print("All profiles verified: univariate, closure and basis leaves",*stats)


if __name__=="__main__":
    base_dir=Path(__file__).resolve().parents[1]
    files=sys.argv[1:] or [base_dir/"profiles/bands.json",base_dir/"profiles/anchor.json"]
    certified_bands(*files)
