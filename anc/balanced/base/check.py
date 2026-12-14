"""All four models. Polynomial, Boolean, and auxiliary stopping tests."""
from math import comb, isqrt, lcm
from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

if not __debug__:raise RuntimeError("Assertions are required")

# tag, p endpoints in trillionths, 4096 lambda
bands=[('up513',2*10**9,5*10**9,11),('up1210',5*10**9,125*10**8,6),
       ('up25b',125*10**8,25*10**9,4),('up50b',25*10**9,50*10**9,4)]
# The two-moment parameters and coefficients of H(m) in ascending order.
heights=[
 [30,77,93,848,340,87,137,9077700,617921,-8436658,-839817,323190,210232,-1537384,49744,759008,-38080,-185856],
 [30,75,95,880,340,136,212,8937240,679688,-8636806,-925952,974086,136104,-2055800,234704,1065696,-124544,-284416],
 [30,73,100,920,340,211,292,8726326,689960,-8889410,-1016884,1690604,-36356,-2499872,712720,1407168,-349440,-434816],
 [35,71,100,960,300,291,397,8551051,957152,-8632537,-1035792,1151118,-372224,-1619616,746672,771552,-295808,-221568]]
scale=10**12
unit=2**48

def load(i):
    tag,l,h,t=bands[i]
    block=[list(map(int,line.split())) for line in Path('models',tag+'.txt').read_text().splitlines()]
    assert len(block)==23
    assert all(len(r)==10 and sum(r[1:])==0 and all(abs(t)<2**62 for t in r) for r in block)
    assert all(not any(r[1:]) for r in block[8:])
    assert block[0]==[-10**9]+[0]*9
    assert all(sum(t[0]*s**i for i,t in enumerate(block))==0 for s in (-1,1))
    return [[Q(t,10**9) for t in row] for row in block]

def at(m,v):
    return sum(x*m**i for i,x in enumerate(v))

def seven(exe,i,model):
    tag,l,h,t=bands[i]
    rows=[f"{l} {h} {t}"]
    for j in range(129):
        m=Q(j-64,64)
        beta=at(m,[r[0] for r in model])
        w=[at(m,[sum(r[1:k+2]) for r in model[:8]]) for k in range(8)]
        row=[]
        for x in [beta]+w:
            a,b=divmod((x*unit)//1,unit)
            assert -(1<<24)<=a<1<<24
            row.extend((str(a),str(b)))
        rows.append(' '.join(row))
    r=subprocess.run([exe],input='\n'.join(rows)+'\n',text=True,stdout=subprocess.PIPE,check=True)
    assert r.stdout.startswith("n=7 filters 44315 outside 34 checked 44278 ")
    print(tag,r.stdout.strip(),flush=True)

# Sparse polynomial in (m,v), with exact rational coefficients.
class P(dict):
    def __init__(self,x):
        super().__init__(x if isinstance(x,dict) else {(0,0):Q(x)})
    def __add__(self,b):
        r=P(self)
        for ij,x in P(b).items():r[ij]=r.get(ij,0)+x
        return r
    __radd__=__add__
    def __mul__(self,b):
        r=P({})
        for (i,j),x in self.items():
            for (k,l),y in P(b).items():
                r[i+k,j+l]=r.get((i+k,j+l),0)+x*y
        return r
    __rmul__=__mul__
    def __neg__(self):return self*(-1)
    def __sub__(self,b):return self+-b
    def __rsub__(self,b):return -self+b
    def __pow__(self,n):
        r=P(1)
        for _ in range(n):r=r*self
        return r
m=P({(1,0):Q(1)})
v=P({(0,1):Q(1)})

def basis(n,a,b):
    # Bernstein coordinate i of the j-th power of a+(b-a)t.
    return [[sum(Q(comb(i,k)*comb(n-i,j-k),comb(n,j))*a**(j-k)*b**k
                 for k in range(max(0,j+i-n),min(i,j)+1)) for j in range(n+1)] for i in range(n+1)]

def positive(poly,a,b,c=0,d=1):
    n=max(i for i,j in poly)
    k=max(j for i,j in poly)
    A=basis(n,a,b)
    B=basis(k,c,d)
    def ints(t):
        den=lcm(*(x.denominator for row in t for x in row))
        return [[int(x*den) for x in row] for row in t]
    T=ints([[poly.get((i,j),Q(0)) for j in range(k+1)] for i in range(n+1)])
    def mat(A,B):
        return [[sum(x*y for x,y in zip(r,s,strict=True)) for s in B] for r in A]
    root=mat(mat(ints(A),list(zip(*T))),ints(B))
    def split(z):
        # de Casteljau at 1/2. Common omitted factor 2^(-degree).
        a,b=[],[]
        while z:
            a.append(z[0]<<(len(z)-1))
            b.append(z[-1]<<(len(z)-1))
            z=[x+y for x,y in zip(z,z[1:])]
        return a,b[::-1]
    def walk(t,dep):
        if min(map(min,t))>0:return 1
        assert dep<50 and min(t[i][j] for i in (0,-1) for j in (0,-1))>0
        if len(t)>1:t=list(zip(*t))
        u,w=zip(*(split(row) for row in t))
        return walk(u,dep+1)+walk(w,dep+1)
    return walk(root,0)

def kappa(p,lower):
    T=10**23
    def sq(x):
        return Q(isqrt((T*T*x)//1)+int(lower),T)
    return 2/(sq(p)+sq(1-p)-1)

def polynomial(i,model):
    tag,l,h,t=bands[i]
    pl,ph=Q(l,scale),Q(h,scale)
    k0,k1=kappa(ph,True),kappa(pl,False)
    left,right=Q(-83,100),Q(-127,200)
    pars=heights[i]
    b,ell=Q(pars[0],100),Q(pars[4],100)
    H=at(m,[Q(x,10**7) for x in pars[7:]])
    assert len(pars)==18 and 0<b<=Q(1,2) and ell>0
    assert 0<pars[5]<pars[6]
    assert 4/k1>=Q(pars[5],1000) and 4/k0<=Q(pars[6],1000)
    assert 0<pars[1]<100 and pars[2]>0 and pars[3]>0
    assert all(sum(r*s**j for j,r in enumerate(pars[7:]))==0 for s in [-1,1])
    beta=at(m,[r[0] for r in model])
    rad=sum(m**i*at(v,[j*(2-j)*x for j,x in enumerate(r[1:],1)]) for i,r in enumerate(model[:8]))
    cnt=[positive(rad+k0,left,1),positive(H,left,right)]
    N=1-b**3/4
    for r,c,den,top in [(v,1-b*b,4*b*N*v,4*b*N-3*(1-v)),
                        (1-v*v,b,N*(1+v)*v*v,v*v+b**3*(1+v)*Q(1,4))]:
        W=sum(m**i*at(r,[sum(row[1:j+2]) for j in range(8)]) for i,row in enumerate(model[:8]))
        for k in k0,k1:
            transfer=(k+W)*H*den+beta*(k*den-ell*m*(top-Q(1,2)*den))
            cnt.append(positive(transfer,left,right,c,1))
    print(tag,"Bernstein leaves (curvature, height, four transfers)",cnt,flush=True)

def compile_file(src,out):
    subprocess.run(['g++','--param=ggc-min-expand=4','--param=ggc-min-heapsize=1024','-std=c++20','-O2','-ffp-contract=off','-fno-fast-math',
                    '-fsanitize=undefined','-fno-sanitize-recover=all',src,'-o',out],check=True)

def main():
    assert [s.split() for s in Path("models/bands.txt").read_text().splitlines()]==[list(map(str,r)) for r in bands]
    with TemporaryDirectory() as t:
        gates,rec=Path(t)/'gates',Path(t)/'rec'
        compile_file('base/seven.cpp',gates)
        compile_file('base/stop.cpp',rec)
        for i,(tag,l,h,num) in enumerate(bands):
            model=load(i)
            polynomial(i,model)
            cmd=' '.join(map(str,[l,h]+heights[i]))+'\n'
            r=subprocess.run([rec],input=cmd,text=True,stdout=subprocess.PIPE,check=True)
            assert r.stdout.startswith('contrast ')
            print(tag,r.stdout.strip(),flush=True)
            seven(gates,i,model)
    print('Base complete')

if __name__=='__main__':main()
