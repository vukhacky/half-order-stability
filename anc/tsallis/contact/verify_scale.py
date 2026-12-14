"""Confirm the coding of the energy lower polynomial in verify_contact.py.
Every input is interpreted over the rationals. One polynomial has degree at
most 19. Twenty distinct evaluation points determine it exactly. In addition
check positivity by direct binomial expansion in the projective variable.
Uses only the energy() output from the main verifier.
"""
from fractions import Fraction as F
from pathlib import Path
import json
from math import comb
import verify_contact as vc

M=10**6
S=10**7
den=1000*M**16*256**2
scale=2*S*S*M**4*den**2
def read(x):return json.loads(Path(__file__).with_name(x).read_text())
raw=read('params.json')
rows=read('w1_data.json')

def A(m):
    p=1-m
    return min([p]+[max(k*p,y+l*p)**2/M**2 for k,y,l,*_ in rows])
def q(m,s):
    return m**2/1000+(F(39,1000)*m**2+F(1,10)*m**8+F(3,10)*m**16)*(s/F(256,625))**2
def lower(u,row):
    lo,hi,b,c,alpha,eta=(F(x, M if j<2 else S) for j,x in enumerate(row))
    U=2*u*u-1
    s=1-U*U
    ql,qh=q(lo,s),q(hi,s)
    pen1=b*b+c
    pen2=b*b/2+c
    spectral=s*pen1*A(lo)+s*s*pen2*(1-lo*lo-A(lo))
    return U*(alpha+(4-alpha)*ql-4*hi**2/1000+eta*(1-u)*(1-qh)**2-spectral/(1-u))-u*(1+u)*(1-ql)
def compare(p,row):
    assert len(p)-1<=19 or all(x==0 for x in p[20:])
    for j in range(20):
        u=F(1000-j,1010)
        assert sum(x*u**k for k,x in enumerate(p))==scale*lower(u,row)
def certify(p):
    k=len(p)-1
    r=F(9403124,10**7)
    for t in range(k+1):
        v=sum(c*sum(comb(j,l)*r**(j-l)*comb(k-j,t-l) for l in range(max(0,t-k+j),min(j,t)+1)) for j,c in enumerate(p))
        assert v>0
if __name__=='__main__':
    for row in raw:
        p=vc.energy(row,row[0],row[1])
        compare(p,row)
        certify(p)
    print('All',len(raw),'polynomials match their rational formulas and pass independent coefficient tests.')
