"""Independent verification of the 105 energy inequalities.
Use exact rational samples and the Bernstein coefficients on an interval.
Does not import the original energy verifier or its polynomial algebra.
"""
import json
from fractions import Fraction as Q
from math import comb
from pathlib import Path

def require(ok):
    if not ok: raise ArithmeticError('energy certificate failed')

cap=Q(16,25)**2
umin=Q(9403124,10**7)
def weight(l,rows):
    p=1-l
    return min([p]+[(max(k*p,y+j*p)/10**6)**2 for k,y,j,*_ in rows])

def barrier(m,s):
    return m*m/1000 + (39*m**2+100*m**8+300*m**16)*(s/cap)**2/1000

def coeffs(f,n):
    # Compute samples at u=umin+(1-umin) j/n. Expand the Newton series
    # in the monomials of t=(u-umin)/(1-umin) and change to Bernstein.
    v=[f(umin+(1-umin)*j/n) for j in range(n+1)]
    mono=[Q(0)]*(n+1)
    basis=[Q(1)]
    for k in range(n+1):
        for j,g in enumerate(basis): mono[j]+=v[0]*g
        v=[b-a for a,b in zip(v,v[1:])]
        basis=[(n*y-k*x)/(k+1) for x,y in zip(basis+[Q(0)],[Q(0)]+basis)]
    return [sum(mono[i]*comb(k,i)/comb(n,i) for i in range(k+1)) for k in range(n+1)]

if __name__=='__main__':
    folder=Path(__file__).resolve().parents[1]/'contact'
    table=json.loads((folder/'w1_data.json').read_text())
    strips=json.loads((folder/'params.json').read_text())
    require(2*umin**2>1 and (2*umin**2-1)**2 < 1-cap)
    last=Q(7,100)
    margin=Q(1)
    for x,y,bi,ci,ai,ei in strips:
        l,h=Q(x,10**6),Q(y,10**6)
        b,c,alpha,eta=(Q(t,10**7) for t in (bi,ci,ai,ei))
        require(l==last<h<=Q(9,10) and b>0 and b*b+2*c>=0 and 0<alpha<4 and eta>=0)
        last=h
        w=weight(l,table)
        require(0<=w<=1-l*l)
        def test(u):
            R=2*u*u-1
            s=1-R*R
            G=barrier(l,s)
            H=barrier(h,s)
            penalty=(b*b+c)*w+s*(b*b/2+c)*(1-l*l-w)
            return (R*(alpha*(1-G)+4*(G-h*h/1000)+eta*(1-u)*(1-H)**2-
                       4*u*u*(1+u)*penalty)-u*(1+u)*(1-G))
        m=min(coeffs(test,19))
        require(m>0)
        margin=min(margin,m)
    require(last==Q(9,10) and len(strips)==105)
    print('Bernstein energy certificate:',len(strips),'rows, minimum coefficient >',
           (margin*10**10).__floor__(),'/ 10000000000')
