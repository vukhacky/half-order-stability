"""Exact level-one certificate. Only the standard Python library is used."""
import json
from math import factorial
from fractions import Fraction as Q
from pathlib import Path
from functools import lru_cache

ROWS = json.loads(Path(__file__).with_name("w1_data.json").read_text())
M = 10**6
S = 10**18
N = 512
X = 10
FREQUENCY_SCALE = 1000

def bound(m):
    """For signed mean with absolute value m, 0<=m<=1. Fractions stay exact."""
    p=1-m
    return min([p]+[(max(k*p,y+l*p)*Q(1,M))**2 for k,y,l,*rest in ROWS])


def upper_exp_negative(u):
    # u is a rational with u>=0
    term = Q(1)
    total = term
    for j in range(1,61):
        term = term*u/j
        total += term
    return 1/total


def ceil_ratio(x,y):
    return -((-x)//y)


# cos(t*i/N)=cos(64*v), v=ti/Q0. We take t in thousandths here.
Q0=FREQUENCY_SCALE*N*64
DEN=factorial(20)*Q0**20
POLY=[(-1)**j*(factorial(20)//factorial(2*j))*Q0**(20-2*j) for j in range(10)]


def cos_bounds(z):
    if not 0<=z<=Q0:
        raise ArithmeticError("argument")
    p=0
    v=z*z
    for a in reversed(POLY):
        p=p*v+a
    # The alternating degree-18 and degree-20 Taylor bounds at z/Q0.
    lo=(p*S)//DEN
    hi=ceil_ratio((p+v**10)*S,DEN)
    for j in range(6):
        mx=max(lo**2,hi**2)
        mn=0 if lo*hi<=0 else min(lo**2,hi**2)
        lo,hi=(2*mn)//S-S,ceil_ratio(2*mx,S)-S
    return lo,hi


@lru_cache(maxsize=None)
def cos_grid(t):
    return tuple(cos_bounds(t*i) for i in range(X*N+1))


def check_row(row):
    k,y,l,z,b,pairs=row
    if min(k,y,l,b)<=0:
        raise ArithmeticError("signs")
    expected=Q(z+b)
    curvature=2*b*FREQUENCY_SCALE**2
    for t,h in pairs:
        if t<=0 or t*M*100 > 174*k*FREQUENCY_SCALE:
            raise ArithmeticError("cap range")
        if h>0 or t*M*100>157*k*FREQUENCY_SCALE:
            expected+=abs(h)*upper_exp_negative(Q(t**2,2*FREQUENCY_SCALE**2))
        curvature+=abs(h)*t*t
    if not expected<y:
        raise ArithmeticError(("expectation",k,y,float(expected)))
    # Check x >= X for both lower bounds by quadratic monotonicity.
    if 2*b*X<M or z+b*X*X-sum(abs(h) for t,h in pairs)<max(0,M*X-l):
        raise ArithmeticError("tail")
    # Lower bounds for z+b*x^2+sum(h*cos(t*x))-max(0,M*x-l).
    heights=[S*(z*N*N+b*i*i-max(0,M*i-l*N)*N) for i in range(X*N+1)]
    for t,h in pairs:
        side=0 if h>0 else 1
        for i,box in enumerate(cos_grid(t)):
            heights[i]+=h*box[side]*N*N
    # Interpolate the two smooth inequalities separately. Error <= B/(8*N*N).
    remain=8*FREQUENCY_SCALE**2*min(heights)-S*curvature
    if remain<=0:
        raise ArithmeticError(("cosine polynomial",k))
    return Q(remain,8*FREQUENCY_SCALE**2*S*N*N)


def check():
    # |cos u|<=exp(-u^2/2) at u in [pi/2,1.74] follows by monotonicity.
    u=Q(174,100)
    h=sum((-1)**n*u**(2*n)/factorial(2*n) for n in range(8))
    e=sum((-1)**n*(u*u/2)**n/factorial(n) for n in range(12))
    if h+e<=0:
        raise ArithmeticError("1.74 endpoint")
    gap=min(check_row(row) for row in ROWS)
    print("Level-one certificate:",len(ROWS),"rows;",X*N,"subintervals each;", 
          "pointwise margins exceed",int(gap)/M,"in unscaled units")


if __name__=='__main__':
    check()
