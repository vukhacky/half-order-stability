"""Independent integer-arithmetic check of the pointwise contact estimates.

Run python3 checks/point_again.py [path/to/params.json].
This verifier works directly with F' on [0,1], without a change
of variables, using midpoint integration on dyadic annuli.
"""
import json, sys, hashlib
from math import isqrt
from functools import lru_cache
from bisect import bisect_left, bisect_right
from pathlib import Path

S = 10**6 * 2**64
S3, S4 = S**3, S**4
N = 128


def ceil_ratio(x, y):
    return -((-x)//y)


@lru_cache(maxsize=65536)
def positive_Fprime_lower(y):
    # F' >= 0 and F'(y)^2 = ((1-y)^(-3/2)+(1+y)^(-3/2))/8.
    if not 0 <= y < S:
        raise ArithmeticError("derivative range")
    l, h = S-y, S+y
    q = S3//(l*(1+isqrt(S*l))) + S3//(h*(1+isqrt(S*h)))
    return isqrt(S*q//8)


def midpoint_area(a, b):
    # Returns a lower bound for the integral times S^2. F' is convex
    # and increasing on [0,1], so round midpoint down.
    if a>b:
        raise ArithmeticError("quadrature ordering")
    return (b-a)*positive_Fprime_lower((a+b)//2) if b>a else 0


grid = [S-(S//(2**k)) + j*(S//(N*2**(k+1)))
        for k in range(52) for j in range(N)]+[S-S//(2**52), S]
area = [0]
for left, right in zip(grid, grid[1:]):
    area.append(area[-1]+midpoint_area(left,right))


def integral_lower(a,b):
    i, j = bisect_left(grid,a), bisect_right(grid,b)-1
    if i>j:
        return midpoint_area(a,b)
    # Only complete cells are differenced. Contributions to the two
    # incomplete cells are computed separately, always from below.
    return midpoint_area(a, grid[i])+area[j]-area[i]+midpoint_area(grid[j],b)


@lru_cache(maxsize=65536)
def excess(a):
    return integral_lower(0,a)-S*a//2


def Q_lower(a,b,c,d):
    # x in [a,b], m in [c,d].
    if a>=0:
        if a==c:
            return positive_Fprime_lower(a)
        return integral_lower(min(a,c),max(a,c))//abs(a-c)
    if b>0:
        raise ArithmeticError("split at zero first")
    # For (1-t)m+t x take the absolute value nearest zero. Positive
    # and negative contributions above F'(0) are integrated separately.
    return S//2 + excess(c)//(c-a) + excess(-b)//(d-b)


@lru_cache(maxsize=65536)
def root(u):
    return isqrt(S*u)


def Jterm_upper(x,m):
    u, v = root(S+m), root(S+x)
    return ceil_ratio(S4,4*u*(u+v)**2)


def check_strip(row):
    m0,m1,B,C,alpha,eta=row
    if not (0 < m0 < m1 < 10**6 and B>0 and alpha>=0 and eta>=0):
        raise ArithmeticError(("strip",row))
    c,d=m0*(S//10**6),m1*(S//10**6)
    stack=[(-S,0,c,d,0),(0,S,c,d,0)]
    leaves,deep=0,0
    while stack:
        a,b,c,d,depth=stack.pop()
        Q=Q_lower(a,b,c,d)
        J=Jterm_upper(a,c)+Jterm_upper(-b,-d)
        M=max(b-c,d-a)
        if (2*B*Q+C*S-alpha*J)*S3 > eta*(M*J)**2:
            leaves+=1
            deep=max(depth,deep)
            continue
        if depth>=45:
            raise ArithmeticError(("undecided",row,a,b,c,d))
        if b-a>=d-c:
            h=(a+b)//2
            stack.extend([(a,h,c,d,depth+1),(h,b,c,d,depth+1)])
        else:
            h=(c+d)//2
            stack.extend([(a,b,c,h,depth+1),(a,b,h,d,depth+1)])
    return leaves,deep


def run(path):
    raw=Path(path).read_bytes()
    rows=json.loads(raw)
    if not all(isinstance(v,int) for row in rows for v in row):
        raise ArithmeticError("expected integer input")
    print("sha256",hashlib.sha256(raw).hexdigest(),flush=True)
    left=70000
    total=depth=0
    for i,row in enumerate(rows):
        if row[0]!=left:
            raise ArithmeticError(("coverage",row))
        leaves,deep=check_strip(row)
        left=row[1]
        total+=leaves
        depth=max(deep,depth)
        if (i+1)%20==0:
            print("Completed",i+1,"of",len(rows),"strips",flush=True)
    if left!=900000:
        raise ArithmeticError(("upper endpoint",left))
    print("Verified",len(rows),"strips,",total,"rectangles, max depth",depth)


if __name__=='__main__':
    run(sys.argv[1] if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/"contact/params.json")
