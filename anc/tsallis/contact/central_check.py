"""Reproduce the small-bias contact and large-influence estimates.
All comparisons are strict and use Python integer or rational arithmetic.
Run python3 central_check.py. No third-party dependencies.
"""
from math import isqrt
from fractions import Fraction as Q
from functools import lru_cache

S = 100 * 2**60
N = 32
D = N**4
S3 = S**3
nodes = [(2 * D - j**4 - (j-1)**4, j**4 - (j-1)**4) for j in range(1,N+1)]
# nodes store interval midpoint times 2D and interval length times D.
if sum(w for t,w in nodes)!=D:
    raise ArithmeticError("incorrect quadrature normalization")


def ceil_ratio(x,y):
    return -((-x)//y)


@lru_cache(maxsize=30000)
def sqrt_lower(x):
    return isqrt(S*x)


def psi_second_lower(y):
    l, h = S-y, S+y
    return (S3//(l*(1+isqrt(S*l))) + S3//(h*(1+isqrt(S*h)))) // 2


def F_sec_lower(a,b,c,d):
    # a<=x<=b, c<=m<=d in fixed-point units. Composite midpoint rule
    # for int_0^1 sqrt(psi''((1-t)m+t*x)) dt. The integrand is convex.
    total = 0
    for t,w in nodes:
        y = max(0, (2*D-t)*c+t*a, -((2*D-t)*d+t*b))//(2*D)
        total += w*isqrt(S*psi_second_lower(y))
    return total//D


def Jterm_upper(c,a):
    u = sqrt_lower(S+c)
    v = sqrt_lower(S+a)
    return ceil_ratio(S**4, u*(u+v)**2)


def point_certificate():
    stack = [(-S,S,0,7*S//100,0)]
    count, depthmax = 0, 0
    while stack:
        a,b,c,d,depth = stack.pop()
        f = F_sec_lower(a,b,c,d)
        j = Jterm_upper(c,a)+Jterm_upper(-d,-b)
        t = max(b-c,d-a)
        if (2400*f-720*S-3344*j)*S3 > 750*(t*j)**2:
            count += 1
            depthmax = max(depthmax,depth)
            continue
        if depth >= 30:
            raise ArithmeticError(("point", a,b,c,d))
        if b-a > d-c:
            z = (a+b)//2
            stack.extend([(a,z,c,d,depth+1),(z,b,c,d,depth+1)])
        else:
            z = (c+d)//2
            stack.extend([(a,b,c,z,depth+1),(a,b,z,d,depth+1)])
    print("Bregman inequality: verified", count, "boxes; maximum depth",depthmax)


def lower_sqrt(x):
    return Q(isqrt(x.numerator*S**2//x.denominator),S)


def upper_sqrt(x):
    return lower_sqrt(x)+Q(1,S)


def K_low(x):
    return x*(1/upper_sqrt(1-x)-1/lower_sqrt(1+x))


def K_up(x):
    return x*(1/lower_sqrt(1-x)-1/upper_sqrt(1+x))


def HC_up(q):
    # 20^(-q) <= (floor(10^6*20^(-floor(512*q)/512))+1)/10^6
    k = int(q*512)
    left, right, target = 0, 10**6, (10**6)**512
    factor = 20**k
    while right-left > 1:
        mid = (left+right)//2
        if mid**512*factor > target:
            right = mid
        else:
            left = mid
    return Q(right,10**6)


def large_influence_certificate():
    worst = Q(1)
    for i in range(250,640):
        l, h = Q(i,1000), Q(i+1,1000)
        r = h*h
        # K and psi increase for nonnegative arguments.
        Aplus = (1+r)*(1/lower_sqrt(1-h)**3+1/lower_sqrt(1+l)**3)/4
        Aminus = (1+l*l)*(1/upper_sqrt(1-l)**3+1/upper_sqrt(1+h)**3)/4
        Bplus = 2*(upper_sqrt(1+l)+upper_sqrt(1-l)-lower_sqrt(Q(2)))+K_up(h)
        margin = K_low(l) - Aplus*HC_up((1-r)/(1+r)) \
                 - max(0,Bplus-Aminus)*HC_up((2-2*r)/(1+2*r))
        if margin <= Q(18,1000):
            raise ArithmeticError(("HC",i))
        worst = min(worst,margin)
    print("Large influence: verified 390 intervals; margin above", int(worst*10**6),"/ 10^6")


def contact_coefficient():
    w0=Q(94,100)
    if (2*w0*w0-1)**2 >= 1-Q(64,100)**2:
        raise ArithmeticError("range")
    for w in [w0,Q(1)]:
        f=1-Q(7,100)**2/1000
        gap=f*(Q(3344,1000)+3*f*(1-w)-w*(1+w)/(2*w*w-1))-Q(666,1000)*w*w*(1+w)
        if gap<=0:
            raise ArithmeticError("endpoint")
    print("Contact coefficient: verified both endpoints, with relative bias correction")


if __name__=='__main__':
    contact_coefficient()
    large_influence_certificate()
    point_certificate()
