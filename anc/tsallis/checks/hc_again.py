"""Second rational check for the 390 large-coordinate estimates.

The power bound uses an exponential series. Monotonicity of Psi''
on [0,1) follows from the formula in the paper. All comparisons are exact.
"""
from fractions import Fraction as R
from math import isqrt, factorial

S = 10**15
D = R(29957, 10000)


def root(x):
    lo = R(isqrt(x.numerator*S*S // x.denominator), S)
    return lo, lo + R(1, S)


def K(t, lower):
    return t*(1/root(1-t)[int(lower)] - 1/root(1+t)[int(not lower)])


def A(t, lower):
    return (1+t*t)*(1/root(1-t)[int(lower)]**3 + 1/root(1+t)[int(lower)]**3)/4


def B_upper(l, r):
    return 2*(root(1+l)[1] + root(1-l)[1] - root(R(2))[0]) + K(r, False)


def pow_up(v):
    return 1/sum((D*v)**j/factorial(j) for j in range(32))


if __name__ == '__main__':
    if sum(D**j/factorial(j) for j in range(30)) + D**30/factorial(30)/(1-D/31) >= 20:
        raise ArithmeticError("log(20) lower bound")
    margin = R(1)
    for k in range(250,640):
        l, h = R(k,1000), R(k+1,1000)
        r = h*h
        gap = (K(l,True) - A(h,False)*pow_up((1-r)/(1+r))
               - max(0,B_upper(l,h)-A(l,True))*pow_up(2*(1-r)/(1+2*r)))
        if gap <= R(18,1000):
            raise ArithmeticError(("large-coordinate inequality", k))
        margin = min(gap, margin)
    print('390 intervals verified, margin at least', int(margin*S), '/', S)
