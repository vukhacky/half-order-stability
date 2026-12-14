"""Second proof of all 15 trigonometric bounds by a Chebyshev recurrence.

With theta = t/(1000*N), let a be cos(theta) rounded within 2/S.
For i >= 0 round the recurrence R[i+1]=2*a*R[i]-R[i-1] down to
the grid 1/S, starting with 1,a. Then
 |R[i]-cos(i*theta)| <= (2*i*i + i*(i-1)/2)/S <= 3*i*i/S.
Indeed, |T_i'|<=i^2 on [-1,1]. A residual introduced at step j,
2<=j<=i, is amplified by U_{i-j}(a), of magnitude at most i-j+1.
T_i and U_i are the first and second kind Chebyshev polynomials.
"""
import json
from pathlib import Path
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial

N = 1024
S = 10**18
M = 10**6
END = 10*N


def require(cond):
    if not cond:
        raise ArithmeticError("level-one verification failed")


def cos_sum(x,j):
    return sum((-x*x)**k/factorial(2*k) for k in range(j+1))


def exp_minus(x,j):
    return sum((-x)**k/factorial(k) for k in range(j+1))


@lru_cache(None)
def recurrence(t):
    x = Q(t,1000*N)
    require(0 < x < 1)
    a = int(S*cos_sum(x,5))
    require(0 <= a <= S and S*cos_sum(x,6) <= a+2)
    v = [S, a]
    for i in range(2,END+1):
        v.append((2*a*v[-1])//S - v[-2])
    return v


def check(row):
    k,y,l,z,b,freq = row
    require(min(k,y,l,b)>0)
    require(20*b>=M and z+100*b-sum(abs(c) for t,c in freq)>max(0,10*M-l))
    mean = Q(z+b)
    curv = Q(2*b)
    X = [S*(z*N*N+b*j*j-max(0,M*j-l*N)*N) for j in range(END+1)]
    for t,c in freq:
        T = Q(t,1000)
        require(0<T*M<=Q('1.74')*k)
        if c>0 or T*M>Q('1.57')*k:
            mean += abs(c)*exp_minus(T*T/16,18)**8
        curv += abs(c)*T*T
        R = recurrence(t)
        for j,w in enumerate(R):
            X[j] += N*N*(c*w-abs(c)*3*j*j)
    require(mean<y and 8*min(X)>S*curv)
    return (Q(min(X),S)-curv/8)/(N*N*M)


if __name__ == '__main__':
    u = Q('1.74')
    require(cos_sum(u,9) + exp_minus(u*u/2,15) > 0)
    rows = json.loads((Path(__file__).resolve().parents[1]/'contact/w1_data.json').read_text())
    require(len(rows)==15)
    margin = min(check(row) for row in rows)
    print('Chebyshev recurrence: 15 rows x', END, 'intervals, gap at least',
          int(margin*10**12), '/ 10^12')
