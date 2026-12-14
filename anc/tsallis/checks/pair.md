# Independent check of the two-point estimate

This note verifies the precise instance of Javanmard, Mirrokni, and Woodruff, [arXiv:2612.11578v1](https://arxiv.org/pdf/2612.11578v1), Lemma 4.15(2)(S1), needed in the profile proof. The definitions and parameter rows agree with (44)–(47) and Table 2, cells 2–5. The three coordinate changes follow Appendix E.2 of Javanmard, Mirrokni and Woodruff. Here G denotes the kernel called G_mid in the present paper. We supply a separate integer interval implementation and evaluate the third region directly.

Write $L=0.654$, $U=-0.240$, $V=0.113$, $\lambda(h)=L+Uh+Vh^2$, $g_0=2L$. For $h=2\sqrt{x(1-x)}$ put
$$
G(x)=(\sqrt{x}+\sqrt{1-x}-1)\left(1+\frac{2x-1}{1+h\lambda(h)}\right).
$$
Let $0\le x<y\le1$, $z=y-x$, $s^2=4p(1-p)$ and
$$
D=\frac{G(x+pz)+G(y-pz)-G(x)-G(y)}{2},\quad
S=\alpha G(y)+(1-\alpha)G(x),\quad W=z-\frac{G(y)-G(x)}{g_0}.
$$
Then
$$
D>0,\qquad E:=D(S+\Lambda D)-\beta s^2 W^2>0
$$
on every row of the following table. Here $\beta$ is denoted by $\mu$ in JMW. The crossover probability $p$ is denoted by $d$ there. The interval in the last column is the entire region checked.

| Cell | $\alpha$ | $\Lambda$ | $\beta$ | $4096p$ |
|---|---|---|---|---|
| 2 | .634 | 1.248 | .20755 | $[117,209]$ |
| 3 | .609 | 1.227 | .20877 | $[208,391]$ |
| 4 | .577 | 1.226 | .20991 | $[390,592]$ |
| 5 | .559 | 1.207 | .21050 | $[591,759]$ |

## Stable identities at the two corners

For $0\le t<1$ let $q=\sqrt{1-t^2}$, $a=1-t/(1+q)$, $h=2tq$ and $\eta=(1+h\lambda(h))^{-1}$. Direct substitution yields
$$
G(t^2)=2t^2a(t+q\lambda(h))\eta=g_0t^2-t^3M(t),\qquad
G(1-t^2)=tR(t),
$$
where
$$
M(t)=2\eta\left(
\frac{Lt+t+q\lambda(h)}{1+q}
-2q^2(U+Vh)+g_0q\lambda(h)-1
\right),
\qquad R(t)=2a q(q+t\lambda(h))\eta.
$$
For instance, the expansion of $M$ uses $(L-q\lambda(h))/t=Lt/(1+q)-2q^2(U+Vh)$.

The first two charts use $u\in[0,1]$, $v\in[0,13/16]$. Put $\omega=1-u^2$, $w=\sqrt{u^2+p\omega}$, $r=\sqrt{1-p\omega}$. For a function $A(b)$ write
$$
\mathcal Z(A)=\frac{A[u^2,w^2,1]+A[u^2,r^2,1]}8,
\qquad \mathcal F(A)=A[u^2,1],
$$
using first and second divided differences. The interpolation remainder at each of $w^2,r^2$ gives
$$
\frac{A(w^2)+A(r^2)-A(u^2)-A(1)}2=-s^2\omega^2\mathcal Z(A).
$$

**Left chart.** Put $x=v^2u^2$, $y=v^2$, $\phi(b)=b^{3/2}M(v\sqrt b)$, $Z=\mathcal Z(\phi)$, $F_1=\mathcal F(\phi)$ and
$$
\Sigma=\alpha(g_0-v\phi(1))+(1-\alpha)(g_0u^2-v\phi(u^2)).
$$
Then $D=s^2v^3\omega^2 Z$, $S=v^2\Sigma$, $W=v^3\omega F_1/g_0$. Consequently
$$
E=s^2v^5\omega^2 \left[Z(\Sigma+\Lambda s^2v\omega^2 Z)-\beta v(F_1/g_0)^2\right].
$$

**Right chart.** Put $x=1-v^2$, $y=1-v^2u^2$, $\chi(b)=\sqrt b\,R(v\sqrt b)$, $Z=-\mathcal Z(\chi)$, $F_2=\mathcal F(\chi)$ and $\Sigma=\alpha\chi(u^2)+(1-\alpha)\chi(1)$. Then $D=s^2v\omega^2 Z$, $S=v\Sigma$, $W=v\omega(v+F_2/g_0)$ and
$$
E=s^2v^2\omega^2\left[Z(\Sigma+\Lambda s^2\omega^2 Z)-\beta(v+F_2/g_0)^2\right].
$$

On each chart the checker proves $Z>0$ and positivity of the bracket. The factor removed is strictly positive when $x<y$. The divided differences at coincident arguments are evaluated by continuity. For $\sqrt b$ with nodes $b_i$ and roots $r_i$ they are $1/(r_i+r_j)$ and $-1/\prod_{i<j}(r_i+r_j)$. For $\sqrt{1-v^2 b}$ with values $q_i$, use $-v^2/(q_i+q_j)$ and $-q[0,1]q[1,2]/(q_0+q_2)$, with indices indicating nodes. Product and reciprocal rules give all remaining divided differences. All resulting denominators are positive, including when $u=0$ or $u=1$.

**Cross chart.** Put $x=u^2$, $y=1-v^2$ with $0\le u,v\le19/32$. Here $z\ge1-2(19/32)^2>0$, and the program evaluates $D$ and $E$ directly using the corner identities. The charts cover all pairs because $(13/16)^2+(19/32)^2>1$. Indeed a pair outside the first two charts must have $y>(13/16)^2$ and $x<1-(13/16)^2$.

## Interval proof

Each scalar interval uses signed integers with common denominator $2^{36}$. Endpoint operations round outwards, and an integer square root is checked against the two surrounding squares. The signed endpoints are restricted to magnitude $2^{61}$. Products use signed 128-bit integers. Overly wide bounds, nonpositive reciprocal denominators and invalid square-root arguments force subdivision. No floating-point approximation enters a decision.

The program encloses each target $P$, its value at the box midpoint $x_0$, and all three first partial derivatives by forward differentiation of the formulas above. If $r_i$ are the coordinate radii and $J_i$ the enclosures of the partial derivatives, a lower bound is
$$
\max\{\inf P(\text{box}),\ \inf P(x_0)-\textstyle\sum_i r_i\sup_{t\in J_i}|t|\}.
$$
The second bound follows by integration along straight segments. A leaf is accepted only if this bound is positive for both targets. Otherwise the program bisects a coordinate and requires both children to pass. An unresolved box terminates the run with a failure.

Compile the supplied C++20 source using a compiler with signed 128-bit integer support.

~~~sh
g++ -O3 -std=c++20 verify_pair.cpp -o check
./check
~~~

The recorded run in `../logs/pair.log` uses 172816 terminal boxes over the twelve starting regions, with maximum subdivision depth 19. The last two columns of each row are positive lower bounds for the chart targets in units of $2^{-36}$, rounded down. The computation verifies the pair inequality itself. The higher-dimensional reduction and the profile inequalities are handled separately.
