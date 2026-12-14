#pragma once
#include "state.hpp"

// With n active signs and k=floor(n/2), x^2 <= 1/(3k+1) and nx^2 <= 1-m^2.
// The largest of the three posterior masses is at least q^(n-1).
inline bool impossible(const State& s,I r,I t) {
    Z x2=mul(s.xi.l,s.xi.l);
    if (!x2) return false;
    Z K=(S-x2)/(3*x2);
    Z N=min(2*K,(S-isqr(s.mi).l)/x2-1);
    if (N<7) return true;
    Z b=cut01(s.q.rng()).l, w=S;
    for (;N;N/=2) {
        if (N%2) w=mul(w,b);
        b=mul(b,b);
    }
    I a=isqr(r),c=isqr(t);
    return max({(one-a).h,(a*c).h,(a*(one-c)).h})<w;
}
