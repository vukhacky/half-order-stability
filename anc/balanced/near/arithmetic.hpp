#pragma once
#include <cstdint>
#include <algorithm>
#include <array>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using I=int64_t;
using Big=__int128_t;
using Three=array<I,3>;
using Four=array<I,4>;
constexpr I D=I(1)<<46;       // denominator of all dyadic evaluations
constexpr I H=120;            // denominator for scaled grid coordinates

inline void must(bool test, const char *msg="invalid arithmetic or input") {
    if (!test) throw runtime_error(msg);
}
inline I small(Big a) {
    must(a<=numeric_limits<I>::max() && a>=numeric_limits<I>::min());
    return I(a);
}
inline I below(Big a,I b=D) {
    must(b>0);
    return small(a/b-(a%b<0));
}
inline I above(Big a,I b=D) {
    must(b>0);
    return small(a/b+(a%b>0));
}
inline I timesLo(I a,I b){return below(Big(a)*b);}
inline I timesHi(I a,I b){return above(Big(a)*b);}
inline I fracLo(I a,I b){return below(Big(a)*D,b);}
inline I fracHi(I a,I b){return above(Big(a)*D,b);}

inline I isqrt(Big n) {
    must(n>=0 && n<(Big(1)<<120));
    if(!n) return 0;
    auto hi=static_cast<uint64_t>(n>>64);
    int bits=hi?128-__builtin_clzll(hi):64-__builtin_clzll(static_cast<uint64_t>(n));
    I t=I(1)<<((bits+1)/2);
    while(Big(t)*t>n) t=(t+I(n/t))/2;
    must(Big(t)*t<=n && Big(t+1)*(t+1)>n,"integer root");
    return t;
}
inline I sqLo(I a){return isqrt(Big(D)*a);}
inline I sqHi(I a){I t=sqLo(a);return t+(Big(t)*t<Big(a)*D);}

// Dyadic arguments, lower and upper square roots of 1-t^2.
inline I betaLo(I t){return sqLo(D-timesHi(t,t));}
inline I betaHi(I t){return sqHi(D-timesLo(t,t));}
inline I propose(I a,I x) {
    must(x>=0);
    if(a<=0) return 0;
    return fracLo(a,isqrt(Big(a)*a+Big(x)*x));
}

const I Zhi=fracHi(4473,100000), Zlo=fracLo(4473,100000);
const I Pu=timesHi(Zhi,Zhi), Ql=D-Pu;
const I Cu=fracHi(D,D+sqLo(Ql));
const I M2u=fracHi(2*D,timesLo(D+Ql,D-timesHi(Zhi,Cu)));
const I Vl=D/2-timesHi(Zhi,Cu), E1u=fracHi(Pu,D+Ql);
const I C1u=fracHi(500251,1000000), M1u=fracHi(102392,100000);
const I rootTwo=sqLo(2*D);

struct Fee {
    I c;
    explicit Fee(I z): c(D-above(3*z,2)) {
        must(c>0);
    }
    I operator()(I t) const {
        must(0<=t && t<=D);
        return min(above(t,2),above(Big(t)*t,c+t));
    }
};
const Fee fee(Zhi),doubleFee(timesHi(Zhi,sqHi(2*D)));

// Convex feasibility on a whole polytope. Each negative left margin
// against a negative right margin yields a necessary pairwise comparison.
inline bool mixture(const I* a,const I* b,size_t count) {
    for(size_t i=0;i<count;++i) if(a[i]<0 && b[i]<0) return false;
    for(size_t i=0;i<count;++i) if(a[i]<0)
        for(size_t j=0;j<count;++j) if(b[j]<0)
            if(Big(a[i])*b[j]>Big(b[i])*a[j]) return false;
    return true;
}
