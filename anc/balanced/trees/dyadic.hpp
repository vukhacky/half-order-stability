#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <optional>
#include <stdexcept>
#include <vector>

using namespace std;
using Z = __int128_t;
using Int = int64_t;
constexpr int F = BITS;
static_assert(F==49 && sizeof(Z)==16 && (-3>>1)==-2);
constexpr Z S=Z(1)<<F, MAX=Z(1)<<77;
struct Retry {};
void require(bool good) { if (!good) throw runtime_error("invalid tree input or arithmetic invariant"); }
inline Z mag(Z a) { return a<0 ? -a : a; }
inline double realv(Z a) { return double(a)/double(S); }
// A float may suggest a multiplier. The chosen dyadic is always used exactly.
inline Z guess(double a) {
    if (!(abs(a)<1.e8)) throw Retry{};
    return Z(a*double(S));
}

// floor(a*b/S).  Fallback splits a into a signed integer and nonnegative remainder.
[[gnu::noinline]] Z split_product(Z a,Z b) {
    if (mag(a)>=MAX || mag(b)>=MAX) throw Retry{};
    Z q=a>>F, r=a-q*S;
    return q*b+((r*b)>>F);
}
// Called only if both operands are representable in signed 64 bits.
inline Z narrow(Int a,Int b) { return (Z(a)*b)>>F; }
inline Z mul(Z a,Z b) {
    if (a!=Int(a) || b!=Int(b)) return split_product(a,b);
    return narrow(a,b);
}
inline Z div0(Z a,Z b) {
    if (b<=0 || mag(a)>=MAX) throw Retry{};
    Z q=a*S/b;
    if (mag(q)>=MAX) throw Retry{};
    return q;
}
inline Z down(Z a,Z b) {
    Z q=div0(a,b);
    // The product q*b is within b of a*S.
    return q-(q*b>a*S);
}
inline Z ilow(Z a) {
    if (a<0 || a>4*S) throw Retry{};
    double v=sqrt(double(a*S));
    if (!(v>=0 && v<=3*double(S))) throw Retry{};
    Z t=Z(v);
    while (t*t>a*S) --t;
    while ((t+1)*(t+1)<=a*S) ++t;
    return t;
}

struct I {
    Z l,h;
    I():l(0),h(0) {}
    I(Z a,Z b):l(a),h(b) {
        if (a>b || a<=-MAX || b>=MAX) throw Retry{};
    }
};
constexpr int kRadius=9;
inline I pin(Z x) { return {x,x}; }
const I one=pin(S),two=pin(2*S),zero=pin(0);
inline I rat(Int a,Int b=1) { return {down(a,b),-down(-Z(a),b)}; }
inline I operator+(I a,I b) { return {a.l+b.l,a.h+b.h}; }
inline I operator-(I a,I b) { return {a.l-b.h,a.h-b.l}; }
inline I operator*(I a,I b) {
    if (min(a.l,b.l)>=0) return {mul(a.l,b.l),-mul(-a.h,b.h)};
    Z u=mul(a.l,b.l),v=mul(a.l,b.h),w=mul(a.h,b.l),z=mul(a.h,b.h);
    return {min({u,v,w,z}),max({u,v,w,z})+1};
}
inline I operator/(I a,I b) {
    if (b.l<=0) throw Retry{};
    return {down(a.l,a.l<0?b.l:b.h),-down(-a.h,a.h>0?b.l:b.h)};
}
inline Z cen(I a) { return (a.l+a.h)>>1; }
inline I intersect(I a,I b) { return {max(a.l,b.l),min(a.h,b.h)}; }
inline I cut01(I a) { return intersect(a,{0,S}); }
inline I absval(I a) { return {max({Z(0),a.l,-a.h}),max(a.h,-a.l)}; }
inline I isqr(I a) { auto u=absval(a); return u*u; }
inline I sq(I a) { return {ilow(a.l),ilow(a.h)+1}; }
inline I lerp(I a,I b,I u) {
    return intersect(a+(b-a)*u,{min(a.l,b.l),max(a.h,b.h)});
}
using Box=array<I,5>;

// Affine enclosure. w bounds the absolute deviation from c.  e is independent
// error and v stores the signed coefficients of the shared five parameters.
struct J {
    Z c=0,v[5]={},e=0,w=0;
    J()=default;
    J(int a):c(Z(a)*S) {}
    J(I a):c(cen(a)),e(a.h-c),w(e) { if (mag(c)+w>=MAX) throw Retry{}; }
    static J raw(Z a) { return J(pin(a)); }
    Z lo() const { return c-w; }
    Z hi() const { return c+w; }
    I rng() const { return {lo(),hi()}; }
    void seal() {
        w=e;
        for (Z a:v) w+=mag(a);
        if (e<0 || mag(c)+w>=MAX) throw Retry{};
    }
    Z corner(int k) const {
        Z r=c-e;
        for (int j=0;j<5;++j) r+=(k>>j)&1 ? v[j] : -v[j];
        return r;
    }
};
inline J axis(I a,int j) {
    J out(a);
    out.v[j]=out.e;
    out.e=0;
    return out;
}
inline J operator+(const J& a,const J& b) {
    J out;
    out.c=a.c+b.c;
    for (int i=0;i<5;++i) out.v[i]=a.v[i]+b.v[i];
    out.e=a.e+b.e;
    out.seal();
    return out;
}
inline J operator-(J a) {
    a.c=-a.c;
    for (Z& x:a.v) x=-x;
    return a;
}
inline J operator-(const J& a,const J& b) { return a+(-b); }
// |c|+w bounds every individual factor of the result's scaled products.
inline bool fits(const J& a) { return mag(a.c)+a.w<=INT64_MAX; }
template<auto product>
inline J multiply(const J& a,const J& b) {
    J out;
    out.c=product(a.c,b.c);
    for (int i=0;i<5;++i) out.v[i]=product(a.c,b.v[i])+product(b.c,a.v[i]);
    // 11 floors in affine coefficients; 3 ceilings in the error.
    out.e=11-product(-mag(a.c),b.e)-product(-mag(b.c),a.e)-product(-a.w,b.w);
    out.seal();
    return out;
}
inline J operator*(const J& a,const J& b) {
    return fits(a) && fits(b) ? multiply<narrow>(a,b) : multiply<split_product>(a,b);
}
inline J operator*(int k,const J& b) {
    J out;
    out.c=k*b.c;
    for (int i=0;i<5;++i) out.v[i]=k*b.v[i];
    out.e=mag(k)*b.e;
    out.seal();
    return out;
}
template<auto product>
inline J scale(Z k,const J& b) {
    J out;
    out.c=product(k,b.c);
    for (int i=0;i<5;++i) out.v[i]=product(k,b.v[i]);
    out.e=6-product(-mag(k),b.e);
    out.seal();
    return out;
}
inline J times(Z k,const J& b) {
    if (mag(k)>=MAX) throw Retry{};
    return mag(k)<=INT64_MAX && fits(b) ? scale<narrow>(k,b) : scale<split_product>(k,b);
}
inline J operator*(I k,const J& b) {
    J out=times(cen(k),b);
    Z extra=-mul(cen(k)-k.h,mag(b.c)+b.w);
    out.e+=extra;
    out.w+=extra;
    if (mag(out.c)+out.w>=MAX) throw Retry{};
    return out;
}
inline J square(const J& a) { return a*a; }
inline J mix(I a,I b,const J& t) { return J(a)+(b-a)*t; }
inline J mix(const J& a,const J& b,const J& t) { return a+(b-a)*t; }
inline J operator/(const J& a,const J& b) {
    if (b.lo()<=0) throw Retry{};
    J out;
    out.c=div0(a.c,b.c);
    for (int j=0;j<5;++j) out.v[j]=div0(a.v[j]-mul(out.c,b.v[j]),b.c);
    out.seal();
    J rem=a-out*b;
    out.e=-down(-mag(rem.c)-rem.w,b.lo());
    out.seal();
    return out;
}
inline J root(const J& a,Z low=0,Z high=4*S) {
    I range=sq(intersect(a.rng(),{low,high}));
    if (a.c<=2*a.w || a.c>4*S) return J(range);
    J out;
    out.c=ilow(a.c);
    for (int j=0;j<5;++j) out.v[j]=div0(a.v[j],2*out.c);
    out.seal();
    if (range.l+out.lo()<=0) return J(range);
    J rem=a-out*out;
    out.e=-down(-mag(rem.c)-rem.w,range.l+out.lo());
    out.seal();
    return out;
}
