// Closed dyadic enclosures for the auxiliary inductions. No rounded
// transcendental operation is used as evidence for a sign.
#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Assertions must be enabled
#endif
using namespace std;
using Z=int64_t;
using W=__int128_t;
constexpr int F=46;
constexpr Z U=Z(1)<<F, MAX=Z(1)<<61;
struct Retry{};
void require(bool p){if(!p)throw runtime_error("invalid certificate");}
static_assert((-3>>1)==-2 && sizeof(W)==16);
struct I {
    Z l,h;
    I():l(0),h(0){}
    I(int a):I(W(a)*U,W(a)*U){}
    I(W a,W b) {
        if(a>b || a<=-MAX || b>=MAX)throw Retry{};
        l=Z(a); h=Z(b);
    }
    Z mid()const{return (h+l)>>1;}
    Z size()const{return h-l;}
    double val()const{return double(mid())/U;}
};
I pin(Z a){return {a,a};}
I rat(Z a,Z b){
    require(b>0);
    W n=W(a)*U;
    return {n/b-(n%b<0),n/b+(n%b>0)};
}
I operator+(I a,I b){return {a.l+b.l,a.h+b.h};}
I operator-(I a){return {-a.h,-a.l};}
I operator-(I a,I b){return {a.l-b.h,a.h-b.l};}
I operator*(I a,I b){
    W lo,hi;
    if (a.l>=0 && b.l>=0){lo=W(a.l)*b.l;hi=W(a.h)*b.h;}
    else {
        array<W,4> z{W(a.l)*b.l,W(a.h)*b.l,W(a.l)*b.h,W(a.h)*b.h};
        lo=*min_element(z.begin(),z.end());hi=*max_element(z.begin(),z.end());
    }
    return {lo>>F,-((-hi)>>F)};
}
I operator/(I a,I b){
    if(b.l<=0)throw Retry{};
    W n=W(a.l)*U,m=W(a.h)*U;
    Z d=n<0?b.l:b.h,e=m<0?b.h:b.l;
    return {n/d-(n%d<0),m/e+(m%e>0)};
}
I hull(I a,I b){return {min(a.l,b.l),max(a.h,b.h)};}
I clip(I a,Z l,Z h){return {max(l,a.l),min(h,a.h)};}
I pos(I a){return {max(Z(0),a.l),max(Z(0),a.h)};}
I sq(I a){return pos(a*a);}
I half(I a){return {a.l>>1,-((-a.h)>>1)};}
Z floorroot(Z x){
    require(x>=0);
    W a=W(x)*U;
    double seed=sqrt(double(a));
    require(seed>=0 && seed<double(Z(1)<<55));
    Z k=Z(seed);
    while(W(k)*k>a)--k;
    while(W(k+1)*(k+1)<=a)++k;
    require(W(k)*k<=a && a<W(k+1)*(k+1));
    return k;
}
I rt(I a){if(a.h<0)throw Retry{};return {floorroot(max(a.l,Z(0))),floorroot(a.h)+1};}
pair<I,I> bisect(I a){
    Z m=a.mid();
    require(a.l<m && m<a.h);
    return {{a.l,m},{m,a.h}};
}
