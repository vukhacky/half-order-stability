#pragma once
#include "dyadic.hpp"

namespace coefficients {
    I bias[193][23];
    struct Row { I whole[10],divided[9]; };
    Row radial[8][65];
    static_assert(endian::native==endian::little && sizeof(Row)==19*32 && sizeof(I)==32);
    void read(const char *path) {
        ifstream f(path,ios::binary);
        auto get=[&](I& x){
            f.read(reinterpret_cast<char*>(&x),sizeof(I));
            require(f && x.l>-MAX && x.l<=x.h && x.h<MAX && x.h-x.l<=1);
        };
        for (auto& a:bias) for (I& v:a) get(v);
        for (auto& a:radial) for (Row& row:a) {
            for (I& v:row.whole) get(v);
            for (I& v:row.divided) get(v);
        }
        require(f.peek()==EOF);
    }
}
struct Tile {
    int id,shift,support;
    I m0,m1,k0,k1,y0,y1,h0,h1,profile[4],price[2][4][7];
    bool nz[7]={};
    explicit Tile(istream& src) {
        auto get=[&](){Int i; require(bool(src>>i)); return i;};
        id=get(); shift=get();
        require(0<=id && id<286 && -16<=shift && shift<=16);
        auto height=[&](){
            Int n=get(); require(n>=2000000000LL && n<=50000000000LL);
            I p=rat(n,1000000000000LL);
            return (sq(p)+sq(one-p)-one)/two;
        };
        h0=height(); h1=height();
        require(0<h0.l && h0.h<h1.l && h1.h<S/10);
        for (I* v:{&m0,&m1,&k0,&k1,&y0,&y1}) {
            Int a=get(); Int b=get(); *v=rat(a,b);
        }
        support=get();
        require(support==0 || support==1);
        for (I& v:profile) {
            Int a=get();
            require(0<=a && a<=1LL<<39);
            v=rat(a,1LL<<39);
        }
        for (int t=0;t<2;t++) for (auto& row:price[t]) {
            for (int j=0;j<7;j++) {
                Int u=get();
                require(mag(u)<Z(1)<<42);
                nz[j]|=u!=0;
                I x=rat(u,1000000000LL);
                row[j]=j?x:x/(t?h1:h0);
            }
        }
        src>>ws;
        require(src.eof());
    }
};
struct State {
    J m,x,f,k[7],h,p,q,rho;
    I mi,xi,hi;
    int shift;
    State(const Tile& u,const Box& b):shift(u.shift) {
        J a=axis(b[0],0), y=axis(b[1],1), t=axis(b[4],4);
        auto blend=[&](const I *v){ return mix(mix(v[0],v[1],a),mix(v[2],v[3],a),y); };
        m=mix(u.m0,u.m1,a);
        mi=lerp(u.m0,u.m1,b[0]);
        x=mix(u.k0,u.k1,a)*mix(u.y0,u.y1,y);
        xi=cut01(lerp(u.k0,u.k1,b[0])*lerp(u.y0,u.y1,b[1]));
        h=mix(u.h0,u.h1,t);
        hi=lerp(u.h0,u.h1,b[4]);
        J pq=4*square(h*(1+h));
        rho=root(1-4*pq);
        p=2*pq/(1+rho);
        q=1-p;
        f=u.support ? blend(u.profile) : mix(u.profile[0],u.profile[1],a);
        for (int j=0;j<7;++j) if (u.nz[j]) {
            J edge[2];
            for (int l=0;l<2;++l) {
                I v[4];
                for (int i=0;i<4;++i) v[i]=u.price[l][i][j];
                edge[l]=blend(v);
            }
            k[j]=mix(edge[0],edge[1],t);
        }
    }
};

// G(1-y)=b-D and G(y)=b+D, where D=(2y-1)b/(1+b lambda(b)).
// Derivatives are with respect to y in both columns.
struct Cut { I f0,f1,g0,g1,center; };
inline Cut cut(Z x) {
    x=clamp(x,Z(4),S-4);
    struct Record { Z key=0; Cut value; };
    static Record cache[8192];
    auto& at=cache[(uint64_t(x)*0x9e3779b97f4a7c15ULL)>>51];
    if (at.key==x) return at.value;
    I y=pin(x),a=sq(y),c=sq(one-y);
    I b=two*(a+c-one),db=one/a-one/c;
    I poly=rat(672,1000)+b*(rat(-174,1000)+b*rat(197,1000));
    I dpoly=rat(-174,1000)+b*rat(394,1000);
    I den=one+b*poly, v=b/den;
    I dv=(one-b*b*dpoly)*db/(den*den);
    I D=(two*y-one)*v, dD=two*v+(two*y-one)*dv;
    at={x,{b-D,db-dD,b+D,db+dD,y}};
    return at.value;
}

// The current tile is fixed for the process.  A hash collision is a miss.
template<class T,int B> struct Cache {
    struct Record { array<Z,6> key; optional<T> value; };
    vector<Record> store=vector<Record>(1<<B);
    template<class... A> T& at(const Box& b,int first,A&&...args) {
        array<Z,6> key={b[first].l,b[first].h,b[first+1].l,b[first+1].h,b[4].l,b[4].h};
        uint64_t h=0;
        for (Z x:key) {
            h=(h^uint64_t(x))*0x9e3779b97f4a7c15ULL;
            h^=h>>33;
        }
        auto& r=store[h>>(64-B)];
        if (!r.value || r.key!=key) {
            r.value.emplace(forward<A>(args)...);
            r.key=key;
        }
        return *r.value;
    }
};
