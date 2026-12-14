#pragma once
#include "state.hpp"

struct Costs { J a,b,c; };

// Source variables only.  u is the centered mean.  A Horner step
// (K,D,E) -> (uK+a, uD+K+x^2 E, uE+D) handles the bias at x=0 too.
struct Preamble {
    J gamma,d,c,ell,g;
    J power[8],L[8],minus[8],plus[8];
    explicit Preamble(const State& s) {
        const J& x=s.x;
        J x2=square(x);
        d=s.h*s.k[0];
        c=s.k[1];
        ell=s.k[2];
        g=s.k[3];
        int center=int((96*s.m.c+S/2)>>F);
        require(-96<=center && center<=96);
        const I* a=coefficients::bias[center+96];
        J z=s.m-J(rat(center,96)),K=a[22],D,E;
        for (int j=21;j>=0;--j) {
            J next=z*E+D;
            D=z*D+K+x2*E;
            K=z*K+J(a[j]);
            E=next;
        }
        gamma=g+E-2*(d*D+c*(K+x2*E))-times(S/2,ell*(1-s.m))
            -s.k[6]*s.f;
        J u=s.m-J(rat(s.shift,16)),M=1;
        D=E=0;
        power[0]=1;
        for (int j=0;j<8;++j) {
            if (j) {
                power[j]=power[j-1]*u;
                E=u*E+D;
                D=u*D+M;
                M=power[j]+x2*E;
            }
            L[j]=times(S/2,D)-d*M;
            J H=c*M+d*D-times(S/2,E), jump=c*x*D;
            minus[j]=H-jump;
            plus[j]=H+jump;
        }
    }
};

inline J tangent(const J& a,const J& b,const J& r) {
    auto u=cut(mul(r.c,r.c));
    J delta=square(r)-J(u.center);
    return a*(J(u.f0)+u.f1*delta)+b*(J(u.g0)+u.g1*delta);
}
inline J divided_cost(const J& a,const J& b,const J& r,const J& w) {
    // b((rw)^2)/r = 2(w-rw^2/(1+sqrt(1-(rw)^2))).
    J y=r*w,v=square(y),base=2*(w-y*w/(1+root(1-v,0,S)));
    J z=r*base;
    J d=z*(J(rat(672,1000))+z*(J(rat(-174,1000))+rat(197,1000)*z));
    return base*(a+b+(a-b)*(1-2*v)/(1+d));
}
template<size_t n> J eval(const I (&a)[n],const J& x) {
    J v=a[n-1];
    for (int k=n-2;k>=0;--k) v=v*x+J(a[k]);
    return v;
}
// Coefficients of prod_j (1-x_j X)^(-1) through degree 10-k.
template<size_t k> auto homogeneous(const array<J,k>& x) {
    array<J,11-k> h;
    h[0]=1;
    for (const J& v:x)
        for (size_t j=1;j<h.size();++j) h[j]=h[j]+v*h[j-1];
    return h;
}
template<size_t n> J diff(const I (&a)[10],const array<J,n>& h) {
    J out=a[10-n];
    for (size_t i=1;i<n;++i) out=out+a[10-n+i]*h[i];
    return out;
}
inline int nearest(Z v) { return int(clamp((v+S/128)>>(F-6),Z(0),Z(64))); }
inline J point(int i) { return J::raw((S/64)*i); }

// Only the two posterior axes, noise axis and fixed tile enter this class.
struct Radial {
    bool small;
    J r,t,v,A,B,a,b,T,start,scale,ra[8],rb[8],lr[8],lv[8];
    Radial(const State& s,const Box& box) {
        r=axis(box[2],2); t=axis(box[3],3); v=r*t;
        small=box[2].h<=5*S/8;
        A=root(s.q+s.p*t*t,95*S/100,S);
        B=root(s.p+s.q*t*t,S/1000,S);
        a=r*A;
        b=r*B;
        T=1/(1+t);
        J R=s.rho/(A+B), L=(T+R)/(B+t);
        start=4*square(1+s.h)/((A*B+t)*(A+B+1+t));
        scale=4*s.h*square(1+s.h)/((1+s.rho)*(1+A));
        int ir=nearest(r.c),iv=nearest(v.c),ib=nearest((v.c+b.c)/2);
        J dr=r-point(ir),dv=v-point(iv);
        auto db=homogeneous<2>({b-point(ib),v-point(ib)});
        auto& p=coefficients::radial;
        if (mul(r.c,S-t.c)>7*S/100 && t.hi()<92*S/100) {
            auto da=homogeneous<2>({dr,a-point(ir)});
            for (int i=0;i<8;++i) {
                J left=diff(p[i][ir].whole,da),right=diff(p[i][ib].whole,db);
                ra[i]=L*right+(right-left)/(1-square(t));
                J pr=eval(p[i][ir].divided,dr);
                J pv=t*eval(p[i][iv].divided,dv);
                rb[i]=(pr-pv)/(1-t);
                lr[i]=small?pr:r*pr;
                lv[i]=small?pv:r*pv;
            }
        } else {
            int ic=nearest((r.c+v.c)/2);
            J center=point(ic),u=r-center,w=v-center;
            auto drw=homogeneous<2>({u,w});
            auto h1=homogeneous<3>({b-center,a-center,w});
            auto h2=homogeneous<3>({a-center,w,u});
            for (int i=0;i<8;++i) {
                auto& q=p[i][ic].whole;
                ra[i]=L*diff(p[i][ib].whole,db)-r*(R*diff(q,h1)+T*diff(q,h2));
                rb[i]=diff(q,drw);
                lr[i]=small?eval(p[i][ir].divided,dr):eval(p[i][ir].whole,dr);
                lv[i]=small?t*eval(p[i][iv].divided,dv):eval(p[i][iv].whole,dv);
            }
        }
    }
};

// The coefficients of C+r z (B+A z). If small, C here means (C-hg)/r.
inline Costs cost(const Tile& tile,const State& s,const Preamble& u,const Radial& y) {
    J Ra,Rb,Rc;
    for (int i=0;i<8;++i) {
        Ra=Ra+u.power[i]*y.ra[i];
        Rb=Rb+u.L[i]*y.rb[i];
        Rc=Rc+u.minus[i]*y.lr[i]+u.plus[i]*y.lv[i];
    }
    const J &r=y.r,&t=y.t,&v=y.v;
    const auto& k=s.k;
    J A=y.start+y.scale*Ra, B=y.T*(Rb-k[0]*(1-r-v))-u.gamma*r;
    J C,penalty;
    if (y.small) {
        if (tile.nz[4]||tile.nz[5])
            penalty=tile.support ? divided_cost(k[4],k[5],r,t) :
                times(S/2,divided_cost(k[4],k[5],r,y.A)+divided_cost(k[4],k[5],r,y.B));
        C=u.c*((1-r)+t*(1-v))+s.h*(Rc-times(S/2,u.ell*r*(1+square(t))));
    } else {
        if (tile.nz[4]||tile.nz[5])
            penalty=tile.support ? tangent(k[4],k[5],v) :
                times(S/2,tangent(k[4],k[5],y.a)+tangent(k[4],k[5],y.b));
        C=u.c*(r*(1-r)+v*(1-v))+s.h*(Rc-times(S/2,u.ell*(square(r)+square(v)))+u.g);
    }
    return {A,B,C-times(S/8,penalty)};
}
