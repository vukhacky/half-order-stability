// A two-moment lower bound for the negative end of the mean interval.
#include "../interval.hpp"
I b,alpha,Lambda,mu0,ell,mu,norm,C;
I be=rat(3,8),B=rat(1,8),H[11];
long nContrast=0,nStep=0,nBase=0;

// Minimize (d+e k^2)/(1+k^2+k^2/(1+k)^2) on [0,1].
bool minimum(I d,I e){
    if(d.l<=0 || e.l<0)return false;
    d=pin(d.l);e=pin(e.l);
    if(e.l<=d.l)return (4*(d+e)).l>(9*mu0).h;
    if(e.l>=2*d.l)return d.l>mu0.h;
    return ((d+e)*sq(d+e)).l>(9*mu0*(sq(d)-d*e+sq(e))).h;
}
void contrast(I p,I z,int depth){
    require(++nContrast<5000000 && depth<75);
    I q=1-p;
    I aa=rt(1-p*(1-sq(z))),bb=rt(p+q*sq(z));
    I den=(aa*bb+z)*(aa+bb+1+z);
    I Z0=4*q*sq(1+z)/(den*sq(1-rt(p)/(1+rt(q))));
    I eta=pin((Lambda*(1-z)*p*q*sq(1+z)/den).l);
    require(eta.l>=0);
    if(minimum(Z0*(alpha*z+eta),Z0*(1-alpha-z*eta)))return;
    if(W(p.size())*(z.l+rt(p).l)>2*W(z.size())*(p.l+sq(z).l)){
        auto [l,h]=bisect(p);
        contrast(l,z,depth+1);contrast(h,z,depth+1);
    }else{
        auto [l,h]=bisect(z);
        contrast(p,l,depth+1);contrast(p,h,depth+1);
    }
}

I height(I m){
    I t=H[10];
    for(int j=9;j>=0;--j)t=m*t+H[j];
    return t;
}
void recurrence(I m,I x,I s,int n){
    require(++nStep<10000000&&n<85);
    I z=half(1-I(max({Z(0),m.l,-m.h}),max(m.h,-m.l)));
    Z top=min({(2*z).h,(rat(6,5)*z+rat(1,40)).h,(rat(2,5)*z+rat(7,40)).h});
    if(top<x.l)return;
    x.h=min(x.h,top);
    I t=ell*s*m,a=ell/(2*(1+be*t)),d=1-C*pos(t),xx=sq(x);
    I u=a*x/d*rt(Lambda/mu);
    if(u.h<U){
        I k=sq(a)/(2*d*mu*(1+rt(1-sq(u))));
        auto price=[&](I w,I v){
            return k*w+B*(a*be*ell*sq(s)+k*w*pos(v))/(1-B*v);
        };
        I cp=price(alpha,t+ell*s*x),cm=price(1-alpha,t-ell*s*x);
        // M = half-sum, D = centered quotient, E = (M-H(m))/x^2.
        I M=H[10],D=0,E=0;
        for(int j=9;j>=0;--j){
            I prev=D;
            E=m*E+D;
            D=m*D+M;
            M=m*M+xx*prev+H[j];
        }
        I surplus=a+E-2*a*s*be*D-cp*height(clip(m+x,-U,U))-cm*height(clip(m-x,-U,U));
        if(surplus.l>0&&(half(1)-a*x*s*be-cp*xx).l>=0&&
                      (half(1)+a*x*s*be-cm*xx).l>=0)return;
    }
    array<Z,3> size{3*m.size(),2*x.size(),8*s.size()};
    int axis=int(max_element(size.begin(),size.end())-size.begin());
    I &w=(axis==0?m:axis==1?x:s);
    auto [l,h]=bisect(w);
    w=l;recurrence(m,x,s,n+1);
    w=h;recurrence(m,x,s,n+1);
}

I smoothed(I w){
    auto at=[](I v){
        if(v.l>=sq(b).h)return (v*rt(v)-b*sq(b)/4)/norm;
        if(v.h<=sq(b).l)return 3*sq(v)/(4*b*norm);
        return hull((v*rt(v)-b*sq(b)/4)/norm,3*sq(v)/(4*b*norm));
    };
    return hull(at(pin(w.l)),at(pin(w.h)));
}
using Pattern=array<int,5>;
vector<pair<I,map<Pattern,int>>> tables;
void enumerate4(){
    for(int a=1;a<65535;++a){
        bool up=true;
        for(int i=0;i<16;++i)if(a&(1<<i))
            for(int j=1;j<=8;j*=2)if(!(a&(1<<(i|j))))up=false;
        if(!up)continue;
        map<Pattern,int> count;
        for(int i=0;i<16;++i){
            Pattern h{};
            for(int j=0;j<16;++j)if(a&(1<<j))++h[popcount(unsigned(i^j))];
            ++count[h];
        }
        tables.emplace_back(rat(popcount(unsigned(a))-8,8),count);
    }
    require(tables.size()==166);
}
void four(I p,int n){
    require(++nBase<1000000&&n<45);
    I q=1-p,mass[5],s=2*(rt(p)+rt(q)-1);
    for(int i=0;i<5;i++){
        I w=1;
        for(int k=0;k<4;++k)w=w*(k<i?p:q);
        mass[i]=w;
    }
    int cnt[5]={1,4,6,4,1};
    for(auto const &[m,patterns]:tables){
        I total=0;
        for(auto const &[v,number]:patterns){
            I u=0,y=0;
            for(int i=0;i<5;++i){
                u=u+v[i]*mass[i];
                y=y+(cnt[i]-v[i])*mass[i];
            }
            I r=clip(rt(y),0,U),w=clip(u/(1+r),0,U);
            I k=4*r*w,R=clip(u-smoothed(w)-be*k,0,(B*k).h);
            total=total+number*(k/s-ell*m*R);
        }
        if(total.l<=(16*height(m)).h){
            auto [l,h]=bisect(p);
            four(l,n+1);four(h,n+1);
            return;
        }
    }
}
int main(){
    Z lo,hi;int b0,a0,l0,m0,e0,s0,s1;
    require(bool(cin>>lo>>hi>>b0>>a0>>l0>>m0>>e0>>s0>>s1));
    for(I &r:H){Z v;require(bool(cin>>v));r=rat(v,10000000);}
    cin>>ws;require(cin.eof());
    b=rat(b0,100);alpha=rat(a0,100);Lambda=rat(l0,100);
    mu0=rat(m0,1000);ell=rat(e0,100);
    norm=1-b*sq(b)/4;
    C=3/(8*b*norm)-be;
    mu=mu0*sq(norm);
    I p(rat(lo,1000000000000LL).l,rat(hi,1000000000000LL).h);
    contrast(p,I(0,U),0);
    enumerate4();
    four(p,0);
    I s(rat(s0,1000).l,rat(s1,1000).h);
    for(int j=-64;j<64;j++)for(int k=0;k<12;k++)
        recurrence({j*(U/64),(j+1)*(U/64)},{k*(U/32),(k+1)*(U/32)},s,0);
    cout<<"contrast "<<nContrast<<" Boolean n=4 tables "<<tables.size()
        <<" nodes "<<nBase<<" two-moment recurrence "<<nStep<<endl;
}
