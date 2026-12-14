#include <functional>
#include <fstream>
#include "../interval.hpp"
const I L0=rat(672,1000),L1=rat(-174,1000),L2=rat(197,1000);
struct DD{
 I x,y,z,a,b,c,d;
 DD(I x,I y,I z,I a,I b,I c,I d):x(x),y(y),z(z),a(a),b(b),c(c),d(d){}
 explicit DD(I t):x(t),y(t),z(t){}
};
DD operator+(const DD&A,const DD&B){
 return {A.x+B.x,A.y+B.y,A.z+B.z,A.a+B.a,A.b+B.b,A.c+B.c,A.d+B.d};
}
DD operator-(const DD&A,const DD&B){
 return {A.x-B.x,A.y-B.y,A.z-B.z,A.a-B.a,A.b-B.b,A.c-B.c,A.d-B.d};
}
DD operator*(const DD&A,const DD&B){
 return {A.x*B.x,A.y*B.y,A.z*B.z,A.x*B.a+A.a*B.y,A.y*B.b+A.b*B.z,
    A.x*B.c+A.c*B.z,A.x*B.d+A.a*B.b+A.d*B.z};
}
DD operator*(const DD&A,I t){
 return {A.x*t,A.y*t,A.z*t,A.a*t,A.b*t,A.c*t,A.d*t};
}
DD operator/(const DD&A,const DD&B){
 I x=A.x/B.x,y=A.y/B.y,z=A.z/B.z,a=(A.a-B.a*y)/B.x,b=(A.b-B.b*z)/B.y;
 return {x,y,z,a,b,(A.c-B.c*z)/B.x,(A.d-B.a*b-B.d*z)/B.x};
}
DD kernel(I x,I y,I z,bool upper){
 DD j(x,y,z,1,1,1,0);
 I sx=rt(1-sq(x)),sy=rt(1-sq(y)),sz=rt(1-sq(z));
 I xy=-(x+y)/(sx+sy),yz=-(y+z)/(sy+sz),xz=-(x+z)/(sx+sz);
 DD s(sx,sy,sz,xy,yz,xz,-(1+xy*yz)/(sx+sz));
 DD d=DD(1)+s,t=(DD(1)-j/d)*2;
 DD h=j*t,lambda=DD(L0)+h*(DD(L1)+h*L2);
 DD a=t*(j*2+t*lambda)/(DD(1)+h*lambda);
 return upper?a+DD(4)/d:a;
}
struct Band{I a,m,L,lo,hi,s0,s1;};
const int wide[][7]={
{7600,8380,8950,2000000,5000000,870,1365},
{7250,8570,9700,5000000,12000000,1360,2075},{7150,8840,9900,12000000,20000000,2060,2635},
{7000,9100,9800,20000000,28000000,2620,3065},{6800,9280,9900,28000000,37000000,3050,3475},
{6800,9410,9900,37000000,42000000,3470,3680},{6800,9540,9900,42000000,46000000,3660,3835},
{6800,9650,9900,46000000,50000000,3820,3967}};
Band params(int i){
 auto a=wide[i];
 require(a[0]>=5000 && a[0]<10000 && a[1]>0 && a[2]>0 && 0<a[5] && a[5]<a[6]);
 return {rat(a[0],10000),rat(a[1],10000),rat(a[2],10000),rat(a[3],1000000000),
     rat(a[4],1000000000),rat(a[5],10000),rat(a[6],10000)};
}
Z test(const Band&band,I x,I t,I d,int reg,bool& excluded){
 auto [alpha,mu,L,lo,hi,s0,s1]=band;
 if(reg!=2){
    I p=sq(d),q=1-p,gap=pos(1-sq(t));
    I K=sq(half(1+d+rt(q)));
    I a=clip(rt(1-p*gap),0,U),b=clip(rt(p+q*sq(t)),0,U),y=x*t;
    DD f=kernel(x,x*a,y,reg==1),g=kernel(x,x*b,y,reg==1);
    if(reg==0){
       auto term=[&](const DD&G,I u){
          I j=u+t;
          I prod=(u*t)/j;
          return -((1+prod)*G.b+x*G.d)/((1+u)*(1+t));
       };
       I R=half(term(f,a)+term(g,b));
       I C=alpha*f.x+(1-alpha)*sq(t)*f.z;
       I left=half(half(K*R*(C+L*p*q*x*sq(gap)*R)));
       if(x.l>0){
          I w=f.z+x*f.c/(1+t);
          return (x*left-mu*sq(1-w/(4*L0))).l;
       }
       // G[u,v]-4L = x D.  This formula is regular at x=y=0.
       I D=t*kernel(0,y,y,false).a+f.c/(1+t);
       return (left-mu*x*sq(D/(4*L0))).l;
    }
    I h=4-x*((1+t)*f.z+x*f.c);
    auto term=[&](const DD&G,I u){
       I H=4+sq(x)*((u+t+u*t)*G.b+x*(u+t)*G.d);
       I den=(1+t)*(1+u)*(t+u);
       return H/den;
    };
    I R=half(term(f,a)+term(g,b));
    if(R.l<=0)return -1;
    I C=(1-alpha)*(4-x*f.x)+alpha*t*(4-y*f.z);
    return (half(half(K*R*sq(1+t)*(C+L*p*q*sq(gap)*R)))-mu*sq((1+t)*x+h/(4*L0))).l;
 }
 I y=t*d,del=1-sq(x)-sq(y),w=sq(d)*pos(1-sq(t));
 if(y.l>U/2||w.l>(hi*del).h||w.h<(lo*del).l){excluded=true;return 0;}
 if(del.l<=0 || d.l<=0)throw Retry{};
 I z=w/del;
 if(z.h<lo.l||z.l>hi.h){excluded=true;return 0;}
 I p=clip(z,lo.l,hi.h);
 I K=sq(half(1+rt(p)+rt(1-p)))/(1-p),v=rt(sq(x)+w);
 DD f=kernel(x,v,v,false),g=kernel(d,y,y,true);
 I H1=f.y+(sq(x)/(x+v))*f.a;
 I H2=4-d*((1+t)*g.y+d*g.a);
 I E=d*(1+t)*H1+H2, W0=4-y*g.y,G=pos(sq(x)*f.x);
 if(E.l<=0)return -1;
 I M=alpha*t*W0+(1-alpha)*(G/d)+half(L*(1-t)*E);
 I rhs=8*(1+t)*del*mu*sq(1-(y*W0-G)/(4*L0*del));
 return (K*E*M-rhs).l;
}
struct Stats{int depth=0;long nodes=0;Z least=MAX;
 void step(int k){depth=max(depth,k);require(++nodes<50000000&&k<90);}
 void success(Z v){require(v>0);least=min(least,v);}
 void out(int i,int j){cout<<i<<" "<<j<<" "<<nodes<<" "<<depth<<" "<<least<<endl;}
};
void pairrec(const Band&b,I x,I t,I d,int reg,int k,Stats&st){
 st.step(k);Z v=0;
 bool excluded=false;
 try{v=test(b,x,t,d,reg,excluded);}catch(Retry&){}
 if(excluded){require(reg==2);return;}
 if(v>0){st.success(v);return;}
 Z a=x.size()*(reg==2?3:2),c=t.size(),e=d.size()*(reg==2?3:1);
 int j=e>(reg==0?16:1)*max(a,c)?2:a>c?0:1;
 auto axis=[&](int l)->I&{return l==0?x:l==1?t:d;};
 I &p=axis(j);Z h=p.h,l=p.l,m=p.mid();
 if(!(l<m&&m<h)){
    cerr<<"OPEN pair "<<reg<<" "<<k<<" "<<x.val()<<" "<<t.val()<<" "<<d.val()<<" "<<v<<endl;
    throw runtime_error("no split");
 }
 p.h=m;pairrec(b,x,t,d,reg,k+1,st);p.l=m;p.h=h;pairrec(b,x,t,d,reg,k+1,st);
}
void pairs(int i){
 auto b=params(i);
 for(I p:{b.lo,b.hi}){
    I s=2*(rt(p)+rt(1-p)-1);
    require(b.s0.h<s.l&&s.h<b.s1.l);
 }
 for(int j=0;j<3;j++){
    Stats st;
    pairrec(b,I(0,j==2?25*U/32:(j==1?5*U/8:7*U/8)),I(0,U),
            j==2?I(U/128,9*U/16):rt(I(b.lo.l,b.hi.h)),j,0,st);
    st.out(i,j);
 }
}

struct Node{ Z c; I s,sp; };
using Grid=array<Node,1025>;
const Z A1=U/256,A2=U/4;
const I B0=rat(792304,1000000),B1=rat(786461,1000000);
Grid loadgrid(string path){
 ifstream f(path);
 auto get=[&](){Z x;require(bool(f>>x));return x;};
 auto interval=[&](){Z l=get(),h=get();return I(l,h);};
 Grid g;
 for(int i=0;i<=1024;i++){
    Node&o=g[i];
    o.c=get();o.s=interval();o.sp=interval();
    require(o.c==(128+i%128)*(U>>(16-i/128)));
    require(o.s.l>0 && o.s.h<=U && o.sp.l>=0 && o.sp.h<8*U);
 }
 require(bool(f>>ws) || f.eof());require(f.eof());
 return g;
}
int lookup(const Grid&g,Z v){
 int l=0,h=1024;
 while(h>l+1){int j=(l+h)/2;if(g[j].c<=v)l=j;else h=j;}
 require(g[l].c<=v&&v<=g[h].c);
 return l;
}
I fun(const Grid&g,I v){
 if(v.l<-U/4096||v.h>7*U/8)throw Retry{};
 Z x=v.mid(),z=min(x,U-x);
 I ans;
 if(z<A1)ans=g[0].sp*pin(z);
 else{
    int i=lookup(g,z);auto &a=g[i],&b=g[i+1];
    I f=a.s,h=b.s,m=a.sp,d=pin(z-a.c);
    I l=f+(h-f)*d/pin(b.c-a.c),r=f+m*d;
    ans=I(l.l,r.h);
 }
 Z e=8*v.size();
 return ans+I(-e,e);
}
I slope(const Grid&g,Z z){
 if(z<A1)return g[0].sp;
 int i=lookup(g,min(z,U-z));
 I v(g[i+1].sp.l,g[i].sp.h);
 return z>U/2?-v:v;
}
I curvature(const Grid&g,I c,I d){
 constexpr int n=32;
 I lo=pin(c.l),hi=pin(c.h),l=pin(d.l),h=pin(d.h);
 I v=fun(g,hi);
 I left=1,right=1,val=0;bool valid=true;
 for(int j=1;j<=n;j++){
    I r=rat(j,n),t=rat(j-1,n);int a=3*(n-j)+2,b=a-1;
    I m0=lo*(1-h*r),m1=hi*(1-l*t),m2=lo*(1+l*t);
    I v0=lo*(1+l*r),v1=hi*(1+h*r);
    if(v1.h>=7*U/8)throw Retry{};
    if(m1.h>A1){
       I term;
       if(m0.l<A1){
          term=v/g[128].s*(a+b);
          valid=false;
       }else{
          require(valid);I q=v/fun(g,m0);
          term=left*a+q*b;left=q;
       }
       val=val+term*(m0.l>=A2?B1:B0);
    }
    I w0=fun(g,v0),w1=fun(g,v1);
    I w=v/pin(min(w0.l,w1.l));
    if(v1.h>A1)val=val+(right*a+w*b)*(m2.l>=A2?B1:B0);
    right=w;
 }
 return val/(6*n*n);
}
struct Env{I X,H,V;};
Env envelope(const Grid&g,I c,I d){
 I lo=pin(c.l),hi=pin(c.h),z=hi*pin(d.l),w=hi*pin(d.h);
 I X=pos(d*hull(2*lo/fun(g,lo),2*hi/fun(g,hi)));
 I H=pin(curvature(g,c,d).h);
 I u=fun(g,hi);
 Z v=slope(g,c.h).l,t=slope(g,(hi+w).h).l;
 if(z.l>U/100000)v=max(v,((u-fun(g,hi-z))/z).l);
 if(w.l>U/100000)t=max(t,((fun(g,hi+w)-u)/w).l);
 return {X,H,pin(max(Z(0),(v+t)>>2))};
}
struct Ctx{I a,b,e0,e1,L;};
Z control(const Ctx&ctx,I y,I z,const Env&env){
 auto [a,b,e0,e1,L]=ctx;auto [X,H,V]=env;
 I xx=sq(X),y2=sq(y),z2=sq(z),u=1-z2*xx;
 if(!(u.l>0&&z.l>=y.h&&y.l>0))return -1;
 I P=y2/(1+rt(1-y2*xx)),Q=z2/(1+rt(u)),O=half((a+b)*(P+Q)),g=half(1);
 Z best=MAX;
 for(I e:{e0,e1}){
    I A=g-a*xx*P-e*X*y,B=g-b*xx*P+e*X*y,D=g-a*xx*Q-e*X*z,E=g-b*xx*Q+e*X*z;
    if(min({A.l,B.l,D.l,E.l})<=0)return -1;
    I C=half(sq(X*(a*P-b*Q)+e*(y+z))/sq(rt(A)+rt(E))
           +sq(X*(a*Q-b*P)+e*(y+z))/sq(rt(B)+rt(D)));
    I loss=C+O,J=1-xx*loss;
    if(J.l<=0)return -1;
    I T=pos(half((a-b)*X*pos(Q-P))+e*pos(z-y)+e*(a+b)*xx*pos(y*Q-z*P));
    best=min(best,(L*rt(y*z)-loss-J*H+T*V/J).l);
 }
 return best;
}
// All floating point operations in this function supply proposals only.
Z choose(const Ctx&ctx,const Env&env){
 double a=ctx.a.val(),b=ctx.b.val(),L=ctx.L.val();
 double x=env.X.val(),H=env.H.val(),V=env.V.val(),k=x*x;
 auto score=[&](double y,double z){
    if(y<=.005||y>z||z*x>=1)return -1e5;
    double P=y*y/(1+sqrt(1-k*y*y)),Q=z*z/(1+sqrt(1-k*z*z)),O=.5*(a+b)*(P+Q),ans=1e5;
    for(double e:{ctx.e0.val(),ctx.e1.val()}){
       double A=.5-a*k*P-e*x*y,B=.5-b*k*P+e*x*y,D=.5-a*k*Q-e*x*z,E=.5-b*k*Q+e*x*z;
       if(min({A,B,D,E})<=0)return -1e5;
       double i=(x*(a*P-b*Q)+e*(y+z))/(sqrt(A)+sqrt(E)),j=(x*(a*Q-b*P)+e*(y+z))/(sqrt(B)+sqrt(D));
       double C=.5*(i*i+j*j),J=1-k*(O+C),T=.5*(a-b)*x*(Q-P)+e*(z-y)+e*(a+b)*k*(y*Q-z*P);
       if(J<=0)return -1e5;
       ans=min(ans,L*sqrt(y*z)-O-C-J*H+T*V/J);
    }
    return ans;
 };
 double y=1.55-.35*V*x,z=1.55+.6*V*x,f=score(y,z);
 for(double step=.15;step>.001;step/=2){
    double w=y,r=z;
    for(int i=-2;i<=2;i++)for(int j=-2;j<=2;j++){
       double u=w+i*step,v=r+j*step,sc=score(u,v);
       if(sc>f){y=u;z=v;f=sc;}
    }
 }
 if(!(0<y&&y<=z&&z<32))return -1;
 return control(ctx,pin(llround(y*U)),pin(llround(z*U)),env);
}
void op(const Grid&g,int idx){
 auto [alpha,mu,la,plo,phi,s0,s1]=params(idx);
 I L=rt(mu/la),E=L/(4*L0);
 Ctx ctx{alpha/(2*la),(1-alpha)/(2*la),s0*E,s1*E,L};
 Stats st;
 function<void(I,I,int)> rec=[&](I c,I d,int k){
    st.step(k);Z h=d.h;
    constexpr int offsets[]={0,1,8,30};
    for(int j=1;j<=3;j++)h=min(h,(rat(3-j,3)+I(offsets[j])/(192*pin(c.l))).h);
    if(h<d.l)return;
    d.h=h;Z v=-1;
    try{v=choose(ctx,envelope(g,c,d));}catch(Retry&){}
    if(v>0){st.success(v);return;}
    if(k>=60){
       cerr<<"OPEN op "<<idx<<" "<<c.val()<<" "<<d.val()<<" "<<k<<" "<<v<<endl;
       throw runtime_error("no certificate");
    }
    if(W(c.size())*U>W(2)*c.l*d.size()){
       Z m=c.mid();require(c.l<m&&m<c.h);
       rec(I(c.l,m),d,k+1);rec(I(m,c.h),d,k+1);
    }else{
       Z m=d.mid();require(d.l<m&&m<d.h);
       rec(c,I(d.l,m),k+1);rec(c,I(m,d.h),k+1);
    }
 };
 for(int i=0;i<1024;i+=4)rec(I(g[i].c,g[i+4].c),I(0,U),0);
 st.out(idx,3);
}
int main(int argc,char**argv){
 require((-3>>1)==-2);
 require(argc==3);int i=stoi(argv[2]);require(i>=0&&i<8);
 auto g=loadgrid(argv[1]);
 int left=2000000;
 for(const auto& a:wide){require(a[3]==left&&a[3]<a[4]);left=a[4];}
 require(left==50000000);
 op(g,i);pairs(i);
 cout<<"complete "<<i<<endl;
}
