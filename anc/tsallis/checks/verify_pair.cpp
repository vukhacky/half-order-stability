// Integer interval verification of Lemma 4.15(S1), cells 2-5 of arXiv:2612.11578v1.
// g++ -O3 -std=c++20 verify_pair.cpp -o verify_pair && ./verify_pair
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <iomanip>

using std::array;
using std::min;
using std::max;
using z=std::int64_t;
using Z=__int128_t;
constexpr int bits=36;
constexpr z F=z(1)<<bits;
constexpr z B=z(1)<<61;
struct Wide {};
z checked(Z t){if(t< -B||t>B)throw Wide{};return (z)t;}
z down(Z v){return checked(v>>bits);}
z up(Z v){return checked(-((-v)>>bits));}
z floorRatio(Z a,z b){
    if(b<=0)throw Wide{};
    return checked(a<0 ? -((-a+b-1)/b):a/b);
}
z rootFloor(z u){
    if(u<0)throw Wide{};
    Z t=Z(u)*F;
    if(u==0)return 0;
    int n=std::bit_width(std::uint64_t(u))+bits;
    z g=z(1)<<((n+1)/2);
    while(true){
        z h=(g+t/g)/2;
        if(h>=g)break;
        g=h;
    }
    if(!(Z(g)*g<=t && t<Z(g+1)*(g+1)))std::abort();
    return g;
}
struct I{
    z lo,hi;
    I():lo(0),hi(0){}
    I(int n):lo(checked(Z(n)*F)),hi(lo){}
    I(z a,z b):lo(checked(a)),hi(checked(b)){if(a>b)std::abort();}
};
I rat(z n,z d){return I(floorRatio(Z(n)*F,d),-floorRatio(-Z(n)*F,d));}
I operator+(I a,I b){return I(a.lo+b.lo,a.hi+b.hi);}
I operator-(I a,I b){return I(a.lo-b.hi,a.hi-b.lo);}
I operator-(I a){return I(-a.hi,-a.lo);}
I operator*(I a,I b){
    Z u=Z(a.lo)*b.lo,v=Z(a.lo)*b.hi,w=Z(a.hi)*b.lo,t=Z(a.hi)*b.hi;
    return I(down(min(min(u,v),min(w,t))),up(max(max(u,v),max(w,t))));
}
I inv(I a){return I(floorRatio(Z(F)*F,a.hi),-floorRatio(-Z(F)*F,a.lo));}
I root(I a){return I(rootFloor(a.lo),rootFloor(a.hi)+1);}
z mag(I a){return max(a.hi,-a.lo);}
struct J{
    I all,mid;
    array<I,3> d;
    J():all(),mid(),d{}{}
    J(I a):all(a),mid(a),d{}{}
    J(int n):J(I(n)){}
    J(I a,int k):all(a),mid((a.lo+a.hi)/2,(a.lo+a.hi)/2),d{}{d[k]=I(1);}
    J(I a,I b,array<I,3> t):all(a),mid(b),d(t){}
};
J operator+(const J&a,const J&b){
    J r;r.all=a.all+b.all;r.mid=a.mid+b.mid;
    for(int i=0;i<3;i++)r.d[i]=a.d[i]+b.d[i];
    return r;
}
J operator-(const J&a,const J&b){
    J r;r.all=a.all-b.all;r.mid=a.mid-b.mid;
    for(int i=0;i<3;i++)r.d[i]=a.d[i]-b.d[i];
    return r;
}
J operator-(const J&a){return J(-a.all,-a.mid,{-a.d[0],-a.d[1],-a.d[2]});}
J operator*(const J&a,const J&b){
    J r;r.all=a.all*b.all;r.mid=a.mid*b.mid;
    for(int i=0;i<3;i++)r.d[i]=a.all*b.d[i]+a.d[i]*b.all;
    return r;
}
J inv(const J&a){
    J r;r.all=inv(a.all);r.mid=inv(a.mid);
    I f=-(r.all*r.all);
    for(int i=0;i<3;i++)r.d[i]=a.d[i]*f;
    return r;
}
J root(const J&a){
    J r;r.all=root(a.all);r.mid=root(a.mid);
    I f=inv(r.all+r.all);
    for(int i=0;i<3;i++)r.d[i]=a.d[i]*f;
    return r;
}
J operator/(const J&a,const J&b){return a*inv(b);}
template<class T> T sq(const T&a){return a*a;}
const J L=rat(654,1000),U=rat(-240,1000),V=rat(113,1000),g0=L+L;
struct Cell{int id,alpha,lambda,beta,dl,dh;};
constexpr Cell cells[]={{2,634,1248,20755,117,209},{3,609,1227,20877,208,391},{4,577,1226,20991,390,592},{5,559,1207,21050,591,759}};

// Three values and the first and second divided differences on (t0,t1,t2).
struct D{
    J f,g,h,fg,gh,fh,fgh;
    D(J x):f(x),g(x),h(x){}
    D(J p,J q,J r,J a,J b,J c,J e):f(p),g(q),h(r),fg(a),gh(b),fh(c),fgh(e){}
};
D operator+(const D&a,const D&b){
    return D(a.f+b.f,a.g+b.g,a.h+b.h,a.fg+b.fg,a.gh+b.gh,a.fh+b.fh,a.fgh+b.fgh);
}
D operator-(const D&a,const D&b){
    return D(a.f-b.f,a.g-b.g,a.h-b.h,a.fg-b.fg,a.gh-b.gh,a.fh-b.fh,a.fgh-b.fgh);
}
D operator*(const D&a,const D&b){
    return D(a.f*b.f,a.g*b.g,a.h*b.h,a.f*b.fg+a.fg*b.g,a.g*b.gh+a.gh*b.h,
        a.f*b.fh+a.fh*b.h,a.f*b.fgh+a.fg*b.gh+a.fgh*b.h);
}
D rinv(const D&a){
    J f=inv(a.f),g=inv(a.g),h=inv(a.h);
    return D(f,g,h,-f*a.fg*g,-g*a.gh*h,-f*a.fh*h,f*h*(a.fg*g*a.gh-a.fgh));
}
// B(t)=sqrt(t) on t0=u^2, t1=r^2, t2=1, and q(t)=sqrt(1-v^2 t).
D corner(int side,const J&u,const J&v,const J&r){
    J c01=inv(u+r),c12=inv(r+1),c02=inv(u+1);
    D b(u,r,1,c01,c12,c02,-c01*c12*c02);
    J q0=root(1-sq(v*u)),q1=root(1-sq(v*r)),q2=root(1-sq(v));
    J a=-sq(v)/(q0+q1),e=-sq(v)/(q1+q2);
    D q(q0,q1,q2,a,e,-sq(v)/(q0+q2),-a*e/(q0+q2));
    D y=v*b;
    D h=D(J(2))*y*q;
    D lm=L+h*(U+h*D(V));
    D eta=rinv(D(J(1))+h*lm);
    D den=rinv(D(J(1))+q);
    D ax=D(J(1))-y*den;
    if(side==1){
        D M=D(J(2))*eta*((D(L)*y+y+q*lm)*den-D(J(2))*q*q*(U+h*D(V))+D(g0)*q*lm-D(J(1)));
        D t(u*u,r*r,1,1,1,1,0);
        return t*b*M;
    }
    return D(J(2))*b*ax*q*(q+y*lm)*eta;
}
J left(const J&y){
    J q=root(1-y*y),h=2*y*q,lm=L+h*(U+h*V);
    return 2*y*y*(1-y/(1+q))*(y+q*lm)/(1+h*lm);
}
J right(const J&y){
    J q=root(1-y*y),h=2*y*q,lm=L+h*(U+h*V);
    return 2*y*(1-y/(1+q))*q*(q+y*lm)/(1+h*lm);
}
using Box=array<I,3>;
array<J,2> tests(const Cell&C,int side,const Box&box){
    J u(box[0],0),v(box[1],1),p(box[2],2);
    J alpha=rat(C.alpha,1000),la=rat(C.lambda,1000),beta=rat(C.beta,100000);
    J s2=4*p*(1-p);
    if(side==3){
        J z=1-u*u-v*v;
        J l1=root(u*u+p*z),r1=root(v*v+p*z);
        J G0=left(u),G1=right(v);
        J D0=(left(l1)-G0+right(r1)-G1)/2;
        J S=alpha*G1+(1-alpha)*G0;
        J W=z-(G1-G0)/g0;
        return {D0,D0*(S+la*D0)-beta*s2*sq(W)};
    }
    J omega=1-u*u;
    J w=root(p+(1-p)*u*u),t=root(1-p*omega);
    D a=corner(side,u,v,w),b=corner(side,u,v,t);
    J Z1=(a.fgh+b.fgh)/8,F1=a.fh;
    if(side==1){
        J Sigma=alpha*(g0-v*a.h)+(1-alpha)*(u*u*g0-v*a.f);
        return {Z1,Z1*(Sigma+la*s2*v*sq(omega)*Z1)-beta*v*sq(F1/g0)};
    }
    J Z2=-Z1,Sigma=alpha*a.f+(1-alpha)*a.h;
    return {Z2,Z2*(Sigma+la*s2*sq(omega)*Z2)-beta*sq(v+F1/g0)};
}

struct Stats{z leaves=0,depth=0,minimum[2]={B,B};};
void prove(const Cell&C,int side,const Box&box,int depth,Stats&st){
    int split=-1;
    Z score=-1;
    try{
        auto r=tests(C,side,box);
        bool pass=true;
        z lower[2];
        for(int j=0;j<2;j++){
            auto &a=r[j];
            Z lo=Z(a.mid.lo)*F;
            for(int i=0;i<3;i++){
                z radius=(box[i].hi-box[i].lo+1)/2;
                lo-=Z(radius)*mag(a.d[i]);
            }
            lo=max(lo,Z(a.all.lo)*F);
            lower[j]=down(lo);
            if(lo<=0){
                pass=false;
                for(int i=0;i<3;i++){
                    Z value=Z(box[i].hi-box[i].lo)*mag(a.d[i]);
                    if(value>score){score=value;split=i;}
                }
            }
        }
        if(pass){
            ++st.leaves;st.depth=max(st.depth,z(depth));
            for(int j=0;j<2;j++)st.minimum[j]=min(st.minimum[j],lower[j]);
            return;
        }
    }catch(Wide&){
        z width=-1;
        for(int i=0;i<3;i++){
            z w=box[i].hi-box[i].lo;
            if(w>width){width=w;split=i;}
        }
    }
    if(split<0 || depth>=75 || box[split].hi-box[split].lo<=1){
        std::cerr<<"Unresolved box "<<C.id<<' '<<side<<' '<<depth;
        for(I x:box)std::cerr<<" ["<<double(x.lo)/F<<','<<double(x.hi)/F<<"]";
        std::cerr<<std::endl;std::exit(2);
    }
    Box A=box,Bx=box;
    A[split].hi=Bx[split].lo=(box[split].lo+box[split].hi)/2;
    prove(C,side,A,depth+1,st);
    prove(C,side,Bx,depth+1,st);
}
int main(){
    z total=0;
    for(const auto&C:cells)for(int side=1;side<=3;side++){
        Box box={I(0,side==3?19*F/32:F),I(0,side==3?19*F/32:13*F/16),I(C.dl*(F/4096),C.dh*(F/4096))};
        Stats s;
        prove(C,side,box,0,s);
        std::cout<<"cell "<<C.id<<" chart "<<side<<" leaves "<<s.leaves<<" depth "<<s.depth<<" lower_scaled "<<s.minimum[0]<<" "<<s.minimum[1]<<std::endl;
        total+=s.leaves;
    }
    if(!total)std::abort();
    std::cout<<"Verified leaves "<<total<<std::endl;
    return 0;
}
