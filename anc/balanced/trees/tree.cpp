#include "transition.hpp"
#include "posterior.hpp"

// h=INF always means an unbounded ray, even when a large finite upper
// endpoint is deliberately discarded.
constexpr Z INF=Z(1)<<74;
inline bool qpos(Z a,Z b,Z c,Z l,Z h) {
    auto endpoint=[&](Z z){
        Z slope=mul(a,z)+b;
        if (mag(slope)>=MAX) return false;
        return mul(slope,z)+c>0;
    };
    if (a<0) return h<INF && endpoint(l) && endpoint(h);
    if (b+2*mul(a,l)>=0) return endpoint(l);
    if (h<INF && b-2*mul(-a,h)<=0) return endpoint(h);
    return a>0 && c>0 && 4*mul(a,c)>-mul(-b,b);
}
inline bool positive(const Costs& f,I r,Z l,Z h) {
    // r is an auxiliary independent interval.  For each z and vertex the
    // expression is affine in it.  Every monomial in z is nonnegative.
    auto check=[&](Z a,Z b,Z c) {
        auto test=[&](Z t){return qpos(mul(t,a),mul(t,b),c,l,h);};
        return test(r.h) && (r.h==r.l || test(r.l));
    };
    if (check(f.a.lo(),f.b.lo(),f.c.lo())) return true;
    if (f.a.c<0 || (f.c.c<0 && !l)) return false;
    for (int k=0;k<32;++k)
        if (!check(f.a.corner(k),f.b.corner(k),f.c.corner(k))) return false;
    return true;
}
struct View{
 double c,v[5],w;
 explicit View(const J&x):c(realv(x.c)),w(realv(x.w)){for(int i=0;i<5;i++)v[i]=realv(x.v[i]);}
 double comp(int i)const{return v[i];}
 double lo()const{return c-w;}
};
// Floating slopes merely suggest m,n for adding (m+n*z)(Y-X*z).
bool surface(const Costs&f,const State&s,const J&t,Z l,Z h){
 if(f.a.c<=0||t.c<S/3)return false;
 const J&X=s.x;J Y=s.h*(1-square(t));
 double z=clamp(-.5*realv(f.b.c)/realv(f.a.c),realv(l),realv(h));
 if(z<=0||z>=250)return false;
 for(int i:{1,3}){
    double a=realv(f.a.v[i]),b=realv(f.b.v[i]),c=realv(f.c.v[i]);
    double g=realv(i==1?X.v[i]:-Y.v[i]);
    if(g<=0)continue;
    double u=i==1?(b+2*c/z)/g:(c-z*z*a)/g;
    double v=i==1?(a-c/(z*z))/g:(b+2*a*z)/g;
    if(abs(u)<1.e8&&abs(v)<1.e8){
       Z m=guess(u),n=guess(v);
       if(positive({f.a-times(n,X),f.b+times(n,Y)-times(m,X),f.c+times(m,Y)},one,l,h))return true;
    }
    double k=i==1?(a*z+b+c/z)/g:(a*z*z+b*z+c)/g;
    if(abs(k)<1.e8){
       Z m=guess(k);
       if(positive({f.a,f.b-times(m,X),f.c+times(m,Y)},one,l,h))return true;
    }
 }
 return false;
}
bool assess(const Costs&f,const State&s,const J&t,Z l,Z h){
 if(positive(f,one,l,h)||surface(f,s,t,l,h))return true;
 const J&X=s.x;if(X.lo()<=0)return false;
 J Y=s.h*(1-square(t));
 if(f.a.lo()>0){
   Z n=guess(realv(Y.c)/realv(X.c));
   J u=times(n,times(n,f.a)+f.b)+f.c,v=f.b+2*times(n,f.a);
   return (u*X+v*(Y-times(n,X))).lo()>0;
 }
 return (f.c*X*X+Y*(f.b*X+f.a*Y)).lo()>0;
}
struct Memo {
    State s;
    optional<Preamble> u;
    Memo(const Tile& tile,const Box& b):s(tile,b) {}
};
static Cache<Memo,10> states;
static Cache<Radial,12> radial;
long nodes=0,leaves=0,pruned=0,retries=0;
int maxdep=0;
bool rec(const Tile& tile,Box box,int depth) {
    ++nodes;
    maxdep=max(maxdep,depth);
    auto& mem=states.at(box,0,tile,box);
    const State& s=mem.s;
    I rr=box[2],tt=box[3];
    J r=axis(rr,2),t=axis(tt,3);
    double score[5]={};
    for (int i=0;i<5;++i)
        score[i]=realv(box[i].h-box[i].l)*(i>=2&&i<=3?1.:.15);
    double test=0;
    try {
        if (impossible(s,rr,tt)) {++pruned; ++leaves; return true;}
        I U=s.hi*cut01(one-isqr(tt));
        Z l=0,h=INF;
        if (s.xi.h>0) l=min(1024*S,U.l*S/s.xi.h);
        if (s.xi.l>0) h=min(INF,(U.h*S+s.xi.l-1)/s.xi.l);
        require(0<=l && l<=h);
        if (!mem.u) mem.u.emplace(s);
        const auto& pre=*mem.u;
        const auto& rad=radial.at(box,2,s,box);
        bool smallbranch=rad.small;
        Costs f=cost(tile,s,pre,rad);
        J base,partial;
        if (smallbranch) {
            base=pre.g*s.h;
            partial=f.c;
            Z den=base.lo()<0 ? rr.l : rr.h;
            if (den>0) {
                if (base.lo()>=0 && rr.l*5>=2*rr.h && r.c>S/10000000) {
                    Z k=div0(S,r.c);
                    f.c=partial+base*times(k,2-times(k,r));
                } else {
                    J val=base.lo()<0 && base.hi()>0 ? J::raw(base.lo()) : base;
                    f.c=partial+val/J::raw(den);
                }
                if (assess(f,s,t,l,h)) {++leaves;return true;}
            }
            f.c=r*partial+base;
        }
        if (positive(f,rr,l,h) || assess({f.a*r,f.b*r,f.c},s,t,l,h)) {
            ++leaves;
            return true;
        }
        // The scores below choose an axis only. No score accepts a leaf.
   auto score_step=[&](View a,View b,View c,View r,View t,View base,View partial,View X,View Y){
     const double low=realv(l),high=realv(h);
      double z=std::clamp(a.c>0?-.5*b.c/a.c:1.,low,high);

      double zc=X.c>0 ? std::clamp(Y.c/X.c,low,high) : z;
      double dF=r.c*(2*a.c*zc+b.c);
      test=c.c+r.c*z*(a.c*z+b.c);
      for(int i=0;i<5;i++){
         double da=a.comp(i),db=b.comp(i),dc=c.comp(i),dr=r.comp(i);
         double y=abs(dc+r.c*z*(da*z+db)+dr*z*(a.c*z+b.c));
         double w=abs(dc)+r.c*z*(abs(da)*z+abs(db))+abs(dr)*z*(abs(a.c)*z+abs(b.c));
         if(smallbranch&&i==2&&base.lo()>=0&&r.c>0)w=.3*r.c*z*(abs(da)*z+abs(db))+r.c*abs(partial.comp(i))+base.c*abs(dr)/r.c;
         double prior=score[i];
         double width[5]={realv(s.m.w),realv(s.x.w),r.w,t.w,realv(s.h.w)*100};
         double dZ=X.c>0 ? (Y.comp(i)-zc*X.comp(i))/X.c : 0;
         double dR=dc+r.c*zc*(da*zc+db)+dr*zc*(a.c*zc+b.c);
         double dad=abs(2*zc*da+db);
         double g=abs(dR+dF*dZ);
         double curv=abs(dZ)*(r.c*dad+abs(a.c*r.c*dZ));
         score[i]=.24*min(y,g)+.035*w+.015*width[i]*width[i]+.000001*prior;
         score[i]+=.15*min(min(abs(dZ*dF),curv),w+abs(test)*.2);
         if(a.lo()<=0)score[i]+=abs(da)*max(.01,r.c*z*z);
         if((i==1||i==3)&&X.c<.0002){double f=std::min(1.,X.c/.0002);if(i==1||realv(tt.l)>.99)score[i]*=f+.00000001;}
         if(i==0)score[i]+=4.*realv(s.m.w)*realv(s.m.w);
         if(i==4)score[i]+=.15*width[4]*width[4];
         if(realv(s.m.c)>.80 && realv(s.xi.h)<.0004 && z>0. && z<250.){
            double u=Y.comp(3),v=X.comp(1),g0=Y.comp(i)-z*X.comp(i);
            double yD=r.c*(a.comp(1)*z*z+b.comp(1)*z)+c.comp(1);
            double tD=r.c*(a.comp(3)*z*z+b.comp(3)*z)+c.comp(3);
            double lambda=(z*v*yD-u*tD)/(u*u+z*z*v*v+1.e-80);
            double agg=r.c*(da*z*z+db*z)+dc+dr*z*(a.c*z+b.c)+lambda*g0;
            score[i]=.24*abs(agg)+.035*w+.000001*prior;
            if(i==0)score[i]+=4.*realv(s.m.w)*realv(s.m.w);
            if(i==4)score[i]+=.15*width[4]*width[4];
            if(i==2)score[i]+=1.*r.w*r.w;
            if(i==3)score[i]+=1.*t.w*t.w*.05;
         }
         if(i==2&&smallbranch&&rr.l==0&&realv(rr.h)<1.e-4)score[2]=std::min(score[2],realv(rr.h)*realv(rr.h));
      }
       };
   score_step(View(f.a),View(f.b),View(f.c),View(r),View(t),View(base),View(partial),View(s.x),View(s.h*(1-square(t))));
    } catch (const Retry&) {
        ++retries;
        score[3]+=3*realv(tt.h-tt.l);
    }
    if (depth>=112 || nodes>2000000) {
        cerr<<"Undecided cell "<<tile.id<<" depth "<<depth<<" nodes "<<nodes
            <<" retries "<<retries<<" value "<<test;
        for (I i:box) cerr<<" ["<<realv(i.l)<<","<<realv(i.h)<<"]";
        cerr<<endl;
        return false;
    }
    int k=-1;
    double best=-1;
    for (int j=0;j<5;++j) {
        I b=box[j];
        if (b.l<cen(b) && cen(b)<b.h && score[j]>best) {best=score[j];k=j;}
    }
    if (k<0) return false;
    Box left=box;
    Z mid=cen(box[k]);
    left[k].h=mid;
    box[k].l=mid;
    return rec(tile,left,depth+1) && rec(tile,box,depth+1);
}
int main(int argc,char** argv) {
    require(argc==2);
    coefficients::read(argv[1]);
    Tile tile(cin);
    Box initial;
    initial.fill(I(0,S));
    if (!rec(tile,initial,0) || nodes+1!=2*leaves) return 1;
    cout<<tile.id<<" "<<nodes<<" "<<leaves<<" "<<pruned<<" "<<maxdep<<" "<<retries<<endl;
}
