#pragma once
#include "arithmetic.hpp"

// Controls of twice the parent support, before multiplying by the affine
// lower bounds for the two children.
struct Form {
    int degree=0, index=0, denominator=1; // xi=(index+t)/denominator
    Three minus{},plus{},edge{};
    void validate() const {
        must(1<=degree && degree<=2 && index>=0 && index<denominator);
        for(int i=0;i<=degree;++i) must(minus[i]>=0 && plus[i]>=0);
    }
    I eval(I x,I a,I b,I parent,I l,I r) const {
        auto raw=[&](int i,int h) {
            return Big(minus[i])*(denominator*a+h*l)+Big(plus[i])*(denominator*b+h*r)
                  +Big(edge[i])*(x+(edge[i]<0))*denominator-Big(2*D)*h*parent;
        };
        int d=degree+1;
        Big ans=d*raw(0,index);
        for(int i=1;i<=d;++i) {
            Big t=i*raw(i-1,index+1);
            if(i<d) t+=(d-i)*raw(i,index);
            ans=min(ans,t);
        }
        return below(ans,2*d*denominator*D);
    }
};
struct Tangent {
    I lam,delta,b;
    Form form;
    void set(int lane,int den,I k,I d,I t){
        must(1<=k && k<=512 && min(d,t)>=0 && max(d,t)<=256*D);
        delta=d;
        b=t;
        lam=fracLo(k*k,1024);
        auto &f=form;
        f.denominator=den;
        f.index=lane;
        f.degree=2;
        const I n=100000*den;
        for(int i=0;i<=2;++i) {
            I a=4473*(lane+(i>0)),c=4473*(lane+(i>1));
            f.minus[i]=D-above(Big(lam)*a*c,n*n);
            f.plus[i]=D+below(Big(delta)*a*c,n*n);
            f.edge[i]=below(Big(b)*(a*n+c*n+a*c),2*n*n);
        }
        f.validate();
    }
};
// Subdivide [1/32,1/2] into four dyadic intervals with equal
// subdivisions inside each. The last three intervals partition [1/2,1].
constexpr int parts=24, countMid=4*parts, countAll=countMid+3;
constexpr int scale=32*parts;
int step(int i){return 1<<(i/parts);}
int startAt(int i){return (parts+i%parts)*step(i);}
Tangent candidates[countAll][513];
void readTangents(const string &tmp){
    ifstream in(tmp+"/tangents");
    for(int i=0;i<countAll;++i){
        int den=i<countMid?scale/step(i):6;
        int lane=i<countMid?parts+i%parts:3+i-countMid;
        for(int k=1;k<=512;++k){
            I n,l,a,d,t;
            must((in>>n>>l>>a>>d>>t) && n==den && l==lane && a==k,"tangent table");
            candidates[i][k].set(lane,den,k,d,t);
        }
    }
    in>>ws;
    must(in.eof());
}

struct One {
    Form low;
    array<const Form*,3> high{};
    array<bool,3> covered{}; // only set after a full thermal test in Cell::saturated
    array<const Form*,countMid> middle;
    int first=countMid;
    bool split;
    // Directions are proposals only. A single row is used on the
    // whole spatial cell for each noise interval.
    One(I x,I a,I mean) {
        must(x>=0 && x<=D && a>=0 && a<=D && -D<=mean && mean<=D);
        split=Big(x)*19993<Big(a)*4340;
        auto &f=low;
        f.denominator=split?2:1;
        if(split) {
            I r=below(Big(x)*19993*D,20000*a);
            I estimate=clamp(D-timesLo(r,below(Big(195)*mean+7*D,100)),55*D/100,155*D/100);
            auto choose=[&](int i,I z){
                auto score=[&](int h){
                    auto &t=candidates[i][h];
                    return timesLo(z,timesLo(t.delta,estimate)-t.lam)+fracLo(timesLo(t.b,r),D-z/2);
                };
                int left=1,right=512;
                while(left<right){
                    int k=(left+right)/2;
                    if(score(k)<score(k+1)) left=k+1;
                    else right=k;
                }
                return &candidates[i][left].form;
            };
            for(int j=0;j<3;++j)
                high[j]=choose(countMid+j,fracLo(4473*(300+j*100+(j==2?86:68)),60000000));
            if(Big(x)*1000000<Big(a)*120042 && Big(x)*1000000>a){
                while(first && (scale%startAt(first)!=0 ||
                                Big(4473)*startAt(first)*D>Big(scale)*9000*r)){
                    int i=--first;
                    I z=fracLo(4473*startAt(i+1),100000*scale);
                    middle[i]=choose(i,z);
                }
                must(scale%startAt(first)==0);
                f.denominator=scale/startAt(first);
            }
        }
        I zu=above(Zhi,f.denominator),zl=below(Zlo,f.denominator);
        f.degree=1;
        I t=propose(a,x);
        must(0<=t && t<=D);
        I b=betaLo(t);
        I delta=max(I(0),sqLo(max(I(0),D-timesHi(t,t)-timesHi(zu,zu)))-timesHi(C1u,zu));
        I eta=timesHi(M1u,timesHi(C1u,D-b)+fee(t));
        f.minus[0]=f.minus[1]=t;
        f.plus[0]=D;
        f.plus[1]=D+timesLo(zl,delta);
        f.edge[0]=b;
        f.edge[1]=b-timesHi(zu,eta);
        // Every selected list covers [0,1] in order, with exact endpoints.
        int last=1,den=f.denominator;
        auto append=[&](const Form* p) {
            must(p && last*p->denominator==p->index*den,"gap or overlap in row");
            last=p->index+1;
            den=p->denominator;
        };
        for(int i=first;i<countMid;++i) append(middle[i]);
        if(split) for(auto p:high) append(p);
        must(last==den,"missing final noise interval");
        f.validate();
    }
    I eval(I x,I a,I b,I parent,I l,I r) const{
        must(a>=0 && b>=0);
        I margin=low.eval(x,a,b,parent,l,r);
        for(int j=first;j<countMid;++j) margin=min(margin,middle[j]->eval(x,a,b,parent,l,r));
        if(split) for(int j=0;j<3;++j){
            must(high[j]!=nullptr);
            if(!covered[j]) margin=min(margin,high[j]->eval(x,a,b,parent,l,r));
        }
        return margin;
    }
};

struct Family {
    Four f,j;
    Three L,S;
    I mass,bottom;
    void lengths(I x,I u,I v,I n){
        must(u+v<=2*x && u>=0 && v>=0);
        I g=2*x-u-v;
        mass=fracHi(2*x+u+v,2*n);
        L[0]=fracLo(g,2*n)+timesLo(rootTwo,fracLo(u,n));
        L[1]=fracLo(2*x+v-u,2*n);
        L[2]=fracLo(v,n);
        S[0]=fracHi(g+4*u,2*n);
        S[1]=fracHi(2*x+v-u,2*n);
        S[2]=fracHi(v,n);
        bottom=timesLo(sqLo(D/2),fracLo(g+4*u,2*n));
    }
};

struct Two {
    Four start{},end[2]{};
    Three beta,loss;
    I mu=0;
    Two(const Three &weights,const Three &lengths){
        Four gain{};
        Four penalty={0,E1u,E1u,Pu};
        start[3]=D;
        for(int i=0;i<3;++i){
            I t=max(penalty[i],propose(weights[i],lengths[i]));
            must(t>=penalty[i] && t<=D);
            start[i]=t;
            beta[i]=betaLo(t);
            loss[i]=timesHi(M2u,(i?fee:doubleFee)(t));
            I h=max(I(0),D-timesHi(t,t)-(i?Pu:2*Pu));
            gain[i?3:2]+=sqLo(timesLo(Ql,h));
        }
        for(int i=0;i<4;++i)
            end[0][i]=start[i]-penalty[i]+timesLo(Zlo,gain[i]);
        mu=below(Big(61)*beta[0],100);
        auto jump=[&](I t){
            I rad=max(I(0),D-timesHi(start[0],start[0])-2*Pu-timesHi(t,t));
            return sqLo(timesLo(2*Ql,rad))-timesHi(Zhi,t);
        };
        if(jump(mu)<0) mu=0;
        must(mu<=beta[0] && jump(mu)>=0);
        gain[1]=gain[2]=jump(mu)/2;
        for(int i=0;i<4;++i){
            end[1][i]=start[i]-penalty[i]+timesLo(Zlo,gain[i]);
            must(start[i]>=0 && end[0][i]>=0 && end[1][i]>=0);
        }
    }
    I eval(const Family &a,I parent,int jump) const{
        Big edges=0,cost=Big(M2u)*a.mass;
        for(int i=0;i<3;++i){
            edges+=Big(beta[i])*((jump && i==0)?a.bottom:a.L[i]);
            cost+=Big(loss[i])*a.S[i];
        }
        Big row[2][2];
        Big slope=Big(Vl)*below(edges)-cost;
        if(jump) slope+=Big(mu)*(a.L[1]+a.L[2])/2;
        Big change=Big(slope<0?Zhi:Zlo)*below(slope);
        for(int r=0;r<2;++r){
            for(int h=0;h<2;++h){
                Big v=edges+r*change-Big(4*D)*h*parent;
                for(int i=0;i<4;++i)
                    v+=Big(r?end[jump][i]:start[i])*(a.f[i]+h*a.j[i]);
                row[r][h]=v;
            }
        }
        return below(min({2*row[0][0],row[1][0]+row[0][1],2*row[1][1]}),8*D);
    }
};
