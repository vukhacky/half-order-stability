// Induction base. Enumerate filters from high weight to low weight.
// At each step test only immediate successors, with no precomputed list of filters.
#include "../interval.hpp"
using Mask=__uint128_t;
using Hist=array<unsigned char,8>;
using Coef=array<W,9>;
using Counts=map<Hist,int>;
constexpr Z S=Z(1)<<48;
constexpr int bins[]={1,7,21,35,35,21,7,1};
array<Coef,129> coeff;
Mask successors[128],layers[128][8],dict;
int order7[128],cost[128],bandNum;
Z pLo,pHi;
long visited=0,excluded=0,tested=0,nodes=0,leaves=0,depth=0;
long sensitive[4]={};
W least=W(1000)*S;
int card(Mask a){return popcount(uint64_t(a))+popcount(uint64_t(a>>64));}
Mask bit(int i){return Mask(1)<<i;}
Z lowerRoot(Z a){
    require(0<=a&&a<=S);
    W v=W(a)*S;
    double seed=sqrt(double(v));
    require(seed>=0 && seed<double(Z(1)<<50));
    Z t=Z(seed);
    while(W(t)*t>v)--t;
    while(W(t+1)*(t+1)<=v)++t;
    require(0<=t&&t<=S&&W(t)*t<=v&&v<W(t+1)*(t+1));
    return t;
}
// Nonnegative arguments only.
Z times(Z a,Z b){return Z(W(a)*b>>48);}
W kernel(const Coef &c,Z r,Z k){
    W v=0;
    for(int i=8;i>0;--i)v=c[i]+((v*r)>>48);
    // k+v clipped below at zero by concavity and the zero endpoints.
    return (max(W(0),v+k)*times(r,S-r))>>48;
}
void verify(const Counts &h,int j,Z a,Z b,int n){
    require(n<=20 && a<b);
    ++nodes;
    depth=max(depth,long(n));
    Z den=Z(1000000000000LL)<<n; // validated before narrowing p numerators
    require(0<a&&b<den/2);
    Z p=Z(W(a)*S/den),q=Z(W(den-b)*S/den);
    Z d=lowerRoot(Z(W(b)*S/den)+1)+lowerRoot(q+1)+2-S;
    require(d>0);
    W kap=2*W(S)*S/d;
    require(kap>0&&kap<100*S);
    Z mass[8];
    for(int i=0;i<=7;++i){
        Z r=S;
        for(int k=0;k<7;++k)r=times(r,k<i?p:q);
        mass[i]=r;
    }
    W t=128*coeff[j][0];
    for(const auto &[v,count]:h){
        Z lo=0,hi=S;
        for(int k=0;k<8;++k){
            lo+=mass[k]*(bins[k]-v[k]);
            hi-=mass[k]*v[k];
        }
        require(0<=lo && lo<=hi && hi<=S);
        t+=count*min(kernel(coeff[j],lowerRoot(lo),Z(kap)),
                     kernel(coeff[j],min(S,lowerRoot(hi)+1),Z(kap)));
    }
    W desired=(33<=j && j<=95)?W(128)*(S/4096)*bandNum:0;
    if(t>desired){++leaves;least=min(least,t-desired);return;}
    require(n<20);
    verify(h,j,2*a,a+b,n+1);
    verify(h,j,a+b,2*b,n+1);
}
void scan(int k,Mask A){
    while(k<128 && (successors[order7[k]]&~A))++k;
    if(k<128){
        scan(k+1,A|bit(order7[k]));
        scan(k+1,A);
        return;
    }
    ++visited;
    int j=card(A);
    if(j==0 || j==128 || A==dict)return;
    if(100*(j-64)<-83*64){++excluded;return;}
    for(int t:{32,33,95,96})if(j==t)++sensitive[t==32?0:t==33?1:t==95?2:3];
    ++tested;
    Counts h;
    for(int i=0;i<128;++i){
        Hist v;
        for(int k=0;k<8;++k)v[k]=card(A&layers[i][k]);
        h[v]++;
    }
    verify(h,j,pLo,pHi,0);
}
int main(){
    require(bool(cin>>pLo>>pHi>>bandNum));
    require(0<pLo&&pLo<pHi&&pHi<=50000000000LL&&bandNum>0&&bandNum<=11);
    for(auto &r:coeff)for(auto &v:r){
        Z a,b;
        require(bool(cin>>a>>b));
        require(-(1<<24)<=a&&a<(1<<24)&&0<=b&&b<S);
        v=W(a)*S+b;
    }
    cin>>ws;require(cin.eof());
    for(int i=0;i<128;++i){
        order7[i]=i;
        if(i&1)dict|=bit(i);
        for(int j=0;j<128;++j)layers[i][popcount(unsigned(i^j))]|=bit(j);
        for(int t=0;t<7;++t){
            if((i>>t)&1){cost[i]+=7-t;continue;}
            successors[i]|=bit(i|(1<<t));
            for(int v=t+1;v<7;++v)if((i>>v)&1)
                successors[i]|=bit(i^(1<<t)^(1<<v));
        }
    }
    sort(order7,order7+128,[](int i,int j){return cost[i]>cost[j];});
    scan(0,0);
    require(visited==44315&&tested==44278&&excluded==34);
    require(nodes==2*leaves-tested && least>0 && least<INT64_MAX);
    cout<<"n=7 filters "<<visited<<" outside "<<excluded<<" checked "<<tested
        <<" nodes "<<nodes<<" leaves "<<leaves<<" depth "<<depth
        <<" least excess numerator "<<Z(least)<<" counts for 32 33 95 96";
    require(sensitive[0]==218 && sensitive[1]==238 && sensitive[2]==238 && sensitive[3]==218);
    for(long x:sensitive)cout<<" "<<x;
    cout<<endl;
    return 0;
}
