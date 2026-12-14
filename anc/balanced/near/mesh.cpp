#include "angular.hpp"

struct Table {
    int N,b;
    vector<vector<I>> rows;
    Table(int n,int d):N(n),b(d),rows(2*n+1){}
    void append(int i,I height){
        auto &r=rows.at(i+N);
        must(0<=height && height<=D && (r.empty() || r.back()>=height),"table shape");
        r.push_back(height);
    }
    void read(const string &file){
        ifstream f(file);
        for(int i=-N;i<=N;++i) for(int j=0;j<=min(b,N-abs(i));++j){
            I val;
            must(bool(f>>val) && 0<=val && val<=D/4,"missing or invalid knot");
            append(i,val*4);
        }
        f>>ws;
        must(f.eof() && knot(-N,0)==0 && knot(N,0)==0);
    }
    I knot(int i,int j) const{
        must(-N<=i && i<=N && 0<=j && j<=b);
        return rows.at(i+N).at(min(j,N-abs(i)));
    }
    // Multiply the optimal barycentric value by H. The free coefficient
    // q denotes H times the mass of the upper right corner.
    I face(int i,int j,I r,I s) const{
        must(0<=r && r<=H && 0<=s && s<=H && j<b);
        must(abs(i)+j<=N && abs(i+1)+j<=N);
        I lo=max(I(0),r+s-H),hi=min(r,s);
        if(abs(i)+j==N) lo=max(lo,s);       // upper left forbidden
        if(abs(i+1)+j==N) hi=0;              // upper right forbidden
        must(lo<=hi,"outside a physical triangle");
        auto value=[&](I q) {
            return (H-r-s+q)*knot(i,j)+(r-q)*knot(i+1,j)
                  +(s-q)*knot(i,j+1)+q*knot(i+1,j+1);
        };
        return max(value(lo),value(hi));
    }
    I half(int i,int j) const{
        I exact=-1;
        for(int a=below(i-1,2);a<=below(i,2);++a) {
            if(a< -N || a>=N || i-2*a>2) continue;
            for(int t=max(I(0),above(j-2,2));t<=min(I(b-1),below(j,2));++t) {
                if(t+max(abs(a),abs(a+1))>N) continue;
                I val=face(a,t,(i-2*a)*H/2,(j-2*t)*H/2);
                must(exact<0 || exact==val,"grid discrepancy");
                exact=val;
            }
        }
        must(exact>=0);
        return exact;
    }
    void join(const Table &f,const Table &c){
        must(N==2*c.N && f.N==N && f.b==16 && b==32);
        for(int i=-N;i<=N;++i) for(int j=0;j<=min(b,N-abs(i));++j){
            I old=c.half(i,j);
            if(j<=16) must(old<=H*f.knot(i,j),"gluing inequality");
            append(i,j<16?f.knot(i,j):below(old,H));
        }
    }
};

struct Vertex {
    Three weights;
    I r,s;
};
using Row=array<I,5>;
using Square=array<Row,4>;
// Cramer's rule, taking column 'replace' from the right hand side.
I determinant(const Square &m,int replace=4) {
    array<int,4> order={0,1,2,3};
    I result=0;
    do {
        I product=1;
        for(int i=0;i<4;++i){
            product*=m[i][order[i]==replace?4:order[i]];
            for(int j=0;j<i;++j) if(order[j]>order[i]) product=-product;
        }
        result+=product;
    } while(next_permutation(order.begin(),order.end()));
    return result;
}
const vector<Vertex>& vertices(Three U,Three V,Three B) {
    // Variables are barycentric coordinates 1 and 2, and twice the two
    // residual child influences. All coefficients are small integers.
    must(*max_element(B.begin(),B.end())-*min_element(B.begin(),B.end())<=2);
    for(auto &x:B) x=min(x,I(4));
    int id=0;
    for(auto v:{U,V,B}) for(I x:v){
        must(0<=x && x<=4);
        id=5*id+int(x);
    }
    static map<int,vector<Vertex>> cache;
    auto &out=cache[id];
    if(!out.empty()) return out;
    auto cap=[](Three values,I u,I v){
        return Row{values[0]-values[1],values[0]-values[2],u,v,values[0]};
    };
    Row ineq[]={{-1,0,0,0,0},{0,-1,0,0,0},{1,1,0,0,1},{0,0,-1,0,0},
                {0,0,0,-1,0},cap(U,1,0),cap(V,0,1),cap(B,1,1)};
    set<Row> unique;
    for(int mask=0;mask<256;++mask) if(__builtin_popcount(mask)==4){
        Square basis{};
        int r=0;
        for(int i=0;i<8;++i) if(mask&(1<<i)) basis[r++]=ineq[i];
        I den=determinant(basis);
        if(!den) continue;
        Four x{};
        for(int j=0;j<4;++j) x[j]=determinant(basis,j)*(den<0?-1:1);
        den=abs(den);
        bool ok=true;
        for(auto &c:ineq){
            I v=0;
            for(int j=0;j<4;++j) v+=c[j]*x[j];
            if(v>den*c[4]) ok=false;
        }
        if(!ok) continue;
        Row w={den-x[0]-x[1],x[0],x[1],x[2],x[3]};
        for(int j=0;j<5;++j){
            I d=den*(j<3?1:2);
            must(w[j]>=0 && (H*w[j])%d==0,"inexact polytope projection");
            w[j]=H*w[j]/d;
        }
        unique.insert(w);
    }
    must(!unique.empty() && unique.size()<=70);
    for(const auto &w:unique) out.push_back({{w[0],w[1],w[2]},w[3],w[4]});
    return out;
}
struct Supports {
    static constexpr int size=4;
    using Prices=array<I,size>;
    static constexpr int percent[size]={0,20,35,50};
    int N;
    vector<I> J;
    array<vector<array<Prices,4>>,8> row;
    static I knot(I i){
        must(abs(i)<=96);
        Big v=Big(D/64)*4473*19993*(96*96-i*i)*(7*i*i-14*96*i);
        return 64*below(v,I(100000)*20000*20*96*96*96*96);
    }
    void load(const string& tmp,int n) {
        N=n;
        J.resize(2*n+1);
        ifstream f(tmp+"/heat"+to_string(n));
        auto read=[](ifstream &s,Prices &v){
            for(auto &z:v) must((s>>z) && -D<=z && z<=D,"invalid heat entry");
        };
        for(int i=0;i<=2*n;++i){
            I t;
            must(bool(f>>t));
            int d=n/96,k=i/d-96,u=i%d;
            I expected=u?(d-u)*knot(k)+u*knot(k+1):d*knot(k);
            must(expected%d==0 && expected/d==t,"affine correction");
            J[i]=t;
        }
        if(n>=384) for(int k=n==768?0:8;k<16;k+=2){
            auto &nodes=row[k/2];
            nodes.resize(2*n+1);
            for(int i=k-n;i<=n-k;++i){
                int panel,index;
                must((f>>panel>>index) && panel==k && index==i,"invalid heat panel");
                for(auto &v:nodes[n+i]) read(f,v);
            }
        }
        f>>ws;
        must(f.eof() && J.front()==0 && J[n]==0 && J.back()==0);
    }
    I bias(int i,I rem,bool upper=false) const{
        must(0<=rem && rem<=H);
        I v=(H-rem)*J.at(N+i)+rem*J.at(N+i+1);
        return upper?above(v,H):below(v,H);
    }
    I eval(int panel,int band,int gamma,int i,I rem,I x) const {
        must(0<=band && band<4 && 0<=gamma && gamma<size && 0<=rem && rem<=H);
        int k=2*panel;
        must(N>=384 && (N==768?0:8)<=k && k<16 && k*H<=x && x<=(k+2)*H);
        must(k+max(abs(i),abs(i+1))<=N);
        const auto &nodes=row.at(panel);
        I y=(H-rem)*nodes.at(i+N)[band][gamma]+rem*nodes.at(i+1+N)[band][gamma];
        return below(y,H)-fracHi(x*percent[gamma],100*N*H);
    }
};

struct Cell {
    int i,j,d,e,n;
    const Table &f,&a;
    const Supports &heat;
    Three m,x,target,parent;
    I minx,maxx,leftCap,rightCap;
    int prices;
    Three reserves[Supports::size+1];
    inline static I triangles=0,direct=0,fast=0,polys=0,twos=0,mixes=0,jumps=0;
    Cell(int i0,int j0,const Table &f0,const Table &a0,const Supports &p):
        i(i0),j(j0),n(f0.N),f(f0),a(a0),heat(p) {}
    bool hasHeat(int band){
        for(int g=0;g<prices;++g){
            bool cert=true;
            for(int r=0;r<3;++r){
                I margin=heat.eval(j/2,band,g,i,m[r]-H*i,x[r])-target[r];
                if(band==0) reserves[g+1][r]=margin;
                if(margin<0) cert=false;
            }
            if(cert) return true;
        }
        return false;
    }
    One direction(I meanHeight) const{
        I xc=fracLo(x[0]+x[1]+x[2],3*n*H);
        return One(xc,meanHeight,fracLo(2*i+1,2*n));
    }
    I margin(const One& rule,I M,I X,I U,I V,int k,int l,I goal,I bias) const{
        I t=M-X-d*H,w=M+X-e*H;
        I fa=below(a.face(d,k,t,U),H);
        I fb=below(a.face(e,l,w,V),H);
        return rule.eval(fracLo(X,n*H),fa,fb,bias,heat.bias(d,t),heat.bias(e,w))-goal;
    }
    bool saturated(){
        I sum=0;
        for(int r=0;r<3;++r) {
            I t=m[r]-x[r]-d*H;
            sum+=(H-t)*a.knot(d,j)+t*a.knot(d+1,j);
        }
        One rule=direction(below(sum,3*H));
        if(rule.split) for(int t=0;t<3;++t) if(hasHeat(1+t)) rule.covered[t]=true;
        Three gaps{};
        for(int r=0;r<3;++r) {
            I t=m[r]-x[r]-d*H,w=m[r]+x[r]-e*H;
            I ax=fracLo(x[r],n*H),ja=heat.bias(d,t),jb=heat.bias(e,w);
            must(x[r]%H==0 || (2*x[r])%H==0);
            int total=int(2*x[r]/H);
            I current=numeric_limits<I>::max();
            for(int k=0;k<=total;++k){
                I A=below((H-t)*a.knot(d,k)+t*a.knot(d+1,k),H);
                I B=below((H-w)*a.knot(e,total-k)+w*a.knot(e+1,total-k),H);
                current=min(current,rule.eval(ax,A,B,parent[r],ja,jb)-target[r]);
            }
            gaps[r]=current;
        }
        if(*min_element(gaps.begin(),gaps.end())>=0) return true;
        for(int p=0;p<=prices;++p) if(mixture(gaps.data(),reserves[p].data(),3)) return true;
        return false;
    }
    I bound(int b,int cap,I t) const{
        auto get=[&](int p){
            int sign=1;
            if(abs(p)>n){
                must(abs(p)==n+1);
                p=p<0?-n+1:n-1;
                sign=-1;
            }
            return sign*(cap<0?heat.J.at(n+p):f.knot(p,cap));
        };
        I r=get(b),s=get(b+1),v=get(b+2);
        must(0<=t && t<=2*H);
        if(r+v>2*s){
            if(!v) return below(s*(2*H-t),H);
            return s+below((v-r)*(t-H),2*H);
        }
        return s+below((t-H)*(t>H?v-s:s-r),H);
    }
    bool polytope(const One &one,int k,int l,const Three &u,const Three &v){
        ++polys;
        Three cap{};
        for(int b=0;b<3;++b){
            must(4*x[b]%H==0);
            cap[b]=4*x[b]/H-2*(k+l);
        }
        const auto &list=vertices(u,v,cap);
        const auto count=list.size();
        I first[70],second[70];
        Family family[70];
        I bias[70],goal[70],xx[70],mm[70];
        bool good=true;
        for(size_t r=0;r<count;++r){
            const auto &p=list[r];
            auto lift=[&](const Three &a){
                I t=0;
                for(int h=0;h<3;++h)t+=p.weights[h]*a[h];
                must(t%H==0);
                return t/H;
            };
            I X=xx[r]=lift(x),M=mm[r]=lift(m);
            I U=k*H+p.r,V=l*H+p.s;
            must(U+V<=2*X && U>=0 && V>=0 && abs(M-X)+U<=n*H && abs(M+X)+V<=n*H);
            goal[r]=above(f.face(i,j,M-i*H,X-j*H),H);
            bias[r]=heat.bias(i,M-i*H,true);
            first[r]=margin(one,M,X,p.r,p.s,k,l,goal[r],bias[r]);
            if(first[r]<0) good=false;
        }
        if(good) return true;
        if(n!=96) return false;
        ++twos;
        int top=int(2*maxx/H);
        int j0=min(n,2*k+2),j3=min(n,2*l+2);
        int caps[]={j0,min(j0,top+1-k+l),min(j3,top+1+k-l),j3};
        int lower[]={d-k-1,d+k,e-l-1,e+l};
        Three costs{},weights{};
        for(size_t r=0;r<count;++r){
            I X=xx[r],M=mm[r],U=k*H+list[r].r,V=l*H+list[r].s;
            I means[]={M-X-U,M-X+U,M+X-V,M+X+V};
            auto &w=family[r];
            w.lengths(X,U,V,n*H);
            for(int b=0;b<4;++b){
                must(0<=caps[b] && caps[b]<=n);
                I offset=means[b]-H*lower[b];
                w.f[b]=bound(lower[b],caps[b],offset);
                w.j[b]=bound(lower[b],-1,offset);
                if(b<3){
                    costs[b]+=w.f[b];
                    weights[b]+=w.L[b];
                }
            }
        }
        Two two(costs,weights);
        for(int variant=0;variant<2;++variant){
            bool alone=true;
            for(size_t r=0;r<count;++r){
                second[r]=two.eval(family[r],bias[r],variant)-goal[r];
                if(second[r]<0) alone=false;
            }
            if(alone || mixture(first,second,count)){
                mixes+=!alone;
                jumps+=variant;
                return true;
            }
        }
        return false;
    }
    bool sweep() {
        const int low=int(2*minx/H);
        for(int k=0;k<=min(int(leftCap),low);++k) {
            Three u{},v{};
            I trial=0;
            for(int r=0;r<3;++r){
                I y=abs(m[r]-x[r]);
                must((2*y)%H==0);
                u[r]=min(I(2),2*(n-k)-2*y/H);
                must(u[r]>=0);
                trial+=a.face(d,k,m[r]-x[r]-d*H,u[r]*H/4);
            }
            One one=direction(below(trial,3*H));
            for(int l=min(int(rightCap),low-k);l>=0;--l){
                bool done=true;
                for(int r=0;r<3;++r){
                    I y=abs(m[r]+x[r]);
                    must((2*y)%H==0);
                    v[r]=min(I(2),2*(n-l)-2*y/H);
                    must(v[r]>=0);
                    if(margin(one,m[r],x[r],u[r]*H/2,v[r]*H/2,k,l,target[r],parent[r])<0) done=false;
                }
                if(done) break;
                if(!polytope(one,k,l,u,v)){
                    cerr<<"unresolved N,i,j,k,l "<<n<<" "<<i<<" "<<j<<" "<<k<<" "<<l<<"\n";
                    return false;
                }
            }
        }
        return true;
    }
    bool examine() {
        ++triangles;
        minx=*min_element(x.begin(),x.end());
        maxx=*max_element(x.begin(),x.end());
        must(maxx-minx==H/2 && 2*minx%H==0);
        d=e=n+1;
        for(int r=0;r<3;++r){
            d=min(d,int(below(m[r]-x[r],H)));
            e=min(e,int(below(m[r]+x[r],H)));
            I rem=m[r]-H*i;
            parent[r]=heat.bias(i,rem,true);
            target[r]=above(f.face(i,j,rem,x[r]-j*H),H);
            reserves[0][r]=fracLo(x[r],2*n*H)-max(I(0),parent[r])-target[r];
        }
        leftCap=n-max(abs(d),abs(d+1));
        rightCap=n-max(abs(e),abs(e+1));
        must(min(leftCap,rightCap)>=0);
        for(int r=0;r<3;++r) {
            must(d*H<=m[r]-x[r] && m[r]-x[r]<=(d+1)*H);
            must(e*H<=m[r]+x[r] && m[r]+x[r]<=(e+1)*H);
        }
        prices=n>=384?Supports::size:0;
        if(*min_element(reserves[0].begin(),reserves[0].end())>=0 || hasHeat(0)){
            ++direct;
            return true;
        }
        if(n>96 && min(leftCap,rightCap)*H>=2*maxx && saturated()){
            ++fast;
            return true;
        }
        return sweep();
    }
};
void certify(const Table& f,const Table& a,const Supports& p){
    int n=f.N,base=n==768?0:8;
    Cell::triangles=Cell::direct=Cell::fast=Cell::polys=Cell::twos=Cell::mixes=Cell::jumps=0;
    for(int i=-n;i<n;++i) for(int j=base;j<f.b;++j){
        int count=0;
        // Each corner gives the two halves of a quadrant. Interior
        // multiplicity is one, including in a half-square at the boundary.
        for(int sx:{-1,1}) for(int sy:{-1,1}) for(int axis:{0,1}){
            Cell c(i,j,f,a,p);
            I m=i*H+H/2,x=j*H+H/2;
            c.m={m,m+sx*H/2,m+(axis?sx*H/2:0)};
            c.x={x,x+sy*H/2,x+(axis?0:sy*H/2)};
            bool inside=true;
            for(int r=0;r<3;++r) if(abs(c.m[r])+c.x[r]>n*H) inside=false;
            if(!inside) continue;
            ++count;
            must(c.examine(),"unresolved angular cell");
        }
        int r=n-j-max(abs(i),abs(i+1));
        must(count==(r>0?8:r==0?4:0),"incomplete square");
    }
    must(Cell::triangles==8*(f.b-base)*(2*n-base-f.b),"angular area mismatch");
    cout<<"C N="<<n<<" triangles="<<Cell::triangles<<" direct="<<Cell::direct<<" saturated="<<Cell::fast
        <<" polytopes="<<Cell::polys<<" two="<<Cell::twos<<" blends="<<Cell::mixes
        <<" alternate="<<Cell::jumps<<" unresolved=0"<<endl;
}
int main(int argc,char **argv){
    must(argc==3);
    const string dir(argv[1]),tmp(argv[2]);
    readTangents(tmp);
    must(Ql>0 && Vl>0 && M2u>=D);
    Table old(0,0);
    for(int n:{96,192,384,768}){
        Table f(n,n==96?96:16),a(n,32);
        f.read(dir+"/F"+to_string(n));
        Supports p;
        p.load(tmp,n);
        if(n==96){
            a=f;
            must(f.knot(0,94)>D/2,"strict interior");
            for(int i=94;i<=96;++i)
                must(100*n*(f.knot(i,n-i)+min(I(0),p.J.at(n+i)))>=103*D*(n-i),"right edge");
            cout<<"C balanced knot "<<f.knot(0,94)/4<<"/"<<D/4<<" and edge 103/100"<<endl;
        } else a.join(f,old);
        certify(f,a,p);
        old=f;
    }
    cout<<"C angular inequalities complete"<<endl;
}
