#include "../brgeo.hpp"
#include "stress.hpp"
#include "pressure.hpp"
#include "flat224.hpp"
#include "tie224.hpp"
#include "deep224.hpp"
#include "skew224.hpp"
#include <vector>
#include <array>
#include <map>
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <tuple>
#include <chrono>
#include <cmath>
#include <thread>
#include <atomic>
#include <functional>
#include <string>
namespace cert {
int threads=1;
template<typename F>void par(int n,F func){
    std::atomic<int> next{0};
    auto runner=[&](){
        int i=0;
        while((i=next.fetch_add(1,std::memory_order_relaxed))<n)func(i);
    };
    std::vector<std::thread> ts;
    for(int i=1;i<threads;i++)ts.emplace_back(runner);
    runner();
    for(auto &t:ts)t.join();
}
using std::array;
using std::vector;
using Time=std::chrono::steady_clock;
static auto start_time=Time::now();
double seconds(){return std::chrono::duration<double>(Time::now()-start_time).count();}
constexpr int outGap=38328;
constexpr i64 disk=221386685;
int currentLevel=4,splitMode=0;
const sections::Stress stress(disk);
const sections::Pressure pressure(disk);
const tie224::Refined& tilted(){
    static const tie224::Refined ptr(disk);
    return ptr;
}
const flat224::Flat aligned(disk);
const slope224::Robust robust(disk);
const tie224::Strong& skew(){
    static const tie224::Strong ptr(disk,robust.cap);
    return ptr;
}
int coarseLimit=1800,fineLimit=8500;
constexpr int CUT=int(wide(disk)*disk*N*N/10000000000000000LL)+1;
int floor_rt(int v){
    int h=0,l=3*N+1;
    require(v>=0);
    while(l-h>1){int m=(h+l)/2;if(sq(m)<=v)h=m;else l=m;}return h;
}
int ceil_rt(int v){return v<=0?0:floor_rt(v-1)+1;}
bool clip(Box &r,bool outside){
    bool sign=r.d<=0;
    if(sign)r=r.reflect();
    auto &[a,b,c,d]=r;
    for(int k=0;k<2;k++) {
        if(a>b || c>d || c>b)return false;
        a=max(a,c); d=min(d,b);
        if(outside){
            if(sq(b)+sq(d)<N*N||sq(a+half)+sq(c+half)>CUT)return false;
            b=min(b,ceil_rt(CUT-sq(c+half))-half);
            d=min(d,ceil_rt(CUT-sq(a+half))-half);
            a=max(a,floor_rt(max(0,N*N-sq(d))));
            c=max(c,floor_rt(max(0,N*N-sq(b))));
        }else{
            if(sq(a)+sq(c)>N*N || 100*a>84*N)return false;
            b=min(min(b,ceil_rt(N*N-sq(c))),(84*N+99)/100);
            d=min(d,ceil_rt(N*N-sq(a)));
        }
    }
    if(a>b || c>d || c>b)return false;
    if(sign)r=r.reflect();
    return true;
}
int jump(const Pose& i,const Pose& j,int l,int h) {
    if(l>h)return 2*turn;
    for(int z=max(-1,(l+Q)/Q-1);z<=5;z++) {
        if(h<z*Q)break;
        int lc=max(0,l-z*Q), hc=min(Q,h-z*Q);
        if(lc>hc)continue;
        int bound=impossible;
        for(int k=0;k<4;k++) {
            int p=(k-z+8)%4;
            bound=min(bound,first(j.w[p]-half,j.w[(p+3)%4]-half,
                                  half-i.w[(k+2)%4],lc,hc));
            p=(k+z+4)%4;
            bound=min(bound,first(i.w[p]-half,i.w[(p+1)%4]-half,
                                  half-j.w[(k+2)%4],lc,hc));
            if(bound==lc)break;
        }
        if(bound<impossible)return bound+z*Q;
    }
    return 2*turn;
}
struct Leaf {
    Box b;
    Pose p;
    int fwd,rev;
    explicit Leaf(const Box& x):b(x),p(x),fwd(extent(x,p)),rev(extent(x.reflect(),Pose(x.reflect()))){}
};
vector<Leaf> states;
int outerdepth=10;
struct Triple{int a,b,c,mask;};
struct Matrix{
    int m,n;
    vector<int> data;
    Matrix(int u,int v):m(u),n(v),data(size_t(n)*m){}
    int *operator[](int a){return data.data()+a*n;}
    const int *operator[](int a)const{return data.data()+a*n;}
};
int orient(const Box &a,const Box &b){
    i64 m=min(N*N,a.maxnorm2()),n=min(N*N,b.maxnorm2());
    return m&&n?max(60*deg,ac_lo(m+n-N*N,4*m*n)):60*deg;
}
int composition(const int* a,const int* b,int M){
    int t=4000000;
    for(int k=0;k<M;k++) t=min(t,a[k]+b[k]);
    return t;
}
constexpr int graphBase=20*deg;
struct Packed {
    int n;
    vector<std::uint16_t> data;
    Packed(int m=0):n(m),data(size_t(m)*m){}
    std::uint16_t* operator[](int i){return data.data()+size_t(i)*n;}
    const std::uint16_t* operator[](int i)const{return data.data()+size_t(i)*n;}
} fineGraph;
vector<int> headshift,adjusted;
vector<int> fineValue;
struct Fine {Leaf z;int offset;explicit Fine(Box b):z(b),offset(0){}};
vector<Fine> fine;
vector<vector<int>> slots;
vector<int> offLo,offHi;
int macroDepth=7,thick=3;
int innerDepth=6;
int group_id(Box z){
    int k=int(slots.size());slots.emplace_back();slots.emplace_back();
    states.emplace_back(z);states.emplace_back(z.reflect());
    return k;
}
void layers(Box raw,int h,int gr=-1){
    Box b=raw;if(!clip(b,true))return;
    int w=raw.b-raw.a;
    int wa=CUT-sq(raw.b+half)-sq(raw.d+half);
    int core=sq(raw.a)+sq(raw.c)-N*N;
    if(gr<0 && h>=4 && (h>=macroDepth || (wa>=thick*N*w&&h>=5)||(wa>=6*N*w&&core>=2*N*w)))gr=group_id(b);
    bool split= gr<0||h<6||(h<7&&wa<5*N*N/8)||(h<innerDepth&&core<N*w)||(h<outerdepth&&wa<thick*N*w);
    if(split){
        for(int k=0;k<4;k++)layers(raw.child(k),h+1,gr);
        return;
    }
    require(gr>=0);
    int k=fine.size();
    slots[gr].push_back(k);slots[gr^1].push_back(k^1);
    fine.emplace_back(b);fine.emplace_back(b.reflect());
}
int headgap(const Pose& u,int p){
    int z=2*turn;
    for(int j:slots[p])z=min(z,gap(u,fine[j].z.p)+fine[j].offset);
    return z;
}
int advance(const Pose& u,int p,int l,int h){
    return max(l,jump(u,states[p].p,l-offHi[p],h-offLo[p])+offLo[p]);
}
int retreat(const Pose& u,int p,int l,int h){
    return max(l,jump(states[p].p,u,l+offLo[p],h+offHi[p])-offHi[p]);
}
Matrix outeredges(){
    int tot=0;
    for(int i=0;i<int(slots.size());i++)if(!slots[i].empty()){
        if(tot!=i){slots[tot]=std::move(slots[i]);states[tot]=states[i];}
        ++tot;
    }
    slots.resize(tot);states.erase(states.begin()+tot,states.end());
    int m=fine.size(),n=states.size();
    std::printf("%.2fs fine %d, coarse %d\n",seconds(),m,n);std::fflush(stdout);
    require(m<=20300&&n<3800);
    for(auto& g:slots)require(!g.empty());
    Packed all(m);
    headshift.resize(m);
    for(int i=0;i<m;i+=2){
        auto &q=fine[i].z.p;
        headshift[i]=(q.beta_min+q.beta_max)/2;
        headshift[i^1]=-headshift[i];
    }
    par(m,[&](int i){
        auto &u=fine[i].z;
        for(int j=max(0,i-1);j<m;j++){
            if(i>(j^1))continue;
            auto &v=fine[j].z;
            int a=gap(u.p,v.p,outGap,u.fwd+v.rev);
            a-=headshift[i]-headshift[j]+graphBase;
            require(a>=0);
            all[j^1][i^1]=all[i][j]=std::uint16_t(min(65535,a));
        }
    });
    std::printf("%.2fs fine costs\n",seconds());std::fflush(stdout);
    vector<int>a(m),b(m);
    for(int i=0;i<m;i++)a[i]=(fine[i].z.fwd-fine[i].z.rev)/2;
    for(int k=0;k<20;k++){
        vector<int> tmp(m);
        for(int j=0;j<m;j++)tmp[j]=a[j]-headshift[j];
        par(m,[&](int i){
            auto row=all[i];int v=3*turn;
            for(int j=0;j<m;j++)v=min(v,tmp[j]+int(row[j]));
            b[i]=v+graphBase+headshift[i];
        });
        for(int i=0;i<m;i++)a[i]=(a[i]+b[i])/2-21*deg;
    }
    for(int i=0;i<m;i+=2){
        int d=(a[i]-a[i^1])/2;
        a[i]=d;a[i^1]=-d;
    }
    offLo.resize(n);offHi.resize(n);
    vector<int> potential(n);
    for(int i=0;i<n;i+=2){
        int l=2*turn,h=-2*turn;
        for(int k:slots[i]){l=min(l,a[k]);h=max(h,a[k]);}
        int v=(l+h)/2;
        potential[i]=v;potential[i^1]=-v;
        offLo[i]=l-v;offHi[i]=h-v;offLo[i^1]=v-h;offHi[i^1]=v-l;
    }
    for(int i=0;i<n;i++){
        auto& t=states[i];t.fwd=t.rev=t.p.beta_min=2*turn;t.p.beta_max=-2*turn;
        for(int k:slots[i]){
            int h=fine[k].offset=a[k]-potential[i];
            const auto &p=fine[k].z;
            t.fwd=min(t.fwd,p.fwd-h);t.rev=min(t.rev,p.rev+h);
            t.p.beta_min=min(t.p.beta_min,p.p.beta_min-h);
            t.p.beta_max=max(t.p.beta_max,p.p.beta_max-h);
        }
    }
    Matrix out(n,n);
    vector<int>worst(n,2*turn);
    par(n,[&](int i){
        for(int j=0;j<n;j++){
            int u=2*turn;
            for(int p:slots[i]){
                auto row=all[p];int s=2*turn;
                for(int q:slots[j])s=min(s,int(row[q])-headshift[q]+fine[q].offset);
                u=min(u,s+graphBase+headshift[p]-fine[p].offset);
            }
            out[i][j]=u;
            worst[i]=min(worst[i],u-potential[i]+potential[j]);
        }
    });
    int w=*std::min_element(worst.begin(),worst.end());
    std::printf("%.2fs outer graph %d bound %.4f\n",seconds(),n,double(w)/deg);std::fflush(stdout);
    fineGraph=std::move(all);
    return out;
}
struct Reweight {
    vector<int> val,con;
    Matrix diff{0,0};
    void prep(const Matrix& out) {
        int M=out.n;
        val.resize(M);con.resize(M);
        for(int j=0;j<M;j+=2){
            val[j]=(states[j].p.beta_min+states[j].p.beta_max)/2;
            val[j^1]=-val[j];
        }
        vector<int> a=val,b(M);
        for(int k=0;k<12;k++){
            par(M,[&](int i){b[i]=composition(out[i],a.data(),M);});
            for(int i=0;i<M;i++)a[i]=b[i]-42*deg;
        }
        for(int i=0;i<M;i+=2){
            val[i]=(a[i]-a[i^1])/2;val[i^1]=-val[i];
        }
        diff=Matrix(M,M);
        par(M,[&](int i){con[i^1]=composition(out[i],val.data(),M);});
        par(M,[&](int i){for(int j=0;j<M;j++)diff[i][j]=out[i][j]-val[i]-con[j];});
        require(*std::min_element(diff.data.begin(),diff.data.end())>=0);
        std::printf("%.2fs potential\n",seconds());std::fflush(stdout);
    }
    void transition(const Matrix& c,Matrix& d,const vector<int>& rows,bool debug=false)const{
        const int M=c.n,block=128,nb=(M+block-1)/block;
        std::atomic<long long> used{0};
        par(int(rows.size()),[&](int id){
            int i=rows[id];int *v=d[i];
            vector<int> x(M);
            int least=3*turn;
            for(int j=0;j<M;j++)least=min(least,x[j]=c[i][j]+val[j]);
            std::fill_n(v,M,3*turn);
            vector<int> mx(nb,3*turn);
            int num=0;
            int cut=0;
            int maxVal=3*turn;
            for(int width=0;cut<=maxVal-least;width++){
                const int next=width==0?1:(deg/8)<<(width-1);
                for(int j=0;j<M;j++){
                    const int p=x[j];
                    if(p<least+cut||p>=least+next||p>=maxVal)continue;
                    const int *w=diff[j];
                    for(int t=0;t<nb;t++)if(mx[t]>p){
                        ++num;
                        int l=t*block,h=min(M,l+block);
                        for(int k=l;k<h;k++)v[k]=min(v[k],p+w[k]);
                    }
                }
                maxVal=-3*turn;
                for(int t=0;t<nb;t++){
                    if(mx[t]>=least+cut){
                        int q=-3*turn;
                        for(int k=t*block;k<min(M,t*block+block);k++)q=max(q,v[k]);
                        mx[t]=q;
                    }
                    maxVal=max(maxVal,mx[t]);
                }
                cut=next;
                require(width<=20);
            }
            for(int k=0;k<M;k++)v[k]+=con[k];
            used.fetch_add(num,std::memory_order_relaxed);
        });
        if(debug)std::printf("%.3fs step %.5f of full\n",seconds(),double(used)/(nb*M)/c.m);
    }
} norm;

constexpr int packBits=5,packLen=1<<packBits;
vector<std::uint16_t> bins;
int nblocks=0;
void packRows(){
    int F=fine.size();
    nblocks=(F+packLen-1)/packLen;
    bins.resize(size_t(F)*nblocks,65535);
    fineValue.resize(F);
    for(int i=0;i<int(states.size());i++)for(int q:slots[i])fineValue[q]=norm.val[i]+fine[q].offset;
    par(F,[&](int i){
        auto *row=fineGraph[i],*block=bins.data()+size_t(i)*nblocks;
        for(int j=0;j<F;j++){
            int x=int(row[j])+headshift[i]-headshift[j]-fineValue[i]+fineValue[j];
            require(x>=0);
            row[j]=std::uint16_t(min(65535,x));
            auto &u=block[j>>packBits];u=min(u,row[j]);
        }
    });
}
struct Link { int shortest[5]{}; int jobs[2]{}; };
Matrix fm[8]={{0,0},{0,0},{0,0},{0,0},{0,0},{0,0},{0,0},{0,0}};
vector<array<int,6>> separation;
void addprofiles(const Matrix& out){
    const int m=out.n;
    separation.resize(m);
    const auto& v=norm.val;
    int cut[4]={-46*deg,-30*deg,-18*deg,12*deg};
    for(int t=0;t<3;t++){
        vector<int> left(m,3*turn),right(m,3*turn),witness;
        for(int j=0;j<m;j++){
            int b=(states[j].p.beta_min+states[j].p.beta_max)/2;
            if(cut[t]<=b&&b<cut[t+1])witness.push_back(j);
        }
        require(!witness.empty());
        for(int i=0;i<m;i++)for(int j:witness)left[i]=min(left[i],out[i][j]+v[j]);
        for(int i=0;i<m;i++)for(int j=0;j<m;j++)right[j]=min(right[j],out[i][j]-left[i]);
        for(int i=0;i<m;i++){
            separation[i][2*t]=left[i^1];
            separation[i][2*t+1]=right[i];
        }
    }
}
struct Groups {
    int B;
    vector<int> idx;
    Matrix w,all;
    Groups(const Matrix& a,int parts=24,int bands=3)
        :B(parts*2*bands),idx(a.m),w(B,B),all(B,0) {
        std::fill(w.data.begin(),w.data.end(),2*turn);
        std::fill(all.data.begin(),all.data.end(),2*turn);
        for(int i=0;i<a.m;i+=2){
            auto &b=states[i].b;
            auto &p=states[i].p;
            int t=min(parts-1,parts*((p.beta_min+p.beta_max)/2)/H);
            t=max(0,t);
            double x=(b.a+b.b)*0.5/N,y=(b.c+b.d)*0.5/N;
            double d=2.21386685-std::sqrt((x+.5)*(x+.5)+(y+.5)*(y+.5));
            int k=d<.02?0:d<.08?1:d<.25?2:3;
            int g=min(k,bands-1)*parts+t;
            idx[i]=g*2;idx[i^1]=g*2+1;
        }
        for(int i=0;i<a.m;i++){
            int u=idx[i];int* t=w[u];
            const int* row=a[i];
            for(int j=0;j<a.m;j++){int x=row[j]-norm.val[i]+norm.val[j];t[idx[j]]=min(t[idx[j]],x);}
        }
    }
};
const Groups* compression;
struct Network {
    struct State{int q,l,r;};
    using Slot=vector<State>;
    Slot s[8];
    static constexpr int which[8]={0,0,1,1,2,2,2,2};
    int v[3],lo[3],hi[3];
    int outerCount;
    const Matrix &out;
    const vector<Pose>&pose;
    const vector<int>&val,&rowmin;
    long long ops=0;
    Network(int a,int b,int c,int i,int j,int k,int p,int q,int r,
            const Matrix& M,const vector<Pose>&P,const vector<int>&V,const vector<int>&mm)
    :v{a,b,c},lo{i,j,k},hi{p,q,r},outerCount(M.n),out(M),pose(P),val(V),rowmin(mm){}
    void add(int slot,int x,int l,int r){
        if(l+r<=hi[which[slot]])s[slot].push_back({x,l+val[x],r-val[x]});
    }
    bool inner(){
        for(int z=0;z<6;z++){
            int sl=0,su=0;
            for(int t=0;t<3;t++){
                int i=v[t],j=v[(t+1)%3];
                if(lo[t]>hi[t])return false;
                lo[t]=jump(pose[i],pose[j],lo[t],hi[t]);
                if(lo[t]>hi[t])return false;
                hi[t]=turn-jump(pose[j],pose[i],turn-hi[t],turn-lo[t]);
                if(lo[t]>hi[t])return false;
                sl+=lo[t];su+=hi[t];
            }
            if(sl>turn||su<turn)return false;
            bool changed=false;
            for(int t=0;t<3;t++){
                int h=max(lo[t],hi[t]+turn-su),H=min(hi[t],lo[t]+turn-sl);
                if(h>H)return false;
                if(h!=lo[t]||H!=hi[t])changed=true;
                lo[t]=h;hi[t]=H;
            }
            if(!changed)break;
        }
        return true;
    }
    bool changed=false;
    template<bool rev>bool transfer(int m){
        int i=rev?(m+1)%8:m,j=rev?m:(m+1)%8;
        auto &a=s[i],&b=s[j];
        const int f=which[i],t=which[j];
        const int skip= f==t?0:hi[f];
        const int maxLength= f==t?hi[t]:turn-lo[3-f-t];
        int minTurn=4*turn, minPart=4*turn;
        if(a.empty()||b.empty())return false;
        int ng=compression->B;
        bool exact=a.size()*b.size()<=10000;
        int bins[1024],temp[1024];require(ng<1024);
        if(!exact){
        std::fill_n(temp,ng,3*turn);
        for(auto &X:a){
            int p=X.q^rev;
            int t=compression->idx[p];
            temp[t]=min(temp[t],rev?X.r:X.l);
        }
        std::fill_n(bins,ng,3*turn);
        for(int g=0;g<ng;g++){
            if(temp[g]>=3*turn)continue;
            const int* w=compression->w[g];
            for(int j=0;j<ng;j++)bins[j]=min(bins[j],temp[g]+w[j]);
        }
        }
        int n=0;
        for(auto Y:b){
            int q=Y.q^rev,h=rev?Y.l:Y.r;
            int d=rev?Y.r:Y.l;
            if(h+d>hi[t])continue;
            int B=exact?-3*turn:bins[compression->idx[q]];
            if(B+h>maxLength)continue;
            if(exact){
                int v=3*turn;
                int enough=f==t?d:min(d+skip,turn-hi[3-f-t]-h);
                auto row=out[q^1];
                for(auto X:a){
                    int p=X.q^rev,left=rev?X.r:X.l;
                    int w=row[p^1]-val[p]+val[q];
                    if(f!=t)w=max(w,(rev?X.l:X.r)+d);
                    v=min(v,left+w);
                    if(v<=enough){v=-3*turn;break;}
                }
                B=max(B,v);
                if(B+h>maxLength)continue;
            }
            int next=max(d,B-skip);
            if(next+h>hi[t])continue;
            if(next>d){
                auto &u=pose[rev?v[(t+1)%3]:v[t]];

                int L=rev?retreat(u,Y.q,next+val[Y.q],hi[t]-h+val[Y.q])-val[Y.q]:
                          advance(u,Y.q,next-val[Y.q],hi[t]-h-val[Y.q])+val[Y.q];
                if(L+h>hi[t])continue;
                next=L;
                if(next>d)changed=true;
                if(rev)Y.r=next;else Y.l=next;
            }
            minPart=min(minPart,next+h);
            minTurn=min(minTurn,B+h);
            b[n++]=Y;
        }
        if(!n)return false;
        if(n<int(b.size())){b.resize(n);changed=true;}
        if(minPart>lo[t]){lo[t]=minPart;changed=true;}
        if(f!=t&&hi[3-f-t]>turn-minTurn){hi[3-f-t]=turn-minTurn;changed=true;}
        return true;
    }
    bool trimSlot(int id, int f,int t,const int*P, const int*Q,const int*X,const int*Y){
        int h=hi[f],m=hi[t],n=hi[3-f-t],u=lo[f],v=lo[t],w=lo[3-f-t];
        int lf=2*turn,lt=2*turn,ls=2*turn,hf=-turn,ht=-turn,hs=-turn,nn=0;
        for(auto Z:s[id]){
            const int a=Z.q,b=a^1;
            int fp=Z.l-val[a],rt=Z.r+val[a],ft=P[a],rp=Q[b],fs=X[a],rs=Y[b];
            if(fp+rp>turn||ft+rt>turn||fs+rs>turn||fp+rt>h||fs+rt>turn-v||fp+rs>turn-w)continue;
            int df=fp+rt,dt=ft+rs-turn,ds=fs+rp-turn;
            int uf=2*turn-ft-rp,ut=turn-fs-rt,us=turn-fp-rs;
            int L=max(u,df),M=max(v,dt),N=max(w,ds);
            int H=min(h,uf),J=min(m,ut),K=min(n,us);
            if(L>H||M>J||N>K||L+M+N>turn||H+J+K<turn)continue;
            int left=max(fp,max(fs-K,ft+L-turn)),right=max(rt,max(rs-J,rp+L-turn));
            if(left+right>H)continue;
            if(left>fp)left=advance(pose[this->v[f]],a,left,H-right);
            if(left+right>H)continue;
            if(right>rt)right=retreat(pose[this->v[t]],a,right,H-left);
            if(left+right>H)continue;
            int L0=max(L,turn-J-K), H0=min(H,turn-M-N);
            if(left+right>H0)continue;
            if(id==0||id==2||id==4) {
                int opp=retreat(pose[this->v[f]],a,turn-H0+right,turn-left);
                if(opp>turn-left)continue;
                right=max(right,L0+opp-turn);
            } else if(id==1||id==3||id==7) {
                int opp=advance(pose[this->v[t]],a,turn-H0+left,turn-right);
                if(opp>turn-right)continue;
                left=max(left,L0+opp-turn);
            }
            if(left+right>H0)continue;
            if(left!=fp||right!=rt)changed=true;
            lf=min(lf,max(left+right,turn-J-K));
            lt=min(lt,max(dt,turn-H-K));
            ls=min(ls,max(ds,turn-H-J));
            hf=max(hf,min(uf,turn-M-N));
            ht=max(ht,min(ut,turn-L-N));
            hs=max(hs,min(us,turn-L-M));
            s[id][nn++]={a,left+val[a],right-val[a]};
        }
        if(nn==0)return false;
        int g=3-f-t;
        if(nn!=int(s[id].size())||lf>u||lt>v||ls>w||hf<h||ht<m||hs<n)changed=true;
        lo[f]=max(u,lf);lo[t]=max(v,lt);lo[g]=max(w,ls);
        hi[f]=min(h,hf);hi[t]=min(m,ht);hi[g]=min(n,hs);
        s[id].resize(nn);
        return true;
    }
    bool filter(){
        int firstpos[3]={0,2,4};
        for(int id:{4,5,7,0,1,2,6,3}){
            int f=which[id],t=(f+1)%3,h=(f+2)%3;
            int x=(id-firstpos[f]+8)%8,y=(id-firstpos[t]+8)%8,z=(id-firstpos[h]+8)%8;
            if(!trimSlot(id,f,t,fm[y][v[t]],fm[7-x][v[f]^1],fm[z][v[h]],fm[7-z][v[h]^1]))return false;
        }
        return true;
    }
    using R3=array<int,3>;
    struct Node {int q;R3 l,u;};
    vector<Node> dom[8];
    array<R3,3> gapLo{};
    void fillfull(){
        constexpr int pos[3]={0,2,4};
        for(int slot=0;slot<8;slot++){
            int f=which[slot],t=(f+1)%3;
            dom[slot].reserve(s[slot].size());
            for(auto z:s[slot]){
                int q=z.q;
                Node x{};x.q=q;
                for(int j=0;j<3;j++){
                    int m=(slot-pos[j]+8)%8;
                    x.l[j]=fm[m][v[j]][q]+val[q]-(f<j?turn:0);
                    x.u[j]=(f<j?0:turn)+val[q]-fm[7-m][v[j]^1][q^1];
                }
                x.l[f]=max(x.l[f],z.l);x.u[t]=min(x.u[t],(f==2?turn:0)-z.r);
                dom[slot].push_back(x);
            }
        }
    }
    bool atfine=false;
    // The cache supplies candidate column indices only. Re-evaluate every
    // support using the current source and target domains and the exact row.
    template<bool rev>bool packedpass(int e) {
        int i=rev?(e+1)%8:e,j=rev?e:(e+1)%8;
        auto& a=dom[i]; auto& b=dom[j];
        struct Cost { int q,x,y,z; };
        struct Sub { Cost c; int l,h; };
        struct Residue { int a,b,c; };
        thread_local vector<Sub> blocks;
        thread_local vector<Cost> cells;
        thread_local vector<int> position;
        thread_local vector<Residue> cache[8];
        if(position.size()<fine.size())position.resize(fine.size(),-1);
        if(cache[e].size()<fine.size())cache[e].resize(fine.size(),{-1,-1,-1});
        auto& table=cache[e];
        blocks.clear(); cells.clear();
        int n=int(a.size()),o=graphBase-(e==7?turn:0);
        cells.reserve(n); blocks.reserve(min(n,nblocks));
        for(int k=0;k<n;++k) {
            const auto& x=a[k]; int q=rev?x.q:x.q^1;
            Cost d{q,rev?-x.u[0]:x.l[0],rev?-x.u[1]:x.l[1],rev?-x.u[2]:x.l[2]};
            position[q]=k;
            cells.push_back(d);
            const int key=(q>>packBits);
            if(blocks.empty()||blocks.back().c.q!=key)blocks.push_back({{key,d.x,d.y,d.z},k,k+1});
            else {
                Sub& s=blocks.back(); s.h=k+1;
                s.c.x=min(s.c.x,d.x);s.c.y=min(s.c.y,d.y);s.c.z=min(s.c.z,d.z);
            }
        }
        int k=0;
        Residue previous{-1,-1,-1};
        for(auto y:b) {
            int q=rev?y.q:y.q^1;
            const auto* w=fineGraph[q];
            const auto* bw=bins.data()+size_t(q)*nblocks;
            R3 want,limit;
            for(int t=0;t<3;t++){
                want[t]=rev?-y.u[t]:y.l[t];
                limit[t]=rev?-y.l[t]:y.u[t];
            }
            int a0=3*turn,a1=3*turn,a2=3*turn;
            Residue r{-1,-1,-1};
            auto visit=[&](const Cost& x) {
                int d=int(w[x.q])+o;
                int t0=d+x.x,t1=d+x.y,t2=d+x.z;
                if(t0>limit[0]||t1>limit[1]||t2>limit[2])return;
                if(t0<a0){a0=t0;r.a=x.q;}
                if(t1<a1){a1=t1;r.b=x.q;}
                if(t2<a2){a2=t2;r.c=x.q;}
            };
            auto tryid=[&](int z){
                if(z>=0) {
                    int p=position[z];
                    // A stale position is harmless even in a later network.
                    if(unsigned(p)<unsigned(n) && cells[p].q==z)visit(cells[p]);
                }
            };
            auto trial=[&](Residue hint){
                tryid(hint.a);
                if(hint.b!=hint.a)tryid(hint.b);
                if(hint.c!=hint.a&&hint.c!=hint.b)tryid(hint.c);
                return a0<=want[0] && a1<=want[1] && a2<=want[2];
            };
            if(!trial(table[q])&&!trial(previous)) {
                int bar0=max(want[0],a0),bar1=max(want[1],a1),bar2=max(want[2],a2);
                for(const auto& sub:blocks) {
                    auto u=sub.c;int v=int(bw[u.q])+o;
                    int b0=u.x+v,b1=u.y+v,b2=u.z+v;
                    if(b0>limit[0]||b1>limit[1]||b2>limit[2]||
                        (b0>=bar0&&b1>=bar1&&b2>=bar2))continue;
                    for(int h=sub.l;h<sub.h;h++)visit(cells[h]);
                    if(a0<=want[0]&&a1<=want[1]&&a2<=want[2])break;
                    bar0=max(want[0],a0);bar1=max(want[1],a1);bar2=max(want[2],a2);
                }
            }
            if(a0>=3*turn)continue;
            previous=table[q]=r;
            const R3 c={a0,a1,a2};
            for(int t=0;t<3;t++)if(c[t]>want[t]){
                if(rev)y.u[t]=-c[t];else y.l[t]=c[t];
                changed=true;
            }
            b[k++]=y;
        }
        if(k!=int(b.size()))changed=true;
        b.resize(k); return k!=0;
    }

    template<bool rev>bool sparsepass(int e){
        if(atfine)return packedpass<rev>(e);
        int i=rev?(e+1)%8:e,j=rev?e:(e+1)%8;
        auto& a=dom[i];auto& b=dom[j];
        int k=0;
        for(auto y:b){
            int q=rev?y.q:y.q^1;
            const auto &vv=atfine?fineValue:val;
            const int* w=out[q];
            int o=(rev?-vv[y.q]:vv[y.q])-(e==7?turn:0);
            R3 c;c.fill(3*turn);
            int want[3];
            for(int t=0;t<3;t++)want[t]=rev?-y.u[t]:y.l[t];
            for(const auto &x:a){
                int d=w[rev?x.q:x.q^1]+o+(rev?vv[x.q]:-vv[x.q]);
                int l[3]={d+(rev?-x.u[0]:x.l[0]),d+(rev?-x.u[1]:x.l[1]),d+(rev?-x.u[2]:x.l[2])};
                if(l[0]>(rev?-y.l[0]:y.u[0])||l[1]>(rev?-y.l[1]:y.u[1])||l[2]>(rev?-y.l[2]:y.u[2]))continue;
                c[0]=min(c[0],l[0]);c[1]=min(c[1],l[1]);c[2]=min(c[2],l[2]);
                if(c[0]<=want[0]&&c[1]<=want[1]&&c[2]<=want[2])break;
            }
            if(c[0]>=3*turn)continue;
            for(int t=0;t<3;t++)if(c[t]>want[t]){
                if(rev)y.u[t]=-c[t];else y.l[t]=c[t];
                changed=true;
            }
            b[k++]=y;
        }
        if(k!=int(b.size()))changed=true;
        b.resize(k);return k!=0;
    }
    bool project(int m,bool tighten){
        auto& a=dom[m];
        int f=which[m],t=(f+1)%3;
        int n=0;
        for(int i=0;i<3;i++){
            int j=(i+1)%3;
            gapLo[i][i]=0;gapLo[i][j]=lo[i]-(i==2?turn:0);gapLo[j][i]=(i==2?turn:0)-hi[i];
        }
        R3 coeff,cap;coeff.fill(2*turn);cap.fill(-2*turn);
        auto close=[&](Node &x){
            auto a=x.l,b=x.u;
            bool diff=false;
            for(int i=0;i<3;i++){
                int j=(i+1)%3,k=(i+2)%3;
                x.l[i]=max(a[i],max(a[j]+gapLo[i][j],a[k]+gapLo[i][k]));
                x.u[i]=min(b[i],min(b[j]-gapLo[j][i],b[k]-gapLo[k][i]));
                if(x.l[i]>x.u[i])return false;
                diff|=x.l[i]!=a[i]||x.u[i]!=b[i];
            }
            if(diff)changed=true;
            return true;
        };
        for(auto x:a){
            if(!close(x))continue;
            if(tighten&&m!=5&&m!=6){
                int anchor=(m==0||m==2||m==4)?f:t,q=x.q;
                int step=(anchor==0&&f==2)?turn:0;
                int delta=atfine?fineValue[q]:val[q];
                int l=x.l[anchor]-step-delta,h=x.u[anchor]-step-delta;
                int add=anchor==t?turn:0;l+=add;h+=add;
                int z=atfine?jump(pose[v[anchor]],fine[q].z.p,l,h):advance(pose[v[anchor]],q,l,h);
                if(z>h)continue;
                int u=turn-(atfine?jump(fine[q].z.p,pose[v[anchor]],turn-h,turn-z):retreat(pose[v[anchor]],q,turn-h,turn-z));
                if(z>u)continue;
                if(z!=l||u!=h){
                    changed=true;
                    x.l[anchor]+=z-l;x.u[anchor]+=u-h;
                    if(!close(x))continue;
                }
            }
            for(int i=0;i<3;i++){
                int j=(i+1)%3;
                int shift=i==2?turn:0;
                coeff[i]=min(coeff[i],x.l[i]-x.u[j]+shift);
                cap[i]=max(cap[i],x.u[i]-x.l[j]+shift);
            }
            a[n++]=x;
        }
        if(!n)return false;
        if(n!=int(a.size())){changed=true;a.resize(n);}
        for(int i=0;i<3;i++){
            if(coeff[i]>lo[i]){lo[i]=coeff[i];changed=true;}
            if(cap[i]<hi[i]){hi[i]=cap[i];changed=true;}
            if(lo[i]>hi[i])return false;
        }
        return true;
    }
    bool expand(){
        atfine=true;
        for(int m:{4,5,7,0,1,2,3,6}){
            vector<Node> p;
            size_t n=0;for(const auto& x:dom[m])n+=slots[x.q].size();
            p.reserve(n);
            for(const auto& x:dom[m])for(int a:slots[x.q]){
                Node y{a,x.l,x.u};bool ok=true;
                const auto &o=fine[a].z.p;
                constexpr int at[3]={0,2,4};
                for(int j=0;j<3;j++){
                    int k=(m-at[j]+8)%8,step=which[m]<j?turn:0;
                    const auto &u=pose[v[j]];
                    y.l[j]=max(y.l[j],k*outGap+u.beta_min-o.beta_max+fineValue[a]-step);
                    y.u[j]=min(y.u[j],turn-(7-k)*outGap+u.beta_max-o.beta_min+fineValue[a]-step);
                    if(y.l[j]>y.u[j]){ok=false;break;}
                }
                if(ok)p.push_back(y);
            }
            std::sort(p.begin(),p.end(),[](const Node& a,const Node& b){return a.q<b.q;});
            dom[m].swap(p);
            if(!project(m,true))return false;
        }
        return true;
    }
    int full(int nr){
        if(!atfine)fillfull();
        for(int k=0;k<nr;k++){
            changed=false;
            if(!inner())return 0;
            for(int i:{4,5,6,7,0,1,2,3}){
                if(!sparsepass<false>(i)||!project((i+1)%8,false))return 0;
            }
            if(!inner())return 0;
            for(int i:{4,3,2,1,0,7,6,5}){
                if(!sparsepass<true>(i)||!project(i,true))return 0;
            }
            if(!changed)return 1;
        }
        return 2;
    }
    bool relativeStress(const sections::Pattern &z) const {
        constexpr int oi[8]={3,2,0,9,4,10,5,1},ii[3]={7,6,8};
        flat224::Relative q;
        for(auto &row:q)for(auto& v:row)v={3*turn,-3*turn};
        int ia[3]={0,lo[0],turn-hi[2]},ib[3]={0,hi[0],turn-lo[2]};
        auto shift=[](int a,int b){
            return 2*Q+int(sections::down(i64(a)+b-3*Q,2*Q))*Q;
        };
        for(int i=0;i<3;i++){
            int offset=shift(ia[i],ib[i]);
            for(int j=0;j<3;j++){
                int l=0,h=0;
                if(i==(j+1)%3){l=lo[j]-(j==2?turn:0);h=hi[j]-(j==2?turn:0);}
                if(j==(i+1)%3){l=(i==2?turn:0)-hi[i];h=(i==2?turn:0)-lo[i];}
                q[ii[i]][j]={l-offset,h-offset};
            }
        }
        for(int m=0;m<8;m++){
            for(auto &a:dom[m]){
                int p=a.q;
                int l=atfine?fineValue[p]:val[p]+offLo[p];
                int h=atfine?fineValue[p]:val[p]+offHi[p];
                int offset=shift(a.l[0]-h,a.u[0]-l);
                for(int k=0;k<3;k++)
                    sections::unite(q[oi[m]][k],{a.l[k]-h-offset,a.u[k]-l-offset});
            }
        }
        if(aligned(z,&q)||robust(z,&q))return true;
        if(z[8].angle.a<=tie224::psiQ+10*deg){
            sections::Pattern t;flat224::Relative s;
            constexpr int order[11]={7,3,2,6,0,9,8,4,10,5,1};
            for(int i=0;i<11;i++){t[i]=z[order[i]];s[i]=q[order[i]];}
            return skew()(t,&s);
        }
        return false;
    }

    bool ruledOutByStress() const {
        // Labels A..K in sections::Pattern correspond to
        // outer 2,7,1,0,4,6, inner 1,0,2, outer 3,5.
        constexpr int oi[8]={3,2,0,9,4,10,5,1}, ii[3]={7,6,8};
        constexpr int shift=2*Q;
        sections::Pattern z;
        int a[4]={0,lo[0],turn-hi[2],turn};
        int b[4]={0,hi[0],turn-lo[2],turn};
        for(int i=0;i<3;i++){
            auto w=pose[v[i]].w;
            z[ii[i]].add({-w[2],w[0],-w[3],w[1]},a[i]-shift,b[i]-shift);
        }
        for(int m=0;m<8;m++){
            int f=which[m];auto& y=z[oi[m]];
            if(dom[m].empty()){
                for(auto x:s[m]){
                    int q=x.q;
                    int l=a[f]+x.l-val[q]-offHi[q],h=b[f+1]-x.r-val[q]-offLo[q];
                    if(l<=h)y.add(states[q].b,l-shift,h-shift);
                }
            } else {
                for(const auto &x:dom[m]){
                    int q=x.q;
                    if(atfine)y.add(fine[q].z.b,x.l[0]-fineValue[q]-shift,x.u[0]-fineValue[q]-shift);
                    else y.add(states[q].b,x.l[0]-val[q]-offHi[q]-shift,x.u[0]-val[q]-offLo[q]-shift);
                }
            }
        }
        if(aligned(z)||stress(z))return true;
        if(z[8].angle.a<=tie224::psiQ+10*deg){
            sections::Pattern t;
            constexpr int order[11]={7,3,2,6,0,9,8,4,10,5,1};
            for(int i=0;i<11;i++)t[i]=z[order[i]];
            if(tilted()(t))return true;
        }
        return !dom[0].empty()&&(relativeStress(z)||pressure(z));
    }

    int run(int rounds,bool debug=false){
        for(int r=0;r<rounds;r++){
            if(debug){std::printf("round %d %.2f~%.2f %.2f~%.2f %.2f~%.2f ",r,lo[0]/1024.,hi[0]/1024.,lo[1]/1024.,hi[1]/1024.,lo[2]/1024.,hi[2]/1024.);for(auto &u:s)printf("%d ",int(u.size()));puts("");}
            changed=false;
            if(!inner()||!filter()||!inner())return 0;
            if(r==0&&debug){printf("after filter ");for(auto &u:s)printf("%d ",int(u.size()));puts("");}
            for(int t:{4,5,6,7,0,1,2,3})if(!transfer<false>(t))return 0;
            if(!inner())return 0;
            for(int t:{4,3,2,1,0,7,6,5})if(!transfer<true>(t))return 0;
            if(!changed)return 1;
        }
        return 2;
    }
};
std::map<array<int,4>,int> previous;
struct Cells {
    std::map<array<int,4>,int> idof;
    vector<Box> raw,box;
    vector<Pose> pose;
    vector<Triple> triples;
    vector<Link> links;
    int add(Box b){
        if(b.d<=0){int r=add(b.reflect());return r<0?r:r^1;}
        array<int,4> key={b.a,b.b,b.c,b.d};
        auto it=idof.find(key);
        if(it!=idof.end())return it->second;
        Box z=b;
        if(!clip(z,false))return -1;
        int k=int(raw.size());
        idof[key]=k;
        raw.push_back(b);raw.push_back(b.reflect());
        box.push_back(z);box.push_back(z.reflect());
        pose.emplace_back(z); pose.emplace_back(z.reflect());
        return k;
    }
    void first(int level){
        int step=N>>level;
        for(int i=0;i<N;i+=step)for(int j=0;j<N;j+=step)add({i,i+step,j,j+step});
    }
    int count()const{return box.size();}
    vector<unsigned> index;
    Link& lk(int i,int j){
        unsigned k=index[size_t(i)*count()+j];
        require(k);return links[k];
    }
    void childset(Cells& old,vector<array<int,4>>& child){
        child.resize(old.count());for(auto& t:child)t.fill(-1);
        vector<unsigned char> role(old.count());
        for(auto [a,b,c,m]:old.triples){
            role[a]|=1;role[b]|=2;role[c]|=4;
        }
        for(int j=0;j<old.count();j++)if(role[j]){
            auto q=old.raw[j];
            int w=q.b-q.a,h=q.d-q.c;
            bool sx=true,sy=true;
            if(splitMode==1){
                require(w==h);
                if((role[j]|role[j^1])==1)sy=false;
                if(role[j]==4&&!role[j^1]&&q.c>=N/4)sx=false;
                if(role[j]==4&&!role[j^1]&&q.d<=-N/4)sy=false;
            }else if(splitMode==2){
                require(w==h||w==2*h||h==2*w);
                sx=w>h;sy=h>w;
            }
            require((!sx||w%2==0)&&(!sy||h%2==0));
            int dx=sx?w/2:w,dy=sy?h/2:h,r=0;
            for(int x=q.a;x<q.b;x+=dx)for(int y=q.c;y<q.d;y+=dy){
                require(r<4);child[j][r++]=add({x,x+dx,y,y+dy});
            }
        }
    }
    vector<unsigned char> needed;
    void mark(Cells* old,vector<array<int,4>> &child) {
        int I=count();
        if(I>6600){std::puts("Too many centers");std::exit(2);}
        needed.assign(size_t(I)*I,old?0:21);
        if(!old)return;
        auto markpair=[&](int a0,int b0,int mask){
            for(int a:child[a0])if(a>=0)for(int b:child[b0])if(b>=0){
                needed[a*I+b]|=mask;
                needed[(b^1)*I+(a^1)]|=mask;
            }
        };
        for(auto [a,b,c,ma]:old->triples){
            markpair(a,b,1);markpair(b,a,16);
            markpair(b,c,1);markpair(c,b,16);
            markpair(c,a,4);markpair(a,c,4);
        }
    }
    void calc(int M,const Matrix& out,bool take4){
        int I=count();
        std::printf("%.2fs %d centers, %d states\n",seconds(),I,M);std::fflush(stdout);
        require(take4);
        index.assign(size_t(I)*I,0);
        unsigned cnt=0;
        for(size_t h=0;h<needed.size();h++)if(needed[h])index[h]=++cnt;
        std::printf("active links %u\n",cnt);std::fflush(stdout);
        require(cnt<=9300000);
        links.resize(cnt+1);
        vector<int> oldrow(I,-1), rows;
        std::map<array<int,4>,int> next;
        for(int i=0;i<I;i++){
            auto b=raw[i];
            array<int,4> k{b.a,b.b,b.c,b.d};
            auto it=previous.find(k);
            if(it!=previous.end())oldrow[i]=it->second;
            else rows.push_back(i);
            next[k]=i;
        }
        previous=std::move(next);
        auto allocate=[&](int k){
            Matrix old=std::move(fm[k]);fm[k]=Matrix(I,M);
            for(int i=0;i<I;i++)if(oldrow[i]>=0){
                require(oldrow[i]<old.m && old.n==M);
                std::copy_n(old[oldrow[i]],M,fm[k][i]);
            }
        };
        allocate(0);
        std::printf("new rows %d\n",int(rows.size()));
        vector<int> h(I),g(I);
        par(I,[&](int i){
            int x=4*turn,y=4*turn;
            for(int j=0;j<M;j++){
                int d=oldrow[i]<0?(fm[0][i][j]=headgap(pose[i],j)):fm[0][i][j];
                x=min(x,d+states[j].fwd);y=min(y,d+states[j].p.beta_min);
            }
            h[i]=x;g[i]=y;
        });
        for(int k=1;k<8;k++){
            allocate(k);
            norm.transition(fm[k-1],fm[k],rows,false);
            par(int(rows.size()),[&](int id){int i=rows[id];for(int j=0;j<M;j++){
                int l=max(fm[k][i][j],max(fm[k-1][i][j],k*outGap+pose[i].beta_min-states[j].p.beta_max));
                fm[k][i][j]=k<3?advance(pose[i],j,l,2*turn):l;
            }});
        }
        std::printf("%.2fs transitions\n",seconds());std::fflush(stdout);
        par(I,[&](int i){
          for(int j=0;j<I;j++){
            unsigned bits=needed[i*I+j];
            if(!bits||i>(j^1))continue;
            int* d=lk(i,j).shortest;
            int pre=orient(box[i],box[j]);
            for(int m=2;m<=6;m++)if((bits>>(m-2))&1){
                int z=max(g[i]+g[j^1]+(m-1)*outGap,h[i]+h[j^1]+(m-2)*hArc);
                int lp=m/2,rp=m-1-lp;
                auto both=[&](int u,int v){
                    int ans=4*turn;
                    const int *l=fm[u][i],*r=fm[v][j^1];
                    for(int k=0;k<M;k+=2)ans=min(ans,min(l[k]+r[k+1],l[k+1]+r[k]));
                    return ans;
                };
                z=max(z,both(lp,rp));
                if(lp!=rp)z=max(z,both(rp,lp));
                d[m-2]=gap(pose[i],pose[j],pre,z);
            }
            if(i!=(j^1))lk(j^1,i^1)=lk(i,j);
          }
        });
        std::printf("%.2fs edges\n",seconds());std::fflush(stdout);
    }
    int test(int a,int b,int c,int mask) {
        require(mask==2);
        int now=0;
        const int *f=lk(a,b).shortest,*g=lk(b,c).shortest,*h=lk(c,a).shortest;
        if(f[0]+lk(b,a).shortest[4]>turn)return 0;
        if((mask&2)&&f[0]+g[0]+h[2]<=turn&&g[0]+lk(c,b).shortest[4]<=turn&&h[2]+lk(a,c).shortest[2]<=turn)now|=2;
        return now;
    }
    Matrix initial{0,0},one{0,0},two{0,0};
    static constexpr int K=15;
    using Profile=array<int,K>;
    struct Cut{
        int bound; Profile h;
    };
    struct Path {
        int high=0;const int* row=nullptr;const int* tail=nullptr;
        vector<std::uint16_t> candidates;
        vector<Cut> cuts;
        Profile at(int val)const{
            require(!cuts.empty());
            if(val<cuts.front().bound){Profile a; a.fill(3*turn);return a;}
            if(val>=cuts.back().bound)return cuts.back().h;
            int l=0,r=int(cuts.size())-1;
            while(l+1<r){int m=(l+r)/2;if(val>=cuts[m].bound)l=m;else r=m;}
            return cuts[l].h;
        }
    };
    static constexpr int RAD[6]={1160,1240,1300,1333,1390,1498};
    static int arm(Box o,int r){
        auto ac=[&](int t){return ac_lo(i64(t)*1000,i64(r)*N*r*N);};
        int a=min(ac(o.b-half),ac(-o.c-half)-Q);
        if((o.a+half)*1000<N*r&&o.c<0)a=min(a,ac(-o.a-half)-2*Q);
        return a;
    }
    void strengthen(const Matrix& out){
        const int n=count(),M=states.size();
        vector<Profile> ext(M);
        for(int k=0;k<M;k++){
            ext[k].fill(2*turn);
            for(int a:slots[k])for(int s=0;s<6;s++)ext[k][s]=min(ext[k][s],arm(fine[a].z.b.reflect(),RAD[s])+fine[a].offset);
            ext[k][6]=outGap/2-states[k].p.beta_max;
            ext[k][7]=-norm.val[k];ext[k][8]=norm.con[k];
            for(int t=0;t<6;t++)ext[k][9+t]=separation[k][t];
        }
        for(auto& t:links){t.jobs[0]=t.jobs[1]=-1;}
        vector<array<int,3>> jobs;vector<Path> data;
        auto mark=[&](int i,int j,int m,int lim){
            int& a=lk(i,j).jobs[(m-2)/2];
            if(a==-1){a=int(jobs.size());jobs.push_back({i,j,m});data.emplace_back();}
            data[a].high=max(data[a].high,lim);
        };
        auto get=[&](int i,int j,int m)->const Path&{
            return data[lk(i,j).jobs[(m-2)/2]];
        };
        for(auto [a,b,c,u]:triples) {
            int i=lk(a,b).shortest[0],j=lk(b,c).shortest[0],k=lk(c,a).shortest[2];
            int p=turn-max(j+k,lk(b,a).shortest[4]),q=turn-max(i+k,lk(c,b).shortest[4]),r=turn-max(i+j,lk(a,c).shortest[2]);
            mark(a,b,2,p);mark(b^1,a^1,2,p);
            mark(b,c,2,q);mark(c^1,b^1,2,q);
            mark(c,a,4,r);mark(a^1,c^1,4,r);
        }
        std::printf("Cut jobs %d\n",int(jobs.size()));std::fflush(stdout);
        par(int(jobs.size()),[&](int u){
            auto [i,j,m]=jobs[u];
            auto& p=data[u];
            auto row=fm[0][i];auto f=fm[m-1][j^1];
            vector<std::pair<int,int>> list;
            for(int k=0;k<M;k++){
                int h=row[k]+f[k^1];
                if(h<=p.high)list.emplace_back(h,k);
            }
            std::sort(list.begin(),list.end());
            p.row=row;p.tail=f;
            p.candidates.reserve(list.size());
            for(auto [cost,k]:list)p.candidates.push_back(k);
            Profile prev;prev.fill(3*turn);
            for(auto [h,k]:list){
                bool changed=false;
                for(int s=0;s<K;s++){
                    int v=f[k^1]+ext[k][s];
                    if(v<prev[s]){changed=true;prev[s]=v;}
                }
                if(changed)p.cuts.push_back({h,prev});
            }
            if(p.cuts.empty())p.cuts.push_back({3*turn,prev});
        });
        std::atomic<long long> totops{0};
        const auto &val=norm.val;
        const auto &rowmin=norm.con;
        const Matrix &adjM=out;
        fineValue.resize(fine.size());
        for(int i=0;i<M;i++)for(int q:slots[i])fineValue[q]=val[i]+fine[q].offset;
        adjusted.resize(fine.size());
        for(int i=0;i<int(fine.size());i++)adjusted[i]=fineValue[i]-headshift[i];
        Groups compress(adjM,32,4);
        compression=&compress;
        vector<Triple> ok;
        std::atomic<long long> num{0},it{0},capped{0},initialCount{0},coarseCount{0},skip1{0},skip2{0};
        auto add=[](const Profile& a,const Profile &b){
            int t=-turn;
            for(int j=0;j<7;j++)t=max(t,a[j]+b[j]);
            for(int j=7;j<K;j+=2)t=max(t,max(a[j]+b[j+1],a[j+1]+b[j]));
            return t;
        };
        vector<unsigned char> alive(triples.size(),0);
        par(int(triples.size()),[&](int ii){
            auto [a,b,c,u]=triples[ii];
            int i=lk(a,b).shortest[0],j=lk(b,c).shortest[0],k=lk(c,a).shortest[2];
            int p=turn-max(j+k,lk(b,a).shortest[4]),q=turn-max(i+k,lk(c,b).shortest[4]),r=turn-max(i+j,lk(a,c).shortest[2]);
            auto &ab=get(a,b,2),&ba=get(b^1,a^1,2),&bc=get(b,c,2),&cb=get(c^1,b^1,2),&ca=get(c,a,4),&ac=get(a^1,c^1,4);
            i=max(i,max(ab.cuts[0].bound,ba.cuts[0].bound));
            j=max(j,max(bc.cuts[0].bound,cb.cuts[0].bound));
            k=max(k,max(ca.cuts[0].bound,ac.cuts[0].bound));
            ++num;
            for(int z=0;z<16;z++){
                if(i>p||j>q||k>r||i+j+k>turn||p+q+r<turn)break;
                ++it;
                int ol=i+j+k,ou=p+q+r;
                i=jump(pose[a],pose[b],i,p);j=jump(pose[b],pose[c],j,q);k=jump(pose[c],pose[a],k,r);
                if(i>p||j>q||k>r||i+j+k>turn)break;
                p=turn-jump(pose[b],pose[a],turn-p,turn-i);
                q=turn-jump(pose[c],pose[b],turn-q,turn-j);
                r=turn-jump(pose[a],pose[c],turn-r,turn-k);
                if(i>p||j>q||k>r||p+q+r<turn)break;
                int x=max(max(j+k,turn-p),add(cb.at(q),ca.at(r)));
                int y=max(max(i+k,turn-q),add(ac.at(r),ab.at(p)));
                int w=max(max(i+j,turn-r),add(ba.at(p),bc.at(q)));
                if(x+y+w>2*turn){p=-3*turn;break;}
                p=turn-x;q=turn-y;r=turn-w;
                i=max(i,turn-q-r);j=max(j,turn-p-r);k=max(k,turn-p-q);
                if(ol==i+j+k&&ou==p+q+r)break;
            }
            if(i>p||j>q||k>r||i+j+k>turn||p+q+r<turn)return;
            Network net(a,b,c,i,j,k,p,q,r,adjM,pose,val,rowmin);
            auto addend=[&](int ix,const Path& w,bool rev){
                for(int z:w.candidates){
                    if(w.row[z]+w.tail[z^1]>net.hi[Network::which[ix]])break;
                    if(rev)net.add(ix,z^1,w.tail[z^1],w.row[z]);
                    else net.add(ix,z,w.row[z],w.tail[z^1]);
                }
            };
            addend(0,ab,false);addend(1,ba,true);addend(2,bc,false);addend(3,cb,true);
            addend(4,ca,false);addend(7,ac,true);
            for(int o=0;o<M;o++){
                net.add(5,o,fm[1][c][o],fm[2][a^1][o^1]);
                net.add(6,o,fm[2][c][o],fm[1][a^1][o^1]);
            }
            bool debug=false;
            int survive=net.run(6,debug);
            if(debug)std::printf("debug %d ops %lld\n",survive,net.ops);
            totops+=net.ops;
            if(!survive)return;
            ++initialCount;
            if(net.ruledOutByStress())return;
            size_t size=0;
            for(auto& slot:net.s)size+=slot.size();
            if(currentLevel<=6||size>size_t(coarseLimit)){++skip1;alive[ii]=1;return;}
            survive=net.full(20);
            if(!survive)return;
            ++coarseCount;
            if(net.ruledOutByStress())return;
            size=0;
            for(auto& dom:net.dom)for(auto q:dom)size+=slots[q.q].size();
            if(currentLevel<=7||size>size_t(fineLimit)){++skip2;alive[ii]=1;return;}
            if(!net.expand())return;
            survive=net.full(20);
            if(!survive)return;
            if(net.ruledOutByStress())return;
            if(survive==2)capped++;
            alive[ii]=1;
        });
        for(size_t z=0;z<triples.size();z++)if(alive[z])ok.push_back(triples[z]);
        std::printf("pre %lld coarse %lld kept %lld/%lld ",initialCount.load(),coarseCount.load(),skip1.load(),skip2.load());std::printf("%.2fs cuts %lld => %d, iterations %lld\n",seconds(),num.load(),int(ok.size()),it.load());std::fflush(stdout);
        triples.swap(ok);std::printf("capped %lld ops %lld\n",capped.load(),totops.load());
    }
    void process(const Matrix& out,int mask,Cells* old,vector<array<int,4>> &child) {
        size_t num=0;
        int I=count();
        require(mask==2);
        if(!old){
            for(int a=0;a<I;a++)for(int b=0;b<I;b++)for(int c=0;c<I;c++){
                int m=(b&1)?0:mask;
                if(!m)continue;
                ++num;
                int t=test(a,b,c,m);
                if(t)triples.push_back({a,b,c,t});
            }
        }else{
            for(auto [a0,b0,c0,ma]:old->triples)
                for(int a:child[a0])if(a>=0) for(int b:child[b0])if(b>=0) for(int c:child[c0])if(c>=0){
                    ++num;
                    int t=test(a,b,c,ma&mask);
                    if(t)triples.push_back({a,b,c,t});
                    if(triples.size()>16000000)std::exit(3);
                }
        }
        std::printf("%.2fs tested %lld, left %d\n",seconds(),(long long)num,int(triples.size()));
        if(triples.size()<=135000)strengthen(out);
        else{
            vector<Triple> total,all=std::move(triples);
            for(size_t m=0;m<all.size();m+=115000){
                triples.assign(all.begin()+m,all.begin()+std::min(m+115000,all.size()));
                strengthen(out);
                total.insert(total.end(),triples.begin(),triples.end());
                std::printf("batch %lld left %d\n",(long long)m,int(total.size()));std::fflush(stdout);
            }
            triples.swap(total);
        }
        for(int k:{2}){
            int n=0,mx=0;array<int,6> lo,hi;lo.fill(2*N);hi.fill(-2*N);
            std::array<std::map<int,int>,3> freq;
            Triple best{};
            for(auto [a,b,c,ma]:triples)if(ma&k){
                n++;
                int h=0;
                int slack=turn-lk(a,b).shortest[0]-lk(b,c).shortest[k==1?1:0]-lk(c,a).shortest[k==1?1:2];
                if(slack>=mx){mx=slack;best={a,b,c,ma};}
                for(auto j:{a,b,c}){
                    freq[h/2][j]++;
                    auto y=box[j];
                    lo[h]=min(lo[h],y.a);hi[h]=max(hi[h],y.b);++h;
                    lo[h]=min(lo[h],y.c);hi[h]=max(hi[h],y.d);++h;
                }
            }
            if(!n)continue;
            std::printf("  pattern %d count %d ranges",k==1?233:224,n);
            for(int i=0;i<6;i++){std::printf(" [%.4f,%.4f]",double(lo[i])/N,double(hi[i])/N);if(i&1)std::printf("(%d)",int(freq[i/2].size()));}
            std::printf(" slack %.3f example ",mx/double(deg));
            for(int j:{best.a,best.b,best.c})std::printf(" (%.5f,%.5f)",double(box[j].a+box[j].b)/(2*N),double(box[j].c+box[j].d)/(2*N));
            std::puts("");
        }
        std::fflush(stdout);
    }
    void merge(Cells& sub) {
        vector<int> label(sub.count(),-1);
        auto id=[&](int k){
            if(label[k]<0)label[k]=add(sub.raw[k]);
            require(label[k]>=0);return label[k];
        };
        for(auto t:sub.triples)triples.push_back({id(t.a),id(t.b),id(t.c),t.mask});
    }
};
} // namespace cert

#define CERT224_PROGRAM 3
#include "driver.hpp"
