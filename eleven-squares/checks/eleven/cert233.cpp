// Three inner centers, eight outer centers in gaps (2,3,3).
// Run with zero arguments or with the thread count. A normal return
// of zero requires the complete frontier to have become empty.
// See the paper for the necessary inequalities, including the radial
// reduction, outer arcs, reflected costs and terminal windows.
#include "fringe_ring.hpp"
#include "funnel_away.hpp"
#include "funnel_cross.hpp"
#include "side_extended.hpp"
#include <immintrin.h>
#include "funnel_offset.hpp"
#include "fringe.hpp"
#include "funnel_distal.hpp"
#include "side.hpp"
#include "funnel.hpp"
#include "tilt.hpp"
#include "brgeo.hpp"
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
#include <thread>
#include <atomic>
#include <string>
namespace cert {
int threads=4;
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
constexpr int CUT=int(wide(221386685)*221386685*N*N/10000000000000000LL)+1;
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
constexpr int outerdepth=10;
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
vector<int> headshift;
vector<int> fineValue;
struct Fine {Leaf z;int offset;explicit Fine(Box b):z(b),offset(0){}};
vector<Fine> fine;
vector<vector<int>> slots;
vector<int> offLo,offHi;
constexpr int macroDepth=7,thick=3;
constexpr int innerDepth=6;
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
    bool split= gr<0||h<6||(h<innerDepth&&core<N*w)||(h<outerdepth&&wa<thick*N*w);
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
    require(m<18000&&n<16000);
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
        require(-Q<=l-v&&h-v<=Q);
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
    void transition(const Matrix& c,Matrix& d)const{
        const int M=c.n,block=128,nb=(M+block-1)/block;
        par(c.m,[&](int i){
            int *v=d[i];
            vector<int> x(M);
            int least=3*turn;
            for(int j=0;j<M;j++)least=min(least,x[j]=c[i][j]+val[j]);
            std::fill_n(v,M,3*turn);
            vector<int> mx(nb,3*turn);
            int cut=0;
            int maxVal=3*turn;
            for(int width=0;cut<=maxVal-least;width++){
                const int next=width==0?1:(deg/8)<<(width-1);
                for(int j=0;j<M;j++){
                    const int p=x[j];
                    if(p<least+cut||p>=least+next||p>=maxVal)continue;
                    const int *w=diff[j];
                    for(int t=0;t<nb;t++)if(mx[t]>p){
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
        });
    }
} norm;

constexpr int packBits=5,packLen=1<<packBits;
vector<std::uint16_t> bins;
int nblocks=0;
int nmacro=0;
vector<std::uint16_t> macrobins;
static_assert(packBits==5);
inline int macro_index(int q){return ((q>>8)<<1)+(q&1);}
inline int block_index(int q){return ((q>>packBits)<<1)+(q&1);}
void packRows(){
    int F=fine.size();
    nblocks=2*((F+packLen-1)/packLen);
    bins.resize(size_t(F)*nblocks,65535);
    nmacro=2*((F+255)/256);
    macrobins.resize(size_t(F)*nmacro,65535);
    fineValue.resize(F);
    for(int i=0;i<int(states.size());i++)for(int q:slots[i])fineValue[q]=norm.val[i]+fine[q].offset;
    for(int v:fineValue)require(-Q<=v&&v<=Q);
    for(int v:norm.val)require(-Q<=v&&v<=Q);
    for(int i=0;i<F;i+=2)require(fineValue[i]==-fineValue[i^1]);
    par(F,[&](int i){
        auto *row=fineGraph[i],*block=bins.data()+size_t(i)*nblocks;
        for(int j=0;j<F;j++){
            int x=int(row[j])+headshift[i]-headshift[j]-fineValue[i]+fineValue[j];
            require(x>=0);
            row[j]=std::uint16_t(min(65535,x));
            auto& v=macrobins[size_t(i)*nmacro+macro_index(j)];
            v=min(v,row[j]);
            auto &u=block[block_index(j)];u=min(u,row[j]);
        }
    });
}
struct Link { int shortest[5]{};int p[2]{}; };
Matrix fm[8]={{0,0},{0,0},{0,0},{0,0},{0,0},{0,0},{0,0},{0,0}};
struct Groups {
    int B;
    vector<int> idx;
    Matrix w;
    Groups(const Matrix& a,int parts=24,int bands=3)
        :B(parts*2*bands),idx(a.m),w(B,B) {
        std::fill(w.data.begin(),w.data.end(),2*turn);
        for(int i=0;i<a.m;i+=2){
            auto &b=states[i].b;
            auto &p=states[i].p;
            int t=min(parts-1,parts*((p.beta_min+p.beta_max)/2)/H);
            t=max(0,t);
            // Grouping affects the strength only. Compare the squared
            // corner norm at the midpoint with three rational thresholds.
            i64 u=b.a+b.b+N, v=b.c+b.d+N;
            auto high=[&](i64 d){
                return wide(u*u+v*v)*10000000000000000LL>wide(d)*d*(2*N)*(2*N);
            };
            int k=high(219386685)?0:high(213386685)?1:high(196386685)?2:3;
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
    static constexpr int which[8]={0,0,1,1,1,2,2,2};
    int v[3],lo[3],hi[3];
    const Matrix &out;
    const vector<Pose>&pose;
    const vector<int>&val;
    Network(int a,int b,int c,int i,int j,int k,int p,int q,int r,
            const Matrix& M,const vector<Pose>&P,const vector<int>&V)
    :v{a,b,c},lo{i,j,k},hi{p,q,r},out(M),pose(P),val(V){}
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
        int temp[1024];require(ng<1024);
        std::fill_n(temp,ng,3*turn);
        for(auto &X:a){
            int p=X.q^rev;
            int t=compression->idx[p];
            temp[t]=min(temp[t],rev?X.r:X.l);
        }
        int bins[1024];std::fill_n(bins,ng,3*turn);
        for(int g=0;g<ng;g++){
            if(temp[g]>=3*turn)continue;
            const int* w=compression->w[g];
            for(int j=0;j<ng;j++)bins[j]=min(bins[j],temp[g]+w[j]);
        }
        int n=0;
        for(auto Y:b){
            int q=Y.q^rev,h=rev?Y.l:Y.r;
            int d=rev?Y.r:Y.l;
            if(h+d>hi[t])continue;
            int B=bins[compression->idx[q]];
            if(B+h>maxLength)continue;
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
            // A radial clearance can admit a short isolated interval of frame differences.
            // Contract the opposite end as well whenever the maximal value lies in a forbidden gap.
            int L0=max(L,turn-J-K),H0=min(H,turn-M-N);
            if(id==0||id==2||id==5){
                int opp=retreat(pose[this->v[f]],a,turn-H0+right,turn-left);
                right=max(right,L0+opp-turn);
                if(left+right>H0)continue;
            }else if(id==1||id==4||id==7){
                int opp=advance(pose[this->v[t]],a,turn-H0+left,turn-right);
                left=max(left,L0+opp-turn);
                if(left+right>H0)continue;
            }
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
        int firstpos[3]={0,2,5};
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
        constexpr int pos[3]={0,2,5};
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
    // Every column occurs once in a source slot. Group first by parity,
    // then by spans of 32 and 256 original (interleaved) graph columns.
    template<bool rev> bool packedpass(int e) {
        int i=rev?(e+1)%8:e,j=rev?e:(e+1)%8;
        auto& a=dom[i];auto& b=dom[j];
        struct TripleCost { __m128i v; };
        struct Bucket {__m128i cost; unsigned live; std::uint64_t stamp;};
        thread_local vector<Bucket> micro,macro;
        thread_local vector<TripleCost> cost;
        thread_local vector<TripleCost> cache[8];
        thread_local vector<int> groups;
        thread_local std::uint64_t stamp=0;
        if(micro.size()<size_t(nblocks))micro.resize(nblocks);
        if(macro.size()<size_t(nmacro))macro.resize(nmacro);
        if(cost.size()<fine.size())cost.resize(fine.size());
        if(cache[e].size()<fine.size())cache[e].resize(fine.size(),{_mm_set1_epi32(-1)});
        auto& table=cache[e];
        auto epoch=++stamp;
        require(epoch!=0);
        groups.clear(); groups.reserve(nmacro);
        auto update=[&](Bucket& dst,unsigned bit,__m128i value){
            if(dst.stamp!=epoch){
                dst.stamp=epoch;dst.live=bit;dst.cost=value;
                return true;
            }
            dst.live|=bit;
            dst.cost=_mm_min_epi32(dst.cost,value);
            return false;
        };
        const int o=graphBase-(e==7?turn:0);
        for(const auto& x:a){
            int q=rev?x.q:x.q^1;
            auto d=_mm_setr_epi32(q,rev?-x.u[0]:x.l[0],rev?-x.u[1]:x.l[1],rev?-x.u[2]:x.l[2]);
            cost[q].v=d;
            int h=block_index(q),g=macro_index(q);
            auto& sub=micro[h];
            unsigned bit=1u<<((q>>1)&15);
            require(sub.stamp!=epoch || !(sub.live&bit));
            update(sub,bit,d);
            if(update(macro[g],1u<<((q>>5)&7),d))groups.push_back(g);
        }
        auto any=[](__m128i m){return (_mm_movemask_ps(_mm_castsi128_ps(m))&14)!=0;};
        int k=0;
        __m128i previous=_mm_set1_epi32(-1);
        for(auto y:b){
            const int q=rev?y.q:y.q^1;
            const auto* w=fineGraph[q];
            const auto* bw=bins.data()+size_t(q)*nblocks;
            const auto* mw=macrobins.data()+size_t(q)*nmacro;
            auto want=_mm_setr_epi32(0,rev?-y.u[0]:y.l[0],rev?-y.u[1]:y.l[1],rev?-y.u[2]:y.l[2]);
            auto lim=_mm_setr_epi32(0,rev?-y.l[0]:y.u[0],rev?-y.l[1]:y.u[1],rev?-y.l[2]:y.u[2]);
            auto c=_mm_set1_epi32(3*turn),r=_mm_set1_epi32(-1);
            auto visit=[&](int p){
                auto d=_mm_add_epi32(cost[p].v,_mm_set1_epi32(w[p]+o));
                if(any(_mm_cmpgt_epi32(d,lim)))return;
                r=_mm_blendv_epi8(r,_mm_set1_epi32(p),_mm_cmpgt_epi32(c,d));
                c=_mm_min_epi32(c,d);
            };
            auto tryid=[&](int z){
                if(z>=0) {
                    const auto& m=micro[block_index(z)];
                    if(m.stamp==epoch&&(m.live&(1u<<((z>>1)&15))))visit(z);
                }
            };
            auto trial=[&](__m128i hint) {
                int a=_mm_extract_epi32(hint,1),b=_mm_extract_epi32(hint,2),d=_mm_extract_epi32(hint,3);
                tryid(a);if(b!=a)tryid(b);if(d!=a&&d!=b)tryid(d);
                return !any(_mm_cmpgt_epi32(c,want));
            };
            if(!trial(table[q].v)&&!trial(previous)) {
                auto bar=_mm_max_epi32(want,c);
                auto skip=[&](__m128i z,int x){
                    auto low=_mm_add_epi32(z,_mm_set1_epi32(x+o));
                    return any(_mm_cmpgt_epi32(low,lim))||!any(_mm_cmpgt_epi32(bar,low));
                };
                bool solved=false;
                for(int g:groups){
                    const auto& group=macro[g];
                    if(skip(group.cost,mw[g]))continue;
                    for(unsigned hits=group.live;hits;hits&=hits-1){
                        int h=(g&1)+16*(g>>1)+2*__builtin_ctz(hits);
                        const auto& sub=micro[h];
                        if(skip(sub.cost,bw[h]))continue;
                        int base=(h&1)+32*(h>>1);
                        for(unsigned s=sub.live;s;s&=s-1)visit(base+2*__builtin_ctz(s));
                        if(!any(_mm_cmpgt_epi32(c,want))){solved=true;break;}
                        bar=_mm_max_epi32(want,c);
                    }
                    if(solved)break;
                }
            }
            if(_mm_extract_epi32(c,1)>=3*turn)continue;
            previous=table[q].v=r;
            if(any(_mm_cmpgt_epi32(c,want))){
                const auto v=_mm_max_epi32(c,want);
                auto& pos=rev?y.u:y.l;
                pos=rev ? R3{-_mm_extract_epi32(v,1),-_mm_extract_epi32(v,2),-_mm_extract_epi32(v,3)} :
                    R3{_mm_extract_epi32(v,1),_mm_extract_epi32(v,2),_mm_extract_epi32(v,3)};
                changed=true;
            }
            b[k++]=y;
        }
        if(k!=int(b.size()))changed=true;
        b.resize(k);return k!=0;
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
            if(tighten&&m!=3&&m!=6){
                int anchor=(m==0||m==2||m==5)?f:t,q=x.q;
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
    // In the usual gauge use A as label 7. For the reflected gauge
    // start instead at B and traverse the cycle backwards.
    // Each bit denotes a full eleven-square theorem. All inner and seven
    // outer slots must lie wholly in every retained window. For the
    // remaining slot (label 3) each state may use its own surviving bit.
    static constexpr unsigned nwin=6+side11::count+side_extended11::count;
    static constexpr unsigned extra=1u<<(nwin-1);
    static_assert(nwin<=12);
    template<bool flip>bool covered()const{
        auto test=[](unsigned active,int id,Box r,int l,int h){
            if constexpr(flip){r=r.reflect();int t=l;l=-h;h=-t;}
            if((active&1u)&&!cross11::fits<N,deg>(id,r,l,h))active^=1u;
            if((active&2u)&&!distal11::fits<N,deg>(id,r,l,h))active^=2u;
            if((active&4u)&&!tilt11::fits<N,deg>(id,r,l,h))active^=4u;
            for(int j=0;j<side11::count;j++)if((active&(8u<<j))&&!side11::fits<N,deg>(j,id,r,l,h))active^=8u<<j;
            for(int k=0;k<side_extended11::count;k++){
                unsigned bit=8u<<(k+side11::count);
                if((active&bit)&&!side_extended11::fits<N,deg>(k,id,r,l,h))active^=bit;
            }
            if((active&(extra>>2))&&!away11::fits<N,deg>(id,r,l,h))active^=extra>>2;
            if((active&(extra>>1))&&!fringe_ring11::fits<N,deg>(id,r,l,h))active^=extra>>1;
            if((active&extra)&&!fringe11::fits<N,deg>(id,r,l,h))active^=extra;
            if(active>>nwin)active=(active&((1u<<nwin)-1)) | (unsigned(offset11::mask<N,deg>(id,r,l,h,active>>nwin))<<nwin);
            return active;
        };
        int base=flip?1:0;
        const int a[3]={flip?-hi[0]:0,flip?0:lo[0],flip?lo[1]:turn-hi[2]};
        const int b[3]={flip?-lo[0]:0,flip?0:hi[0],flip?hi[1]:turn-lo[2]};
        static_assert((offset11::all>>(32-nwin))==0);
        unsigned W=((1u<<nwin)-1) + (unsigned(offset11::all)<<nwin);
        for(int i=0;i<3;i++){
            auto w=pose[v[i]].w;
            int id=funnel11::inner_id[flip&&i<2?1-i:i];
            W=test(W,id,{-w[2],w[0],-w[3],w[1]},a[i],b[i]);
            if(!W)return false;
        }
        for(int j:{7,4,2,5,6,1,0,3}){
            int m=flip?(9-j)%8:j;
            int id=funnel11::outer_id[j];
            require(!dom[m].empty());
            for(auto&x:dom[m]){
                int q=x.q;
                unsigned good=atfine ?
                    test(W,id,fine[q].z.b,x.l[base]-fineValue[q],x.u[base]-fineValue[q]):
                    test(W,id,states[q].b,x.l[base]-val[q]-offHi[q],x.u[base]-val[q]-offLo[q]);
                if(!good)return false;
                if(id!=3)W=good;
            }
        }
        return true;
    }
    int closeBranch()const{
        if(covered<false>())return 1;
        if(covered<true>())return 2;
        return 0;
    }
    template<bool wide>bool conditional()const{
        auto fits=[](int id,Box r,int l,int h){
            if constexpr(wide) return distal11::fits<N,deg>(id,r,l,h);
            return cross11::fits<N,deg>(id,r,l,h);
        };
        const int a[3]={0,lo[0],turn-hi[2]},b[3]={0,hi[0],turn-lo[2]};
        for(int i=0;i<3;i++){
            auto w=pose[v[i]].w;
            if(!fits(funnel11::inner_id[i],{-w[2],w[0],-w[3],w[1]},a[i],b[i]))return false;
        }
        for(int m:{7,4,5,6,0,1,2,3}){
            int id=funnel11::outer_id[m];
            auto good=[&](const Node& x){
                int q=x.q;
                return atfine ? fits(id,fine[q].z.b,x.l[0]-fineValue[q],x.u[0]-fineValue[q]):
                    fits(id,states[q].b,x.l[0]-val[q]-offHi[q],x.u[0]-val[q]-offLo[q]);
            };
            auto &z=dom[m];
            if(std::all_of(z.begin(),z.end(),good))continue;
            Network h=*this;
            auto& p=h.dom[m];
            p.erase(std::remove_if(p.begin(),p.end(),good),p.end());
            if(p.size()==z.size())return false;
            if(!h.project(m,true))continue;
            if(m==0||m==1) {
                if(!h.sparsepass<false>(m)||!h.sparsepass<true>((m+7)%8))continue;
            }else{
                if(!h.sparsepass<true>((m+7)%8)||!h.sparsepass<false>(m))continue;
            }
            if(!h.full(8)||h.closeBranch())continue;
            if(!h.atfine){
                if(!h.expand()||!h.full(16)||h.closeBranch())continue;
            }
            return false;
        }
        return true;
    }
    bool expand(){
        atfine=true;
        for(int m:{4,5,7,0,1,2,3,6}){
            vector<Node> p;
            size_t n=0;for(const auto& x:dom[m])n+=slots[x.q].size();
            p.reserve(n);
            for(const auto& x:dom[m])for(int a:slots[x.q])p.push_back({a,x.l,x.u});
            dom[m].swap(p);
            if(!project(m,true))return false;
        }
        return true;
    }
    int full(int nr){
        if(!atfine&&dom[0].empty())fillfull();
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
    int run(int rounds){
        for(int r=0;r<rounds;r++){
            changed=false;
            if(!inner()||!filter()||!inner())return 0;
            for(int t:{4,5,6,7,0,1,2,3})if(!transfer<false>(t))return 0;
            if(!inner())return 0;
            for(int t:{4,3,2,1,0,7,6,5})if(!transfer<true>(t))return 0;
            if(!changed)return 1;
        }
        return 2;
    }
};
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
    vector<int> edgeID;
    Link& lk(int i,int j){int n=edgeID[size_t(i)*count()+j]; require(n>=0);return links[n];}
    void childset(Cells& old,vector<array<int,4>>& child){
        int t=old.count();
        child.resize(3*t); for(auto &s:child)s.fill(-2);
        auto make=[&](int z,int role){
            auto &p=child[z+t*role]; if(p[0]!=-2)return;
            Box b=old.raw[z];
            int w=b.b-b.a,h=b.d-b.c;
            auto r=b.d<=0?b.reflect():b;
            bool relax=((role==0&&b.c>=0)||(role==1&&b.d<=0))&&r.a>=N/2&&r.b<=9*N/16&&r.c>=N/4&&r.d<=7*N/16;
            {
                int m=(b.a+b.b)/2,n=(b.c+b.d)/2;
                require(w>=2&&2*m==b.a+b.b&&2*n==b.c+b.d);
                bool splitY=!relax||h>N/32||w<=N/1024;
                for(int i=0;i<4;i++){
                    if(!splitY&&(i&1)){p[i]=-1;continue;}
                    p[i]=add({(i&2)?m:b.a,(i&2)?b.b:m,(i&1)?n:b.c,(!splitY||(i&1))?b.d:n});
                }
            }
        };
        for(auto [a,b,c,mask]:old.triples){make(a,0);make(b,1);make(c,2);}
    }
    vector<unsigned char> needed;
    void mark(Cells* old,vector<array<int,4>> &child) {
        int I=count();
        require(I>0 && I<=12600);
        needed.assign(size_t(I)*I,old?0:27);
        if(!old)return;
        auto markpair=[&](int a0,int b0,int mask){
            for(int a:child[a0])if(a>=0)for(int b:child[b0])if(b>=0){
                needed[a*I+b]|=mask;
                needed[(b^1)*I+(a^1)]|=mask;
            }
        };
        for(auto [a,b,c,ma]:old->triples){
            b+=old->count();c+=2*old->count();
            markpair(a,b,1);markpair(b,a,16);
            markpair(b,c,2);markpair(c,b,8);
            markpair(c,a,2);markpair(a,c,8);
        }
    }
    void calc(int M){
        int I=count();
        std::printf("%.2fs %d centers, %d states\n",seconds(),I,M);std::fflush(stdout);
        edgeID.resize(size_t(I)*I,-1);
        int marked=0;
        for(size_t j=0;j<needed.size();j++)if(needed[j])edgeID[j]=marked++;
        links.resize(marked);
        fm[0]=Matrix(I,M);
        vector<int> h(I),g(I);
        par(I,[&](int i){
            int x=4*turn,y=4*turn;
            for(int j=0;j<M;j++){
                int d=fm[0][i][j]=headgap(pose[i],j);
                x=min(x,d+states[j].fwd);y=min(y,d+states[j].p.beta_min);
            }
            h[i]=x;g[i]=y;
        });
        for(int k=1;k<8;k++){
            fm[k]=Matrix(I,M);
            norm.transition(fm[k-1],fm[k]);
            for(int i=0;i<I;i++)for(int j=0;j<M;j++)fm[k][i][j]=max(fm[k][i][j],fm[k-1][i][j]);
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
        require(mask==1);
        const int *f=lk(a,b).shortest,*g=lk(b,c).shortest,*h=lk(c,a).shortest;
        if(f[0]+lk(b,a).shortest[4]>turn)return 0;
        return f[0]+g[1]+h[1]<=turn&&g[1]+lk(c,b).shortest[3]<=turn&&h[1]+lk(a,c).shortest[3]<=turn;
    }
    static constexpr int K=9;
    using Profile=array<int,K>;
    struct Cut{
        int bound; Profile h;
    };
    struct Path {
        int high=0;const int* row;const int* tail;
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
        for(const auto &v:triples)require(v.mask==1);
        const int M=states.size();
        vector<Profile> ext(M);
        for(int k=0;k<M;k++){
            ext[k].fill(2*turn);
            for(int a:slots[k])for(int s=0;s<6;s++)ext[k][s]=min(ext[k][s],arm(fine[a].z.b.reflect(),RAD[s])+fine[a].offset);
            ext[k][7]=-norm.val[k];ext[k][8]=norm.con[k];
            ext[k][6]=outGap/2-states[k].p.beta_max;
        }
        for(auto &e:links)e.p[0]=e.p[1]=-1;
        vector<array<int,3>> jobs;vector<Path> data;
        auto mark=[&](int i,int j,int m,int lim){
            int& a=lk(i,j).p[m-2];
            if(a==-1){a=int(jobs.size());jobs.push_back({i,j,m});data.emplace_back();}
            data[a].high=max(data[a].high,lim);
        };
        auto get=[&](int i,int j,int m)->const Path&{
            return data[lk(i,j).p[m-2]];
        };
        for(auto [a,b,c,u]:triples) {
            int i=lk(a,b).shortest[0],j=lk(b,c).shortest[1],k=lk(c,a).shortest[1];
            int p=turn-max(j+k,lk(b,a).shortest[4]),q=turn-max(i+k,lk(c,b).shortest[3]),r=turn-max(i+j,lk(a,c).shortest[3]);
            mark(a,b,2,p);mark(b^1,a^1,2,p);
            mark(b,c,3,q);mark(c^1,b^1,3,q);
            mark(c,a,3,r);mark(a^1,c^1,3,r);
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
        const auto &val=norm.val;
        const Matrix &adjM=out;
        Groups compress(adjM,32,4);
        compression=&compress;
        vector<Triple> ok;
        std::atomic<long long> num{0},it{0},capped{0};
        auto add=[](const Profile& a,const Profile &b){
            int t=-turn;
            for(int j=0;j<7;j++)t=max(t,a[j]+b[j]);
            t=max(t,max(a[7]+b[8],a[8]+b[7]));
            return t;
        };
        std::atomic<int> shut[3]{{0},{0},{0}};
        vector<unsigned char> alive(triples.size(),0);
        par(int(triples.size()),[&](int ii){
            auto [a,b,c,u]=triples[ii];
            int i=lk(a,b).shortest[0],j=lk(b,c).shortest[1],k=lk(c,a).shortest[1];
            int p=turn-max(j+k,lk(b,a).shortest[4]),q=turn-max(i+k,lk(c,b).shortest[3]),r=turn-max(i+j,lk(a,c).shortest[3]);
            auto &ab=get(a,b,2),&ba=get(b^1,a^1,2),&bc=get(b,c,3),&cb=get(c^1,b^1,3),&ca=get(c,a,3),&ac=get(a^1,c^1,3);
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
            Network net(a,b,c,i,j,k,p,q,r,adjM,pose,val);
            auto addend=[&](int ix,const Path& w,bool rev){
                for(int z:w.candidates){
                    if(w.row[z]+w.tail[z^1]>net.hi[Network::which[ix]])break;
                    if(rev)net.add(ix,z^1,w.tail[z^1],w.row[z]);
                    else net.add(ix,z,w.row[z],w.tail[z^1]);
                }
            };
            addend(0,ab,false);addend(1,ba,true);addend(2,bc,false);addend(4,cb,true);
            addend(5,ca,false);addend(7,ac,true);
            for(int o=0;o<M;o++){
                net.add(3,o,fm[1][b][o],fm[1][c^1][o^1]);
                net.add(6,o,fm[1][c][o],fm[1][a^1][o^1]);
            }

            int survive=net.run(16);
            if(!survive)return;
            int width=raw[a].b-raw[a].a;
            if(width<=N/64){
                survive=net.full(16);
                if(!survive)return;
                if(int why=net.closeBranch()){shut[why]++;return;}
                int ll[8]={};
                for(int u=0;u<8;u++){
                    for(auto &e:net.dom[u])ll[u]+=int(slots[e.q].size());

                }
                long long pairs=0;
                for(int u=0;u<8;u++)pairs+=1LL*ll[u]*ll[(u+1)%8];
                if(pairs<20000||(width<=N/128&&pairs<160000)||(width<=N/256&&pairs<425000)||(width<=N/512&&pairs<15000000)||width<=N/1024){
                    if(!net.expand())return;
                    survive=net.full(16);
                    if(survive)if(int why=net.closeBranch()){shut[why]++;return;}
                    if(survive&&(net.conditional<false>()||net.conditional<true>())){shut[0]++;return;}
                }
            }
            if(!survive)return;

            if(survive==2)capped++;
            alive[ii]=1;
        });
        for(size_t z=0;z<triples.size();z++)if(alive[z])ok.push_back(triples[z]);
        std::printf("%.2fs cuts %lld => %d, iterations %lld\n",seconds(),num.load(),int(ok.size()),it.load());std::fflush(stdout);
        std::printf("Extra %d\n",shut[0].load());
        std::printf("Closed %d direct, %d reflected\n",shut[1].load(),shut[2].load());
        triples.swap(ok);std::printf("round limit %lld\n",capped.load());
    }
    long long process(const Matrix& out,int mask,Cells* old,vector<array<int,4>> &child) {
        require(mask==1);
        size_t num=0;
        int I=count();
        if(!old){
            for(int a=0;a<I;a++)for(int b=0;b<I;b++)for(int c=0;c<I;c++){
                int m=mask & (c&1?0:1);
                if(!m)continue;
                ++num;
                int t=test(a,b,c,m);
                if(t)triples.push_back({a,b,c,t});
            }
        }else{
            for(auto [a0,b0,c0,ma]:old->triples)
                for(int a:child[a0])if(a>=0) for(int b:child[b0+old->count()])if(b>=0) for(int c:child[c0+2*old->count()])if(c>=0){
                    ++num;
                    int t=test(a,b,c,ma&mask);
                    if(t)triples.push_back({a,b,c,t});
                    if(triples.size()>30000000)std::exit(3);
                }
        }
        std::printf("%.2fs tested %lld, left %d\n",seconds(),(long long)num,int(triples.size()));
        if(triples.size()<=85000)strengthen(out);
        else{
            vector<Triple> total,all=std::move(triples);
            for(size_t m=0;m<all.size();m+=72000){
                triples.assign(all.begin()+m,all.begin()+std::min(m+72000,all.size()));
                strengthen(out);
                total.insert(total.end(),triples.begin(),triples.end());
                std::printf("batch %lld left %d\n",(long long)m,int(total.size()));std::fflush(stdout);
            }
            triples.swap(total);
        }
        return static_cast<long long>(num);
    }
};

struct Counts {
    long long tested=0, retained=0;
};

// Every parent belongs to exactly one batch. Only the parent boxes and
// their surviving triples cross a level boundary. No checkpoint input.
void advance_level(const Matrix& out, int lev, Cells& old) {
    const size_t n=old.triples.size();
    require(lev==4 ? n==0 : n>0);
    const int t=old.count();
    Cells next;
    size_t begin=0;
    Counts cnt;
    do {
        size_t end=n;
        if(lev>=9) {
            vector<unsigned char> seen(3*t);
            int roles=0;
            end=begin;
            while(end<n && end-begin<60000 && roles<845) {
                auto [a,b,c,mask]=old.triples[end++];
                require(mask==1 && a>=0 && a<t && b>=0 && b<t && c>=0 && c<t);
                for(int i:{a,b+t,c+2*t})if(!seen[i]){seen[i]=1;roles++;}
            }
        }
        require(lev==4 || end>begin);
        Cells batch,c;
        vector<array<int,4>> child;
        if(lev==4)c.first(4);
        else {
            batch.raw=old.raw;
            batch.box=old.box;
            batch.triples.assign(old.triples.begin()+begin,old.triples.begin()+end);
            c.childset(batch,child);
        }
        Cells* parents=lev==4?nullptr:&batch;
        if(c.count()==0){ require(lev>4);begin=end;continue; }
        c.mark(parents,child);
        c.calc(int(states.size()));
        cnt.tested+=c.process(out,1,parents,child);
        for(auto &f:fm)f=Matrix(0,0);
        vector<int> remap(c.count(),-1);
        auto copy_id=[&](int x) {
            require(x>=0&&x<c.count());
            int &r=remap[x];
            if(r<0)r=next.add(c.raw[x]);
            require(r>=0 && (r&1)==(x&1));
            return r;
        };
        for(auto [a,b,d,mask]:c.triples) {
            require(mask==1 && !(d&1));
            next.triples.push_back({copy_id(a),copy_id(b),copy_id(d),1});
        }
        cnt.retained+=c.triples.size();
        begin=end;
        std::printf("level %d parents %zu/%zu cumulative %lld\n",lev,begin,n,cnt.retained);
    } while(begin<n);
    require(begin==n && cnt.retained==(long long)next.triples.size());
    std::printf("LEVEL %d TESTED %lld RETAINED %lld\n",lev,cnt.tested,cnt.retained);
    old=std::move(next);
}
} // namespace cert

#ifndef CERT233_NO_MAIN
int main(int argc,char**argv){
    std::setvbuf(stdout,nullptr,_IONBF,0);
    using namespace cert;
    if(argc>2)return 2;
    if(argc==2) {
        std::string v(argv[1]);
        if(v.empty() || v.size()>2 || v.find_first_not_of("0123456789")!=std::string::npos)return 2;
        threads=std::stoi(v);
        if(threads<1||threads>64)return 2;
    }
    init_trig();
    layers({0,2*N,0,2*N},-1);
    auto out=outeredges();norm.prep(out);packRows();
    require(fine.size()==16008 && states.size()==1868);
    Cells frontier;
    for(int lev=4;lev<=depth;lev++){
        advance_level(out,lev,frontier);
        if(frontier.triples.empty()){
            std::printf("PASS 233 at R <= 221386685/100000000, level %d, %.2fs\n",lev,seconds());
            return 0;
        }
    }
    std::fprintf(stderr,"UNRESOLVED 233: %zu surviving triples\n",frontier.triples.size());
    for(size_t i=0;i<std::min(frontier.triples.size(),size_t(20));++i){
        auto v=frontier.triples[i];
        for(int q:{v.a,v.b,v.c}) {
            auto z=frontier.raw[q];
            std::fprintf(stderr," [%d,%d,%d,%d]",z.a,z.b,z.c,z.d);
        }
        std::fprintf(stderr,"\n");
    }
    return 1;
}
#endif
