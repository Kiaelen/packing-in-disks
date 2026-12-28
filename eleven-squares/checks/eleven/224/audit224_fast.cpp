// Differential tests for the 224 implementation. Single-threaded. No checkpoints written.
// Compile in this directory using the command in replay.py.
// Check against a direct loop, not another packed, cached or grouped transition.
#define main excluded_production_main
#include "strong224.cpp"
#undef main
#include <cstring>
#include <random>
#include <set>
#include <stdexcept>

namespace audit {
using namespace cert;
std::mt19937 rng(88224011);
int pick(int n) { require(n>0);return int(rng()%unsigned(n)); }
int noise(int n) { return pick(2*n+1)-n; }
bool equal(Box p,Box q){return p.a==q.a&&p.b==q.b&&p.c==q.c&&p.d==q.d;}
void check(bool b,const char* label){if(!b)throw std::logic_error(label);}

void grid() {
    outerdepth=10;macroDepth=7;thick=3;
    layers({0,2*N,0,2*N},-1);
    int K=2*1024+1;
    vector<unsigned char> covered(K*K),seen(fine.size());
    vector<int> available;
    for(int i=0;i<int(slots.size());i+=2) {
        if(!slots[i].empty())available.push_back(i);
        check(slots[i].size()==slots[i^1].size(),"asymmetric group");
        check(equal(states[i].b,states[i^1].b.reflect()),"asymmetric coarse box");
        for(int j=0;j<int(slots[i].size());j++){
            int q=slots[i][j];
            check(slots[i^1][j]==(q^1)&&!(q&1)&&!seen[q],"child pairing");
            seen[q]=seen[q^1]=1;
            Box r=fine[q].z.b;
            check(equal(r,fine[q^1].z.b.reflect()),"asymmetric fine box");
            for(int x=(r.a+7)/8;x<=r.b/8;x++)for(int y=(r.c+7)/8;y<=r.d/8;y++)covered[x*K+y]=1;
        }
    }
    for(auto b:seen)check(b,"missing fine child");
    check(fine.size()==19902&&available.size()==934,"production grid dimensions");
    int count=0;
    for(int i=0;i<K;i++)for(int j=0;j<=i;j++) {
        i64 x=i*8,y=j*8;
        if(x*x+y*y<N*N)continue;
        if(wide((x+half)*(x+half)+(y+half)*(y+half))*10000000000000000LL>wide(disk)*disk*N*N)continue;
        check(covered[i*K+j],"missed eligible lattice point");
        ++count;
    }
    std::printf("PASS production grid %d fine, %d coarse, %d admissible lattice points\n",
                int(fine.size()),int(2*available.size()),count);
    // A small production subgrid suffices for exhaustive matrix comparisons.
    auto oldF=std::move(fine);auto oldS=std::move(states);auto oldG=std::move(slots);
    fine.clear();states.clear();slots.clear();
    for(int t=0;t<143;t++){
        int i=available[size_t(t)*available.size()/143];
        int k=group_id(oldS[i].b);
        for(int j=0;j<int(oldG[i].size())&&j<3;j++){
            int q=oldG[i][j],b=int(fine.size());
            slots[k].push_back(b);slots[k^1].push_back(b^1);
            fine.push_back(oldF[q]);fine.push_back(oldF[q^1]);
        }
    }
}

Matrix reference(const Matrix& out) {
    int M=int(states.size()),F=int(fine.size());
    vector<int> group(F,-1);
    for(int p=0;p<M;p++)for(int i:slots[p]){
        group[i]=p;
        check(offLo[p]<=fine[i].offset&&fine[i].offset<=offHi[p],"offset enclosure");
        check(fine[i].offset==-fine[i^1].offset,"offset reflection");
        check(norm.val[p]==-norm.val[p^1],"potential reflection");
    }
    Matrix m(F,F),c(M,M);
    std::fill(c.data.begin(),c.data.end(),2*turn);
    for(int i=0;i<F;i++)for(int j=0;j<F;j++){
        int x=i,y=j;
        if(i>(j^1)){x=j^1;y=i^1;}
        const Leaf& a=fine[x].z;const Leaf& b=fine[y].z;
        int d=gap(a.p,b.p,outGap,a.fwd+b.rev);
        check(d==gap(fine[i].z.p,fine[j].z.p,outGap,fine[i].z.fwd+fine[j].z.rev),
              "raw gap does not commute with reflection");
        int r=d-headshift[i]+headshift[j]-graphBase;
        check(r>=0,"negative residual");
        int raw=min(r,65535)+graphBase+headshift[i]-headshift[j];
        int p=group[i],q=group[j];
        c[p][q]=min(c[p][q],raw-fine[i].offset+fine[j].offset);
        int delta=raw-fineValue[i]+fineValue[j];
        check(delta>=graphBase,"negative second residual");
        m[i][j]=min(delta,65535+graphBase);
        check(m[i][j]==int(fineGraph[i][j])+graphBase,"packed weight");
    }
    check(c.data==out.data,"coarse graph");
    Groups compressed(out,32,4);
    for(int i=0;i<M;i++)for(int j=0;j<M;j++){
        int d=out[i][j];
        check(d==out[j^1][i^1],"coarse reflection");
        check(compressed.w[compressed.idx[i]][compressed.idx[j]]<=d-norm.val[i]+norm.val[j],"group lower bound");
        check(d>=norm.val[i]+norm.con[j],"shifted profile");
        for(int k=0;k<6;k+=2){
            check(d>=separation[i^1][k]+separation[j][k+1],"profile forward");
            check(d>=separation[i^1][k+1]+separation[j][k],"profile reverse");
        }
    }
    for(int i=0;i<F;i++)for(int k=0;k<nblocks;k++){
        int lo=65535;
        for(int j=k*packLen;j<min(F,(k+1)*packLen);j++)lo=min(lo,m[i][j]-graphBase);
        check(lo==bins[size_t(i)*nblocks+k],"block minimum");
    }
    Matrix a(49,M),b(49,M);
    vector<int> even;
    for(int i=0;i<a.m;i++){
        for(int j=0;j<M;j++)a[i][j]=(i%3==0?noise(4):(i%3==1?noise(turn):noise(deg)))-norm.val[j];
        if(!(i&1))even.push_back(i);
    }
    norm.transition(a,b,even);
    for(int i=0;i<a.m;i++)for(int k=0;k<M;k++){
        int z=3*turn;
        for(int j=0;j<M;j++)z=min(z,a[i][j]+out[j][k]);
        check(b[i][k]==(i&1?0:z),"min-plus transition");
    }
    std::printf("PASS all %d fine / %d coarse states of the test subgrid, grouped bounds, profiles, bins and row transitions\n",F,M);
    return m;
}

using Node=Network::Node;
void differential(const Matrix& coarse,const Matrix& wt){
    const int F=wt.n,M=coarse.n;
    vector<Pose> p;
    int runs=0,retained=0,dropped=0;
    for(int level=0;level<2;level++)for(int trial=0;trial<40;trial++)
        for(int e=0;e<8;e++)for(int rev=0;rev<=1;rev++){
        int n=level?F:M;
        Network z(0,0,0,0,0,0,turn,turn,turn,coarse,p,norm.val,norm.con);
        z.atfine=level;
        int i=rev?(e+1)%8:e,j=rev?e:(e+1)%8;
        vector<int> ids(n);
        std::iota(ids.begin(),ids.end(),0);
        for(int s:{i,j}){
            int k=trial==0?0:trial==1?1:trial==2?n:min(n,pick(135)+1);
            if(trial%3!=0)std::shuffle(ids.begin(),ids.end(),rng);
            for(int u=0;u<k;u++){
                Node x{};x.q=ids[u];
                for(int h=0;h<3;h++){
                    int base=(h-1)*60000+(s==j?(e==7?-turn:0)+42000:0);
                    x.l[h]=base+noise(50000);
                    x.u[h]=x.l[h]+pick(trial%2?50000:5000);
                }
                z.dom[s].push_back(x);
            }
            if(trial%2==0)std::sort(z.dom[s].begin(),z.dom[s].end(),[](Node a,Node b){return a.q<b.q;});
        }
        vector<Node> expected;
        auto distance=[&](int a,int b){
            int w=level?wt[a][b]:coarse[a][b]-norm.val[a]+norm.val[b];
            return w-(e==7?turn:0);
        };
        bool changed=false;
        for(auto y:z.dom[j]){
            auto updated=y;
            int best[3]={3*turn,3*turn,3*turn};
            bool ok=false;
            for(auto x:z.dom[i]){
                int d=rev?distance(y.q,x.q):distance(x.q,y.q);
                bool feasible=true;
                for(int t=0;t<3;t++)
                    feasible&=rev?y.l[t]+d<=x.u[t]:x.l[t]+d<=y.u[t];
                if(!feasible)continue;
                ok=true;
                for(int t=0;t<3;t++)best[t]=min(best[t],d+(rev?-x.u[t]:x.l[t]));
            }
            if(!ok){changed=true;dropped++;continue;}
            for(int t=0;t<3;t++){
                if(rev)updated.u[t]=min(updated.u[t],-best[t]);
                else updated.l[t]=max(updated.l[t],best[t]);
            }
            changed|=y.l!=updated.l||y.u!=updated.u;
            expected.push_back(updated);retained++;
        }
        bool ok=rev?z.sparsepass<true>(e):z.sparsepass<false>(e);
        check(ok==!expected.empty()&&z.changed==changed,"pass flags");
        check(z.dom[j].size()==expected.size(),"pass count");
        for(size_t k=0;k<expected.size();k++){
            const auto &a=expected[k],&b=z.dom[j][k];
            check(a.q==b.q&&a.l==b.l&&a.u==b.u,"pass interval");
        }
        runs++;
    }
    std::printf("PASS %d full-pass comparisons against the direct loop (%d retained, %d dropped)\n",runs,retained,dropped);
}

// Exhaust all disjoint role combinations for a reflected pair on the actual dyadic grid.
// An extra inactive pair is allowed. Every admissible old box must have all admissible children.
void splits() {
    auto viable=[](Box r){
        int c=max(r.c,-r.d),a=max(r.a,c);
        return a<=r.b&&a*25<=N*21&&sq(a)+sq(c)<=sq(N);
    };
    int compared=0;
    for(int y:{0,2016,2048,2080,4048/32*32,5568})for(int x:{2048,4064,5632,6848,6880})
    for(int r=1;r<8;r++)for(int s=0;s<8;s++){
        Cells old;
        Box b{x,x+32,y,y+32};
        if(!viable(b))continue;
        check(old.add(b)==0,"grid creation");
        int filler=old.add({3328,3360,1600,1632});check(filler==2,"auxiliary box");
        for(int k=0;k<3;k++)for(int j=0;j<2;j++)if((j?s:r)&(1<<k)){
            int t[3]={filler,filler,filler};
            t[k]=j;
            old.triples.push_back({t[0],t[1],t[2],2});
        }
        Cells sub;
        vector<array<int,4>> child;
        splitMode=1;sub.childset(old,child);
        Cells square;
        vector<array<int,4>> nested;
        for(auto t:old.triples)for(int a:child[t.a])if(a>=0)for(int b:child[t.b])if(b>=0)
            for(int c:child[t.c])if(c>=0)sub.triples.push_back({a,b,c,2});
        splitMode=2;square.childset(sub,nested);
        for(int j=0;j<2;j++)if(j==0||s){
            auto oldbox=old.raw[j];std::set<array<int,4>> expected,got;
            for(int i=0;i<4;i++){
                Box q=oldbox.child(i);
                if(viable(q))expected.insert({q.a,q.b,q.c,q.d});
            }
            for(int k:child[j])if(k>=0)for(int i:nested[k])if(i>=0){
                Box q=square.raw[i];
                check(got.insert({q.a,q.b,q.c,q.d}).second,"duplicate nested child");
            }
            check(got==expected,"anisotropic partition");compared++;
        }
    }
    splitMode=0;
    std::printf("PASS %d anisotropic role cases against direct two-axis subdivision\n",compared);
}
void torque() {
    // Independently expand each free coefficient in the two integer circulation maps.
    for(int j=0;j<5;j++){
        int u=(j==0),v=(j==1),w=(j==2),b=(j==3),c=(j==4),s=u+v,h=b+c;
        int row[14]={-c,u,u,s-h,v,-v,v,s-h,b,-s,h,-s+h,s,-s};
        int a[11]{};
        auto add=[&](int i,int j,int n){a[i]+=n;a[j]-=n;};
        add(7,6,row[0]);
        int k=1;
        for(auto e:tie224::flat)add(e.i,e.j,row[k++]);
        for(auto e:tie224::cross)add(e.i,e.j,row[k++]);
        check(k==14,"tilted edges");
        for(int n:a)check(!n,"tilted divergence");
        if(j<3) {
            int x=-u-w,y=u+w-v;
            int t[13]={u,u,v,w,x,x,-w,x,v,v,w,y,y};
            k=0;
            for(auto e:sections::edges)add(e.i,e.j,t[k++]);
            for(int n:a)check(!n,"parallel divergence");
        }
    }
    std::puts("PASS incidence identities of both circulation maps");
}

// Construct exact cyclic witnesses with random frame corrections and slack.
// The SAT pose coordinates are intentionally loose. This isolates the lift,
// wrap, potential, projection and anchor logic from geometric pruning.
void cyclic() {
    constexpr int M=16;
    fine.clear();states.clear();slots.clear();
    for(int j=0;j<8;j++){
        Box b{0,2*N,0,2*N};
        group_id(b);
        fine.emplace_back(b);fine.emplace_back(b.reflect());
    }
    fineGraph=Packed(M);nblocks=1;bins.resize(M);
    vector<Pose> inner(6,Pose({0,2*N,0,2*N}));
    vector<int> potential(M),aux(M);
    offLo.resize(M);offHi.resize(M);fineValue.resize(M);
    for(auto& x:inner)for(auto& u:x.w)u=2*N;
    for(int q=0;q<M;q++){
        for(auto& u:states[q].p.w)u=2*N;
        for(auto& u:fine[q].z.p.w)u=2*N;
        slots[q]={q};
    }
    const int f0[3]={0,2,4};
    Matrix graph(M,M);
    int negatives=0;
    for(int z=0;z<512;z++){
        auto slack=[&](){return z%4?pick(4*deg+1):0;};
        auto beta=[&](int i){return z%3?noise(H):((i+z)%2?H:-H);};
        int first=(z%8==0?0:z%8==1?H:pick(H+1));
        int t[3]={0,first+Q-(15*deg+pick(15*deg+1)),first+2*Q-(15*deg+pick(15*deg+1))};
        int a[3],g[3],lo[3],hi[3],b[8],u[8];
        for(int j=0;j<3;j++){
            int p=beta(j);
            a[j]=t[j]-p;
            inner[j*2].beta_min=inner[j*2].beta_max=p;
            inner[j*2+1].beta_min=inner[j*2+1].beta_max=-p;
        }
        for(int j=0;j<3;j++){
            g[j]=a[(j+1)%3]-a[j]+(j==2?turn:0);
            negatives+=g[j]<0;
            lo[j]=g[j]-slack();hi[j]=g[j]+slack();
        }
        for(auto& x:fm)x=Matrix(6,M);
        std::fill(graph.data.begin(),graph.data.end(),-turn);
        std::fill(fineGraph.data.begin(),fineGraph.data.end(),65535);
        std::fill(bins.begin(),bins.end(),65535);
        for(int m=0;m<8;m++){
            int q=2*m,p=beta(m),e=noise(2*deg);
            b[m]=first+m*H-p+e;
            u[m]=first+m*H+noise(4*deg);
            potential[q]=u[m]-b[m];potential[q^1]=-potential[q];
            fineValue[q]=potential[q]+e;fineValue[q^1]=-fineValue[q];
            offLo[q]=e-slack();offHi[q]=e+slack();
            offLo[q^1]=-offHi[q];offHi[q^1]=-offLo[q];
            fine[q].z.p.beta_min=fine[q].z.p.beta_max=p;
            fine[q^1].z.p.beta_min=fine[q^1].z.p.beta_max=-p;
            int f=Network::which[m];
            for(int j=0;j<3;j++){
                int k=(8+m-f0[j])%8;
                fm[k][2*j][q]=b[m]-a[j]+(f<j?turn:0)-slack();
                fm[7-k][2*j+1][q^1]=a[j]-b[m]+(f>=j?turn:0)-slack();
            }
        }
        for(int i=0;i<8;i++){
            int j=(i+1)%8,x=2*i,y=2*j;
            int d=b[j]-b[i]+(i==7?turn:0)-slack();
            graph[x][y]=graph[y^1][x^1]=d;
            int w=d-potential[x]+potential[y]-graphBase;
            check(0<=w&&w<65535,"artificial graph");
            fineGraph[x][y]=fineGraph[y^1][x^1]=std::uint16_t(w);
            bins[x]=bins[y^1]=std::uint16_t(w);
        }
        Network net(0,2,4,lo[0],lo[1],lo[2],hi[0],hi[1],hi[2],graph,inner,potential,aux);
        for(int m=0;m<8;m++){
            int f=Network::which[m],j=(f+1)%3;
            net.add(m,2*m,b[m]-a[f]-slack(),a[j]+(f==2?turn:0)-b[m]-slack());
        }
        auto gaps=[&](){
            for(int j=0;j<3;j++)check(net.lo[j]<=g[j]&&net.hi[j]>=g[j],"lost inner gap");
        };
        auto full=[&](){
            gaps();
            for(int m=0;m<8;m++){
                check(net.dom[m].size()==1,"lost full slot");
                auto x=net.dom[m][0];
                for(int j=0;j<3;j++)check(x.l[j]<=u[m]-a[j]&&u[m]-a[j]<=x.u[j],"lost lifted witness");
            }
        };
        norm.val=potential;
        Groups groups(graph,32,4);compression=&groups;
        check(net.run(8)>0,"lost initial domain");
        gaps();
        for(int m=0;m<8;m++){
            check(net.s[m].size()==1,"lost initial slot");
            auto x=net.s[m][0];int f=Network::which[m],j=(f+1)%3;
            check(x.l<=u[m]-a[f]&&x.r<=a[j]+(f==2?turn:0)-u[m],"lost initial witness");
        }
        check(net.full(8)>0,"lost coarse domain");full();
        check(net.expand(),"lost expansion");full();
        check(net.full(8)>0,"lost fine domain");full();
        compression=nullptr;
    }
    check(negatives>0,"no signed lift stress case");
    std::printf("PASS 512 cyclic witnesses with %d negative inner frame gaps\n",negatives);
}
} // namespace audit

int main(int argc,char** argv){
    using namespace cert;
    if(argc!=1&&(argc!=2||std::strcmp(argv[1],"--angles")!=0))return 2;
    threads=1;
    bool rejected=false;
    try{tie224::Tilt early(disk);(void)early;}catch(const std::logic_error&){rejected=true;}
    audit::check(rejected,"premature trigonometric table use accepted");
    init_trig();
    (void)tilted();(void)skew();
    if(argc==2&&std::strcmp(argv[1],"--angles")==0){
        for(int i=0;i<=Q;i++)std::printf("%d %d %d\n",i,sn[i].lo,sn[i].hi);
        return 0;
    }
    std::puts("PASS rejected early Tilt, accepted initialization after table build");
    audit::splits();audit::torque();audit::grid();
    auto out=outeredges();
    cert::norm.prep(out);addprofiles(out);packRows();
    auto m=audit::reference(out);
    audit::differential(out,m);
    audit::cyclic();
}
