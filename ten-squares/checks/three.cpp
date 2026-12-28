// Standalone exhaustive certificate for the 3+7 branch.
// Build: g++ -O3 -std=c++17 three.cpp -o three
// Input: none. Success requires an empty list of unresolved boxes.
#include "geometry.hpp"
#include <deque>
#include <iostream>
#include <unordered_map>
#include <vector>

namespace cert {
using std::array;
using std::vector;
using Edge=array<int,8>;

// For the first outer square after i, bound the angle to its center and
// to the far end of its arc minus 45 degrees. Reflect for the last one.
struct Bounds { int center=2*Q, end=2*Q-H; };
struct Outer {
    Pose pose;
    int v;
    array<int,4> next{{-1,-1,-1,-1}};
    explicit Outer(Box b):pose(b),v(extent(b,pose)) {}
};
std::deque<Outer> outer;
int roots[2];
int make_outer(Box b) {
    if(!b.outer()) return -1;
    int id=int(outer.size());
    outer.emplace_back(b);
    if(b.b-b.a>1)
        for(int i=0;i<4;i++) outer[id].next[i]=make_outer(b.child(i));
    return id;
}
void visit(const Pose &p,int id,int levels,Bounds &best) {
    if(id<0) return;
    const auto &s=outer[id];
    int g=gap(p,s.pose), e=g+s.v-H;
    // This entire box can no longer decrease either running lower bound.
    if(g>=best.center && e>=best.end) return;
    if(levels==0) {
        best.center=min(best.center,g);
        best.end=min(best.end,e);
    } else {
        for(int j:s.next) visit(p,j,levels-1,best);
    }
}
struct Inner {
    Box b;
    Pose pose;
    array<int,4> children{{-1,-1,-1,-1}};
    Bounds fwd,back;
    bool computed=false,split=false;
    std::unordered_map<int,Edge> links;
    explicit Inner(Box r):b(r),pose(r) {}
};
std::deque<Inner> inner;
int make_inner(Box b) {
    if(!b.inner()) return -1;
    int id=int(inner.size());
    inner.emplace_back(b);
    return id;
}
void divide(int i) {
    auto &s=inner[i];
    if(s.split) return;
    for(int j=0;j<4;j++) s.children[j]=make_inner(s.b.child(j));
    s.split=true;
    s.links.clear();
    s.links.rehash(0);
}
void sides(Inner &s,int level) {
    if(s.computed) return;
    s.computed=true;
    Pose mirror(s.b.reflect());
    for(int r:roots) {
        visit(s.pose,r,min(depth,level+1),s.fwd);
        visit(mirror,r,min(depth,level+1),s.back);
    }
}

// Lower bound for the angle from inner i to inner j with m intervening
// outer centers. Extra inner centers on that path do not invalidate it.
const Edge& edge(int i,int j,int level) {
    Inner &a=inner[i],&b=inner[j];
    auto it=a.links.find(j);
    if(it!=a.links.end()) return it->second;
    sides(a,level); sides(b,level);
    Edge e{};
    e[0]=max(60*deg,gap(a.pose,b.pose));
    for(int m=1;m<=7;m++) {
        e[m]=max(e[0],a.fwd.center+b.back.center+(m-1)*37*deg);
        if(m>=2) e[m]=max(e[m],a.fwd.end+b.back.end+m*H);
    }
    return a.links.emplace(j,e).first->second;
}
bool close_boxes(const Box &a,const Box &b) {
    // sqrt(p)+sqrt(q)<N, or both squares contain the origin in their interiors.
    i64 p=a.maxnorm2(),q=b.maxnorm2();
    i64 z=N*N-p-q;
    return (z>0 && z*z>4*p*q) || (a.b<half && b.b<half);
}

// Cyclic order of three inner centers. Dihedral symmetry acts as S3
// on the three gap counts. Both signs of y are always searched.
using Gaps=array<int,3>;
vector<Gaps> patterns;
struct Case { int i,j,k,mask; };
int remaining(int i,int j,int k,int level,int mask) {
    auto &a=inner[i].b,&b=inner[j].b,&c=inner[k].b;
    if(close_boxes(a,b)||close_boxes(b,c)||close_boxes(c,a)) return 0;
    auto &ij=edge(i,j,level),&jk=edge(j,k,level),&ki=edge(k,i,level);
    if(ij[0]+jk[0]+ki[0]>turn) return 0;
    auto &ji=edge(j,i,level),&kj=edge(k,j,level),&ik=edge(i,k,level);
    int out=0;
    for(int t=0;t<int(patterns.size());t++) if(mask&(1<<t)) {
        auto [x,y,z]=patterns[t];
        if(ij[x]+jk[y]+ki[z]>turn) continue;
        if(ij[x]+ji[7-x]>turn || jk[y]+kj[7-y]>turn || ki[z]+ik[7-z]>turn) continue;
        out|=1<<t;
    }
    return out;
}
int run() {
    init_trig(); verify_constants();
    for(int i=0;i<=7;i++)
        for(int j=i;j<=7;j++)
            if(7-i-j>=j) patterns.push_back({i,j,7-i-j});
    require(patterns.size()==8);
    std::cout<<"outer counts";
    for(auto g:patterns) std::cout<<' '<<g[0]<<g[1]<<g[2];
    std::cout<<'\n';
    for(int s:{0,1}) {
        // x>=1/sqrt(2), x<1.562, |y|<=1 by containment.
        roots[s]=make_outer({5*N/8,13*N/8,(s-1)*N,s*N});
        require(roots[s]>=0);
        require(make_inner({0,N,(s-1)*N,s*N})==s);
    }
    vector<Case> now;
    for(int i=0;i<2;i++) for(int j=0;j<2;j++) for(int k=0;k<2;k++)
        now.push_back({i,j,k,(1<<patterns.size())-1});
    for(int level=1;level<=depth && !now.empty();level++) {
        vector<Case> next;
        i64 tested=0;
        array<i64,8> counts{};
        for(const auto &cur:now) {
            divide(cur.i); divide(cur.j); divide(cur.k);
            for(int i:inner[cur.i].children) if(i>=0)
            for(int j:inner[cur.j].children) if(j>=0)
            for(int k:inner[cur.k].children) if(k>=0) {
                tested++;
                int left=remaining(i,j,k,level,cur.mask);
                if(!left) continue;
                next.push_back({i,j,k,left});
                for(int t=0;t<8;t++) if(left&(1<<t)) counts[t]++;
            }
        }
        std::cout<<"level "<<level<<" tested "<<tested<<" remaining "<<next.size()<<" by pattern";
        for(i64 n:counts) std::cout<<' '<<n;
        std::cout<<std::endl;
        now.swap(next);
    }
    if(!now.empty()) {
        std::cerr<<"INCONCLUSIVE: uncovered boxes remain\n";
        return 1;
    }
    std::cout<<"PASS 3+7: every pattern excluded\n";
    return 0;
}
} // namespace cert
int main() { return cert::run(); }
