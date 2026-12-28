// Three inner squares, each with x <= 0.84, and eight outer squares.
// Exclude all patterns having a gap with zero or one outer center.
// g++ -O3 -std=c++17 sparse.cpp -o sparse
#include "chain.hpp"
#include <iostream>

namespace cert {
using Pattern=array<int,3>;
vector<Pattern> patterns() {
    vector<Pattern> out;
    for(int x=0;x<=8;x++) for(int y=x;y<=8-x;y++) {
        int z=8-x-y;
        if(z<y || x>=2) continue;
        out.push_back({x,y,z});
    }
    return out;
}
struct State { int a,b,c; unsigned mask; };
unsigned remaining(int a,int b,int c,unsigned mask,const ChainTable &E,const vector<Pattern> &pats) {
    const auto &ab=E(a,b),&bc=E(b,c),&ca=E(c,a);
    if(ab[0]+bc[0]+ca[0]>turn) return 0;
    unsigned result=0;
    for(;mask;mask&=mask-1) {
        int i=__builtin_ctz(mask);
        auto [x,y,z]=pats[i];
        int r=ab[x],s=bc[y],t=ca[z];
        if(r+s+t>turn) continue;
        if(r+E(b,a)[8-x]>turn || s+E(c,b)[8-y]>turn || t+E(a,c)[8-z]>turn) continue;
        result|=1u<<i;
    }
    return result;
}
int run() {
    OuterSearch outer;
    const auto pats=patterns();
    require(pats.size()==8);
    std::cout<<"patterns";
    for(auto [a,b,c]:pats) std::cout<<" "<<a<<b<<c;
    std::cout<<std::endl;
    auto boxes=initial();
    vector<State> now;
    for(int i=0;i<8;i++)
        now.push_back({i&1,(i>>1)&1,(i>>2)&1,(1u<<pats.size())-1});
    i64 total=0;
    for(int h=1;h<=6 && !now.empty();h++) {
        vector<int> active(boxes.size());
        for(auto z:now) active[z.a]=active[z.b]=active[z.c]=1;
        Level level(boxes,active,84);
        const auto &child=level.children;
        const int extra=max(0,min(2,6-h));
        const int target=N/256;
        ChainTable E(level.boxes,outer,extra,target,84);
        i64 tested=0;
        vector<i64> counts(pats.size());
        vector<State> next;
        for(auto z:now) {
            for(int a:child[z.a]) if(a>=0)
            for(int b:child[z.b]) if(b>=0)
            for(int c:child[z.c]) if(c>=0) {
                tested++;
                unsigned mask=remaining(a,b,c,z.mask,E,pats);
                if(!mask) continue;
                next.push_back({a,b,c,mask});
                for(unsigned m=mask;m;m&=m-1) counts[__builtin_ctz(m)]++;
            }
        }
        total+=tested;
        std::cout<<"level "<<h<<" tested "<<tested<<" retained "<<next.size()<<" counts";
        for(i64 n:counts) std::cout<<" "<<n;
        std::cout<<std::endl;
        now.swap(next);
        boxes.swap(level.boxes);
    }
    if(!now.empty()) {
        std::cerr<<"INCONCLUSIVE: unresolved products remain\n";
        return 1;
    }
    std::cout<<"PASS 3+8: all patterns with a gap count below two excluded, "<<total<<" products tested\n";
    return 0;
}
}
int main() { return cert::run(); }
