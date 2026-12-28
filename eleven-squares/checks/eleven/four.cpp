// Four inner centers and seven outer centers in a disk of radius 2.214.
// g++ -O3 -std=c++17 four.cpp -o four
#include "chain.hpp"
#include <iostream>

namespace cert {
using Pattern=array<int,4>;

// Choose the least representative under all rotations and reversals.
vector<Pattern> patterns() {
    vector<Pattern> out;
    int total=0;
    for(int a=0;a<=7;a++) for(int b=0;b<=7-a;b++) for(int c=0;c<=7-a-b;c++) {
        Pattern v{a,b,c,7-a-b-c},least=v;
        total++;
        for(int i=0;i<4;i++) for(int s:{1,3}) {
            Pattern p{};
            for(int j=0;j<4;j++) p[j]=v[(i+s*j)%4];
            least=min(least,p);
        }
        if(least==v) out.push_back(v);
    }
    require(total==120 && out.size()==20);
    return out;
}
struct State { int a,b,c,d; unsigned mask; };

unsigned remaining(int a,int b,int c,int d,unsigned mask,
                   const ChainTable &E,const vector<Pattern> &pats) {
    const auto &ab=E(a,b),&bc=E(b,c),&cd=E(c,d),&da=E(d,a);
    if(ab[0]+bc[0]+cd[0]+da[0]>turn) return 0;
    unsigned result=0;
    for(;mask;mask&=mask-1) {
        int i=__builtin_ctz(mask);
        auto [x,y,z,w]=pats[i];
        int r=ab[x],s=bc[y],t=cd[z],u=da[w];
        if(r+s+t+u>turn) continue;
        // Each edge and the opposite path together cover one turn.
        if(r+E(b,a)[7-x]>turn || s+E(c,b)[7-y]>turn ||
           t+E(d,c)[7-z]>turn || u+E(a,d)[7-w]>turn) continue;
        // A two-edge path also has its own bound, skipping its middle
        // inner square but keeping all intervening outer squares.
        if(max(r+s,E(a,c)[x+y])+max(t+u,E(c,a)[z+w])>turn) continue;
        if(max(s+t,E(b,d)[y+z])+max(u+r,E(d,b)[w+x])>turn) continue;
        result|=1u<<i;
    }
    return result;
}

int run() {
    OuterSearch outer;
    const auto pats=patterns();
    std::cout<<"patterns";
    for(auto [a,b,c,d]:pats) std::cout<<" "<<a<<b<<c<<d;
    std::cout<<std::endl;

    auto boxes=initial();
    vector<State> now;
    for(int i=0;i<16;i++)
        now.push_back({i&1,(i>>1)&1,(i>>2)&1,(i>>3)&1,(1u<<pats.size())-1});
    i64 total=0;
    for(int h=1;h<=10 && !now.empty();h++) {
        vector<int> active(boxes.size());
        for(auto z:now) active[z.a]=active[z.b]=active[z.c]=active[z.d]=1;
        Level level(boxes,active);
        const auto &child=level.children;
        const int extra=max(0,min(2,6-h));
        const int target=h<=6?N/256:h==7?N/1024:N/4096;
        ChainTable E(level.boxes,outer,extra,target);

        i64 tested=0;
        vector<i64> counts(pats.size());
        vector<State> next;
        for(auto z:now) {
            for(int a:child[z.a]) if(a>=0)
            for(int b:child[z.b]) if(b>=0)
            for(int c:child[z.c]) if(c>=0)
            for(int d:child[z.d]) if(d>=0) {
                tested++;
                unsigned mask=remaining(a,b,c,d,z.mask,E,pats);
                if(!mask) continue;
                next.push_back({a,b,c,d,mask});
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
    std::cout<<"PASS 4+7: all patterns excluded at R <= 2.214, "<<total<<" products tested\n";
    return 0;
}
} // namespace cert
int main() { return cert::run(); }
