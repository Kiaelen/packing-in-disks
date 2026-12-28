// Validate the five-path decomposition against direct enumeration.
#include "flat224.hpp"
#include <cstdio>
using namespace cert;
int main(int argc,char**){
    if(argc!=1)return 2;
    init_trig();
    unsigned state=1;
    auto draw=[&](){state=state*1664525u+1013904223u;return state;};
    for(int z=0;z<2048;z++){
        flat224::Term e[13];
        for(int k=0;k<13;k++){
            auto p=sections::edges[k];
            e[k]={p.i,p.j,int(draw()%50001)-25000,int(draw()%50001)-25000};
        }
        int hi=z<96?2047:int(draw()>>21);
        int lo=z<96?0:int(draw()>>21)&hi;
        i64 best=-(1LL<<50);
        for(int s=0;s<2048;s++){
            if((lo&s)!=lo||(s&hi)!=s)continue;
            i64 q=0;
            for(auto [i,j,a,b]:e){
                bool u=s&(1<<i),v=s&(1<<j);
                if(u!=v)q+=u?a:-b;
            }
            best=max(best,q);
        }
        flat224::Cut c(e,13);
        require(best==c.upper(lo,hi));
        if(flat224::zeroDivergence(e))require(best<=0);
    }
    std::puts("PASS 2048 comparisons of five-path and subset maxima");
}
