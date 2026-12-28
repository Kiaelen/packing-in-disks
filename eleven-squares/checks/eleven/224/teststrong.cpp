// Small deterministic checks of the local predicates. These examples are
// synthetic interval neighborhoods, not additional inputs to the exclusion.
#include "stress.hpp"
#include "pressure.hpp"
#include "tie224.hpp"
#include "deep224.hpp"
#include "skew224.hpp"
#include "flat224.hpp"
#include <cstdio>
using namespace cert;
int main(int argc,char**){
    if(argc!=1)return 2;
    init_trig();
    require(cs[0].lo<S);
    const sections::Stress stress(221400000);
    const sections::Pressure pressure(221400000);
    const tie224::Tilt tie(221400000);
    const tie224::Refined deep(221400000);
    const flat224::Flat flat(221400000);
    const slope224::Robust robust(221400000);
    const tie224::Strong skew(221400000,robust.cap);
    const int a[11][2]={
        {1404831,-631690},{-1595169,-220672},{104152,-1631690},
        {-895848,-1220672},{691016,1368310},{-1308984,779328},
        {404831,-631690},{-595169,-220672},{404831,368310},
        {1446524,368310},{-308984,1504990}
    };
    const int b[11][2]={
        {-539307,-309473},{-694769,-1365650},{305231,-1563910},
        {460693,-563910},{1460693,-531410},{1492475,468590},
        {0,658269},{0,1658269},{-1130375,1000000},
        {-1658269,0},{-1539307,-365650}
    };
    auto box=[](const int* t,int e){
        int x=int(i64(t[0])*N/1000000),y=int(i64(t[1])*N/1000000);
        return Box{x-e,x+e,y-e,y+e};
    };
    for(int width:{1,8,32,64,96,128,160,192,224,256}){
        for(int angle:{1,2,3,4,5}){
            sections::Pattern p,q;
            for(int i=0;i<11;i++){
                p[i].add(box(a[i],width),-angle*deg,angle*deg);
                q[i].add(box(b[i],width),tie224::ref[i]-angle*deg,tie224::ref[i]+angle*deg);
            }
            bool x=stress(p),y=pressure(p),z=tie(q),u=deep(q),v=flat(p);
            bool a=robust(p),b=skew(q);
            require(!z||u);require(!u||b);require(!v||a);
            if(width<=32&&angle==1)require(x&&y&&z);
            std::printf("%d%d%d%d%d%d%d ",x,y,z,u,v,a,b);
        }
        std::printf("width=%d\n",width);
    }
    sections::Pattern large;
    for(auto &t:large)t.add({-N,N,-N,N},-Q,Q);
    require(!stress(large)&&!pressure(large)&&!tie(large)&&!deep(large)&&!flat(large)&&!robust(large)&&!skew(large));
    std::puts("PASS local predicate checks");
}
