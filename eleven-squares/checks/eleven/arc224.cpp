// Width of the component of the 1.333-circle containing the center ray.
#include "angles.hpp"
#include <cstdio>
namespace cert {
constexpr i64 W=1LL<<19, Z=W/2;
unsigned long long visits=0, pruned=0;
int level=0;
i64 square(i64 x){return x*x;}
int extent(i64 a,i64 b,i64 c){
    auto ac=[](i64 u){return ac_lo(1000*u,square(1333*W));};
    int h=min(ac(b-Z),ac(-c-Z)-Q);
    if((a+Z)*1000<1333*W&&c<0)h=min(h,ac(-a-Z)-2*Q);
    return h;
}
void verify(i64 a,i64 c,i64 side,int depth){
    i64 b=a+side,d=c+side;
    if(c>b||square(b)+square(d)<square(W)
      ||250000*(square(a+Z)+square(c+Z))>1225449*square(W)){
        ++pruned;return;
    }
    ++visits;level=max(depth,level);
    int l=extent(a,b,c)+extent(a,b,-d);
    if(l>=40730)return;
    require(side>=2);
    i64 s=side/2;
    for(i64 x:{a,a+s})for(i64 y:{c,c+s})verify(x,y,s,depth+1);
}
}
int main(){
    using namespace cert;
    init_trig();
    verify(0,0,2*W,0);
    std::printf("PASS 40730/1024 degrees. Checked %llu, discarded %llu, depth %d\n",visits,pruned,level);
}

