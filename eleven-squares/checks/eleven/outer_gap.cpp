#include "brgeo.hpp"
#include <cstdio>
#include <cstdlib>
namespace cert {
unsigned long long num=0,pass=0;
int mx=0;
constexpr int target=38328;
void search(Box a,Box b,int l) {
    if(!a.outer()||!b.outer())return;
    ++num;
    mx=max(mx,l);
    Pose p(a),q(b);
    int g=gap(p,q,0)+q.beta_min-p.beta_max;
    if(g>=target){++pass;return;}
    if(a.b-a.a==1){
        std::printf("unresolved %d %d %d %d %.7f deg\n",a.a,a.c,b.a,b.c,g/double(deg));
        std::exit(1);
    }
    for(int i=0;i<4;i++)for(int j=0;j<4;j++)search(a.child(i),b.child(j),l+1);
}
}
int main(){
    using namespace cert;
    init_trig();
    for(int i=-1;i<=0;i++)for(int j=-1;j<=0;j++)
        search({0,2*N,i*2*N,(i+1)*2*N},{0,2*N,j*2*N,(j+1)*2*N},0);
    std::printf("PASS %d/1024 degrees. Boxes checked %llu leaves %llu maxdepth %d\n",target,num,pass,mx);
}
