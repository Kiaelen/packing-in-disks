// Validate integer slope minimization against direct bounded enumeration.
#include "slope224.hpp"
#include <cstdio>
#include <cmath>
using namespace cert;
using namespace cert::slope224;
int main(int argc,char**){
    if(argc!=1)return 2;
    init_trig();
    Robust test(221386685);
    unsigned state=5678;
    auto draw=[&](){state=1664525u*state+1013904223u;return int(state>>16);};
    for(int run=0;run<1000;run++){
        constexpr int B=4;
        Term t[14];Range r[14];
        for(int k=0;k<14;k++){
            int d=run<500?2*B+1:71;
            t[k]={0,0,draw()%d-d/2,draw()%d-d/2};
            r[k]={draw()%13,draw()%13};
        }
        auto weight=[&](std::initializer_list<int> z){
            i64 v=0;int i=0;
            for(int c:z){v+=fee(t[i],r[i],c);i++;}
            return v;
        };
        i64 m=1LL<<50,n=m;
        for(int u=-B;u<=B;u++)for(int v=-B;v<=B;v++)for(int w=-B;w<=B;w++){
            int x=-u-w,y=u+w-v;
            if(std::abs(y)<=B)m=min(m,weight({u,u,v,w,x,x,-w,x,v,v,w,y,y}));
            int s=u+v,h=s-w;
            for(int b=-B/2;b<=B/2;b++){
                int c=h-b;if(std::abs(c)>B/2)continue;
                n=min(n,weight({-c,u,u,w,v,-v,v,w,b,-s,h,-w,s,-s}));
            }
        }
        require(network(t,r,B)==m);require(skewNetwork(t,r,B)==n);
    }
    std::puts("PASS 1000 tests of both slope networks");
    // Integer points in a disk cap, including each sign quadrant.
    for(int i=0;i<10000;i++){
        int x=draw()%27001-13500,y=draw()%27001-13500;
        int X=std::abs(x)+half,Y=std::abs(y)+half;
        if(wide(X*X+Y*Y)*Cap::den*Cap::den>test.cap.r2)continue;
        int a=draw()%40001-20000,b=draw()%40001-20000;
        int width=draw()%400;
        sections::Envelope z;
        z.add({x-width,x+width,y-width,y+width},0,0);
        require(i64(x)*a+i64(y)*b<=test.cap.support(z,a,b));
        Pattern p{};i64 H[11]{};
        int k=draw()&1,j=draw()%11;
        p[j]=z;
        H[j]=test.cap.support(z,test.gx[j],test.gy[j],test.wall[j]);
        int w=draw()%20000+1,sgn=(draw()&1)?1:-1,E=1+draw()%(44*deg);
        int v=std::max(0,half+(draw()&1?1:-1)*(k?y:x));
        i64 s=test.share(p,H,j,k,w,v,E,sgn);
        int m=draw()%(E+1);
        long double t=m*std::acos(-1.L)/(180.L*deg);
        long double val=(i64(x)*test.gx[j]+i64(y)*test.gy[j]-H[j])/(long double)test.degree[j];
        val+=w*((sgn*(k?-x:y)-half)*std::sin(t)+v*(1-std::cos(t)));
        require(val<=s*m+1e-4L);
    }
    std::puts("PASS cap and shared support samples");
}
