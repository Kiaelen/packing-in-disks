// Additional certified window. Use distal11::fits for ALL eleven labels.
// Do not mix per-label tests from different windows within one packing.
#pragma once
#include "funnel.hpp"

namespace distal11 {
using wide = funnel11::wide;
struct Width { int x,y,a; };
inline constexpr Width width[12] = {
    {0,0,0}, {75,145,85}, {55,45,45}, {105,155,105},
    {75,135,85}, {35,65,60}, {140,210,130}, {45,125,0},
    {25,50,45}, {75,195,105}, {45,100,40}, {145,150,100}
};

template<int N=8192, int DEG=1024>
constexpr bool fits(int id,int x0,int x1,int y0,int y1,int lo,int hi) {
    static_assert(0<N && N<=1000000 && 0<DEG && DEG<=1000000);
    if(id<1 || id>11 || x0>x1 || y0>y1 || lo>hi) return false;
    const auto w=funnel11::window[id];
    const auto r=width[id];
    wide a=x0,b=x1,c=y0,d=y1;
    constexpr wide turn=wide(360000000)*DEG;
    const wide span=(wide(hi)-lo)*1000000;
    const wide limit=(wide(r.a)*57295-1)*DEG;
    for(int q=0;q<(id==7?1:4);++q) {
        if(funnel11::inside(a,b,w.x,r.x,N) && funnel11::inside(c,d,w.y,r.y,N)) {
            if(id==7) return lo==0 && hi==0;
            const wide x=(wide(lo)+wide(90*q)*DEG)*1000000-wide(w.angle)*DEG;
            const wide y=((x+turn/2)%turn+turn)%turn-turn/2;
            if(y>=-limit && y+span<=limit) return true;
        }
        const wide u=a,v=b;
        a=c; b=d; c=-v; d=-u;
    }
    return false;
}

template<int N=8192, int DEG=1024, class Box>
constexpr bool fits(int id,const Box& box,int lo,int hi) {
    return fits<N,DEG>(id,box.a,box.b,box.c,box.d,lo,hi);
}
} // namespace distal11

