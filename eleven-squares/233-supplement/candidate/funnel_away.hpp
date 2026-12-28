// Directed eight-square exclusion. Apply away11::fits to all required labels.
// Labels 6, 8 and 9 have no restrictions.
#pragma once
#include "funnel_offset.hpp"
namespace away11 {
using wide = funnel11::wide;
inline constexpr offset11::Bounds width[12] = {
    {0,0,0,0,0,0}, {-60,55,-110,75,-20,20}, {-55,65,-60,40,-15,15},
    {-10,55,-90,10,-10,10}, {-65,-14,-50,50,-90,-45}, {-60,10,65,180,-150,-45},
    {0,0,0,0,0,0}, {-45,55,-125,125,0,0}, {0,0,0,0,0,0}, {0,0,0,0,0,0},
    {-45,65,-150,-64,-12,12}, {-55,55,-50,50,-100,-30}
};

template<int N=8192, int DEG=1024>
constexpr bool fits(int id,int x0,int x1,int y0,int y1,int lo,int hi) {
    static_assert(0<N && N<=1000000 && 0<DEG && DEG<=1000000);
    if(id<1 || id>11 || x0>x1 || y0>y1 || lo>hi) return false;
    if(id==6 || id==8 || id==9) return true;
    const auto w=funnel11::window[id];
    const auto h=width[id];
    wide a=x0,b=x1,c=y0,d=y1;
    constexpr wide turn=wide(360000000)*DEG;
    const wide span=(wide(hi)-lo)*1000000;
    for(int q=0;q<(id==7?1:4);++q) {
        const wide x=(wide(lo)+wide(90*q)*DEG)*1000000-wide(w.angle)*DEG;
        const wide angle=((x+turn/2)%turn+turn)%turn-turn/2;
        const wide left=a*1000000-wide(w.x)*N;
        const wide right=b*1000000-wide(w.x)*N;
        const wide low=c*1000000-wide(w.y)*N;
        const wide high=d*1000000-wide(w.y)*N;
        if(left>=(wide(h.x0)*1000+1)*N && right<=(wide(h.x1)*1000-1)*N &&
           low>=(wide(h.y0)*1000+1)*N && high<=(wide(h.y1)*1000-1)*N) {
            if(id==7) return lo==0 && hi==0;
            if(angle>=offset11::angle_lower(h.a0)*DEG &&
               angle+span<=offset11::angle_upper(h.a1)*DEG) return true;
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
} // namespace away11
