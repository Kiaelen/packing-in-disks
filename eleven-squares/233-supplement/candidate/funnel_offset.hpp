// Nineteen directed boxes, each an eight-square impossibility certificate.
// Start from offset11::all and intersect masks for all required labels.
// A nonzero intersection certifies that the entire packing is impossible
// at radius <= R_*. The unconstrained IDs 6, 8, 9 need no testing.
#pragma once
#include "funnel.hpp"
namespace offset11 {
using wide = funnel11::wide;
using bits = std::uint32_t;
inline constexpr bits all=(bits(1)<<19)-1;
struct Bounds { int x0,x1,y0,y1,a0,a1; };
constexpr Bounds bounds(int id,int k) {
    switch(id) {
    case 7:  return {-45,55,-125,125,0,0};
    case 2:  return {-55,65,-60,40,-15,15};
    case 1:  return {-60,55,-110,75,-20,20};
    case 3:  return {-75,75,-110,90,-10,10};
    case 5:  return {-60,10,k/2,k,-k-14,-k};
    case 11: return {-65,65,-75,75,-(17*k/20),-(2*k/5)};
    case 4:  return {-65,-11,-50,50,-(7*k/10),-(2*k/5)};
    case 10: return {-45,65,-150,-(k/2),-7,7};
    default: return {};
    }
}
constexpr wide angle_lower(int a) {return wide(a)*(a>=0?57296:57295)+1;}
constexpr wide angle_upper(int a) {return wide(a)*(a>=0?57295:57296)-1;}

template<int N=8192,int DEG=1024>
constexpr bits mask(int id,int x0,int x1,int y0,int y1,int lo,int hi,bits wanted=all) {
    static_assert(0<N && N<=1000000 && 0<DEG && DEG<=1000000);
    if(id<1 || id>11 || x0>x1 || y0>y1 || lo>hi) return 0;
    wanted &= all;
    if(id==6 || id==8 || id==9 || !wanted) return wanted;
    const auto w=funnel11::window[id];
    wide a=x0,b=x1,c=y0,d=y1;
    constexpr wide turn=wide(360000000)*DEG;
    const wide span=(wide(hi)-lo)*1000000;
    const bool fixed=(id==7 || id==2 || id==1 || id==3);
    bits result=0;
    for(int q=0;q<(id==7?1:4);++q) {
        const wide x=(wide(lo)+wide(90*q)*DEG)*1000000-wide(w.angle)*DEG;
        const wide angle=((x+turn/2)%turn+turn)%turn-turn/2;
        const wide left=a*1000000-wide(w.x)*N;
        const wide right=b*1000000-wide(w.x)*N;
        const wide low=c*1000000-wide(w.y)*N;
        const wide high=d*1000000-wide(w.y)*N;
        if(left>=wide(-80000)*N && right<=wide(80000)*N &&
           low>=wide(-160000)*N && high<=wide(240000)*N) {
            for(int r=0;r<(fixed?1:19);++r) {
                const bits bit=fixed?wanted:(bits(1)<<r);
                if(!(wanted&bit))continue;
                const auto h=bounds(id,50+10*r);
                if(left<(wide(h.x0)*1000+1)*N || right>(wide(h.x1)*1000-1)*N ||
                   low<(wide(h.y0)*1000+1)*N || high>(wide(h.y1)*1000-1)*N)continue;
                if(id==7 ? (lo==0 && hi==0) :
                   (angle>=angle_lower(h.a0)*DEG && angle+span<=angle_upper(h.a1)*DEG))
                    result|=bit;
            }
        }
        const wide u=a,v=b;
        a=c; b=d; c=-v; d=-u;
    }
    return result;
}

template<int N=8192,int DEG=1024,class Box>
constexpr bits mask(int id,const Box& box,int lo,int hi,bits wanted=all) {
    return mask<N,DEG>(id,box.a,box.b,box.c,box.d,lo,hi,wanted);
}
} // namespace offset11

