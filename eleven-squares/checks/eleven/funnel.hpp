// Certified input window for the R_* neighborhood of the 11-square layout.
// All intervals are closed. Requires C++17. No floating-point operations.
// A caller must assign the eleven different labels exactly once. Every
// center and angle box must be a sound enclosure in a COMMON orientation
// relative to the original frame of label 7, for which the angle is zero.
// A simultaneous reflection is permitted before calling these functions.
#pragma once
#include <cstdint>

namespace funnel11 {
using wide = std::int64_t;
struct Window {
    int x, y, angle;    // millionths of a side, side, degree
    int dx, dy, da;     // thousandths of a side, side, radian
};
inline constexpr Window window[12] = {
    {0,0,0,0,0,0},
    {1476229, -497859, 180000000,  55,100, 50},  // 1
    { 540184,  476229,  90000000,  45, 40, 40},  // 2
    {1474062,  502141, 180000000,  75,110, 60},  // 3
    {1656666,       0, 331957908,  75, 95,100},  // 4
    {1656666,       0, 246777622,  40,115,130},  // 5
    {1397530, -640433,  90000000, 120,170,100},  // 6
    { 523771,  375000,         0,  45,125,  0},  // 7
    { 656666,   32953, 246777622,  40, 85,130},  // 8
    {1540184,  359567,  90000000,  55,140, 70},  // 9
    {1523771,  397530, 360000000,  40,100, 55},  // 10
    {1128253,-1000000, 331957908,  90,110,100}   // 11
};
inline constexpr int outer_id[8] = {6,9,1,3,5,11,4,10};
inline constexpr int inner_id[3] = {7,2,8};
inline constexpr int ordered_id[11] = {7,6,9,2,1,3,5,8,11,4,10};

constexpr bool inside(wide a,wide b,wide x,wide dx,wide n) {
    const wide d=dx*1000-1;
    return a*1000000 >= (x-d)*n && b*1000000 <= (x+d)*n;
}

// lo and hi are bounds in DEG units per degree on the ACTUAL local x-axis
// angle relative to label 7, after removing any graph potential. The same
// unwrapped lift must be used for the two endpoints. The frame may differ
// by a quarter-turn, except on 7 which fixes the global rotation.
template<int N=8192, int DEG=1024>
constexpr bool fits(int id,int x0,int x1,int y0,int y1,int lo,int hi) {
    static_assert(0<N && N<=1000000 && 0<DEG && DEG<=1000000);
    if(id<1 || id>11 || x0>x1 || y0>y1 || lo>hi) return false;
    const Window w=window[id];
    wide a=x0,b=x1,c=y0,d=y1;
    constexpr wide turn=wide(360000000)*DEG;
    const wide width=(wide(hi)-lo)*1000000;
    const wide limit=(wide(w.da)*57295-1)*DEG;
    for(int q=0;q<(id==7?1:4);++q) {
        if(inside(a,b,w.x,w.dx,N) && inside(c,d,w.y,w.dy,N)) {
            if(id==7) return lo==0 && hi==0;
            const wide x=(wide(lo)+wide(90*q)*DEG)*1000000-wide(w.angle)*DEG;
            const wide y=((x+turn/2)%turn+turn)%turn-turn/2;
            if(y>=-limit && y+width<=limit) return true;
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
} // namespace funnel11

