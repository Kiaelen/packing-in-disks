// Certified exclusion window around the tilted competitor for R <= 1107/500.
// Each box uses the square's own coordinate frame, the same angle lift at
// both endpoints, and an angle relative to label 7 after all potentials
// have been removed. The caller must assign each of labels 1..11 once,
// with one consistent choice of reflection for the entire packing.
#pragma once
#include <cstdint>

namespace tilt11 {
using wide = std::int64_t;
struct Window {
    int x, y, angle;  // millionths of a unit, unit, degree
    int dx, dy, da;   // half-widths in those same units
};
inline constexpr Window window[12] = {
    {0,0,0,0,0,0},
    {1481320, -490720, 180000000, 100000,100000,5700000},
    { 532200,  481320,  90000000, 100000,100000,5700000},
    {1130080,-1000000, 247541876, 100000,100000,5700000},
    {1658040,       0, 332654880, 100000,100000,5700000},
    {1658040,       0, 247541876, 100000,100000,5700000},
    {1412180, -618350,  90000000, 100000,100000,5700000},
    { 518680,  355000,         0, 100000,180000,      0},
    { 658040,   33360, 247541876, 100000,100000,5700000},
    {1532200,  381650,  90000000, 100000,100000,5700000},
    {1518680,  412180, 360000000, 100000,100000,5700000},
    {1130080,-1000000, 332654880, 100000,100000,5700000}
};
inline constexpr int outer_id[8] = {6,9,1,3,5,11,4,10};
inline constexpr int inner_id[3] = {7,2,8};
inline constexpr int ordered_id[11] = {7,6,9,2,1,3,5,8,11,4,10};
inline constexpr int reflected_outer_id[8] = {10,4,11,5,3,1,9,6};
inline constexpr int reflected_inner_id[3] = {7,8,2};
inline constexpr int reflected_ordered_id[11] = {7,10,4,11,8,5,3,1,2,9,6};

constexpr bool inside(wide a, wide b, wide x, wide dx, wide n) {
    return a*1000000 >= (x-dx)*n && b*1000000 <= (x+dx)*n;
}

// With reflect=true, reflect every square across the x-axis before testing.
// Set this flag consistently and use the matching ordered lists above.
template<int N=8192, int DEG=1024>
constexpr bool fits(int id,int x0,int x1,int y0,int y1,int lo,int hi,
                    bool reflect=false) {
    static_assert(0<N && N<=1000000 && 0<DEG && DEG<=1000000);
    if(id<1 || id>11 || x0>x1 || y0>y1 || lo>hi) return false;
    const Window w=window[id];
    wide a=x0, b=x1, c=reflect ? -wide(y1) : y0, d=reflect ? -wide(y0) : y1;
    constexpr wide turn=wide(360000000)*DEG;
    const wide angle=reflect ? -wide(hi) : lo;
    const wide width=(wide(hi)-lo)*1000000;
    const wide limit=wide(w.da)*DEG;
    for(int q=0;q<(id==7?1:4);++q) {
        if(inside(a,b,w.x,w.dx,N) && inside(c,d,w.y,w.dy,N)) {
            if(id==7) return lo==0 && hi==0;
            const wide x=(angle+wide(90*q)*DEG)*1000000-wide(w.angle)*DEG;
            const wide y=((x+turn/2)%turn+turn)%turn-turn/2;
            if(y>=-limit && y+width<=limit) return true;
        }
        const wide u=a,v=b;
        a=c; b=d; c=-v; d=-u;
    }
    return false;
}

template<int N=8192, int DEG=1024, class Box>
constexpr bool fits(int id,const Box& box,int lo,int hi,bool reflect=false) {
    return fits<N,DEG>(id,box.a,box.b,box.c,box.d,lo,hi,reflect);
}
} // namespace tilt11
