// Additional tilted-site window for R <= 1107/500.
// Apply the same label permutation and reflection in every test.
// Local coordinates and angles follow the convention in tilt.hpp.
#pragma once
#include <cstdint>
namespace fringe11 {
using wide = std::int64_t;
struct Window {
    int xl,xh,yl,yh,lo,hi; // thousandths of a side or a degree
};
inline constexpr Window window[12] = {
    {     0,     0,     0,     0,     0,     0},
    {  1440,  1550,  -540,  -350,175711,184289},
    {   515,   565,   452,   500, 88511, 91489},
    {  1060,  1210, -1070,  -905,242541,251118},
    {  1580,  1660,   -90,   115,326531,336247},
    {  1630,  1660,   -35,    50,243968,249692},
    {  1295,  1440,  -800,  -570, 84006, 95994},
    {   505,   540,   300,   440,     0,     0},
    {   635,   670,   -10,    80,244254,249406},
    {  1510,  1590,   235,   415, 85427, 94573},
    {  1495,  1555,   340,   430,357710,362290},
    {   960,  1250, -1170,  -860,325679,337099}
};
inline constexpr int outer_id[8] = {6,9,1,3,5,11,4,10};
inline constexpr int inner_id[3] = {7,2,8};
inline constexpr int ordered_id[11] = {7,6,9,2,1,3,5,8,11,4,10};
inline constexpr int reflected_outer_id[8] = {10,4,11,5,3,1,9,6};
inline constexpr int reflected_inner_id[3] = {7,8,2};
inline constexpr int reflected_ordered_id[11] = {7,10,4,11,8,5,3,1,2,9,6};

template<int N=8192, int DEG=1024>
constexpr bool fits(int id,int x0,int x1,int y0,int y1,int lo,int hi,
                    bool reflect=false) {
    static_assert(0<N && N<=1000000 && 0<DEG && DEG<=1000000);
    if(id<1 || id>11 || x0>x1 || y0>y1 || lo>hi) return false;
    const Window w=window[id];
    wide a=x0,b=x1,c=reflect ? -wide(y1) : y0,d=reflect ? -wide(y0) : y1;
    constexpr wide turn=wide(360000)*DEG;
    const wide angle=reflect ? -wide(hi) : lo;
    const wide width=(wide(hi)-lo)*1000;
    for(int q=0;q<(id==7?1:4);++q) {
        if(a*1000>=wide(w.xl)*N && b*1000<=wide(w.xh)*N &&
           c*1000>=wide(w.yl)*N && d*1000<=wide(w.yh)*N) {
            if(id==7) return lo==0 && hi==0;
            const wide x=(angle+wide(90*q)*DEG)*1000-wide(w.lo)*DEG;
            const wide y=(x%turn+turn)%turn;
            if(y+width<=wide(w.hi-w.lo)*DEG) return true;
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
} // namespace fringe11
