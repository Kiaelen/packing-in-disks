// Exclusion windows for the shifted branches at R <= 1107/500.
// All eleven labels must use the same window k and the same reflection.
// The label order, frame convention, and integer units expected of the
// caller agree with tilt.hpp. The table entries themselves use thousandths.
#pragma once
#include <cstdint>
namespace side_extended11 {
using wide = std::int64_t;
struct Window {
    int xl,xh,yl,yh,lo,hi; // thousandths of a side or a degree
};
inline constexpr int count = 3;
inline constexpr Window window[count][12] = {
    {
        {     0,     0,     0,     0,     0,     0},
        {  1445,  1480,  -544,  -504,179027,180973},
        {   543,   559,   455,   467, 89370, 90630},
        {  1474,  1504,   452,   494,179027,180973},
        {  1615,  1651,   -34,    34,329205,332069},
        {  1648,  1662,   -14,    14,244712,246315},
        {     0,     0,     0,     0,     0,     0},
        {   360,   700,   250,   450,     0,     0},
        {     0,     0,     0,     0,     0,     0},
        {     0,     0,     0,     0,     0,     0},
        {  1532,  1546,   351,   373,359370,360630},
        {  1089,  1166, -1042,  -958,328862,332412}
    },
    {
        {     0,     0,     0,     0,     0,     0},
        {  1434,  1456,  -566,  -544,179198,180802},
        {   579,   593,   439,   453, 89313, 90687},
        {  1488,  1517,   428,   457,179198,180802},
        {  1618,  1648,   -28,    28,327407,329812},
        {  1614,  1631,   113,   140,237955,239902},
        {     0,     0,     0,     0,     0,     0},
        {   360,   700,   250,   450,     0,     0},
        {     0,     0,     0,     0,     0,     0},
        {     0,     0,     0,     0,     0,     0},
        {  1544,  1566,   306,   337,359198,360802},
        {  1112,  1153, -1013,  -972,327349,329869}
    },
    {
        {     0,     0,     0,     0,     0,     0},
        {  1441,  1463,  -562,  -526,179256,180744},
        {   572,   590,   441,   457, 89542, 90458},
        {  1482,  1508,   435,   474,179198,180802},
        {  1623,  1643,   -18,    18,327914,329517},
        {  1617,  1635,    60,   143,237949,241613},
        {     0,     0,     0,     0,     0,     0},
        {   543,   559,   314,   350,     0,     0},
        {     0,     0,     0,     0,     0,     0},
        {     0,     0,     0,     0,     0,     0},
        {  1542,  1559,   318,   347,359370,360630},
        {  1116,  1156, -1013,  -969,327914,329517}
    }
};
inline constexpr int outer_id[8] = {6,9,1,3,5,11,4,10};
inline constexpr int inner_id[3] = {7,2,8};
inline constexpr int ordered_id[11] = {7,6,9,2,1,3,5,8,11,4,10};
inline constexpr int reflected_outer_id[8] = {10,4,11,5,3,1,9,6};
inline constexpr int reflected_inner_id[3] = {7,8,2};
inline constexpr int reflected_ordered_id[11] = {7,10,4,11,8,5,3,1,2,9,6};

template<int N=8192, int DEG=1024>
constexpr bool fits(int k,int id,int x0,int x1,int y0,int y1,int lo,int hi,
                    bool reflect=false) {
    static_assert(0<N && N<=1000000 && 0<DEG && DEG<=1000000);
    if(k<0 || k>=count || id<1 || id>11 || x0>x1 || y0>y1 || lo>hi) return false;
    if(id==6 || id==8 || id==9) return true; // No condition at these labels.
    const Window w=window[k][id];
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
constexpr bool fits(int k,int id,const Box& box,int lo,int hi,bool reflect=false) {
    return fits<N,DEG>(k,id,box.a,box.b,box.c,box.d,lo,hi,reflect);
}
} // namespace side_extended11
