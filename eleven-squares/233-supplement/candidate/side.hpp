// Exclusion windows for the shifted branches at R <= 1107/500.
// All eleven labels must use the same window k and the same reflection.
// The label order, frame convention, and integer units expected of the
// caller agree with tilt.hpp. The table entries themselves use thousandths.
#pragma once
#include <cstdint>
namespace side11 {
using wide = std::int64_t;
struct Window {
    int xl,xh,yl,yh,lo,hi; // thousandths of a side or a degree
};
inline constexpr int count = 3;
inline constexpr Window window[count][12] = {
    {
        {     0,     0,     0,     0,     0,     0},
        {  1450,  1485,  -545,  -480,178282,181718},
        {   555,   572,   452,   472, 88855, 91145},
        {  1465,  1510,   435,   520,178282,181718},
        {  1605,  1660,   -82,    20,328619,333084},
        {  1638,  1660,   -30,    25,243972,246835},
        {  1315,  1385,  -768,  -660, 87710, 92290},
        {   538,   546,   325,   355,     0,     0},
        {   644,   658,    -3,    17,243972,246835},
        {  1550,  1592,   230,   325, 87824, 92176},
        {  1530,  1555,   328,   368,358855,361145},
        {   975,  1190, -1160,  -940,325425,336278}
    },
    {
        {     0,     0,     0,     0,     0,     0},
        {  1442,  1462,  -560,  -530,179141,180859},
        {   563,   573,   446,   456, 89428, 90572},
        {  1485,  1510,   435,   470,179141,180859},
        {  1620,  1650,    -5,    22,328176,329893},
        {  1630,  1645,    65,    88,240315,242033},
        {  1295,  1380,  -795,  -670, 87138, 92862},
        {   545,   553,   308,   325,     0,     0},
        {   634,   642,    98,   110,240601,241746},
        {  1555,  1602,   205,   300, 87424, 92576},
        {  1542,  1555,   330,   350,359542,360458},
        {  1125,  1175, -1000,  -950,327431,330638}
    },
    {
        {     0,     0,     0,     0,     0,     0},
        {  1425,  1445,  -585,  -560,179313,180687},
        {   584,   596,   430,   442, 89428, 90572},
        {  1500,  1525,   410,   440,179313,180687},
        {  1620,  1650,   -25,    25,326480,328198},
        {  1610,  1630,   120,   150,236903,238620},
        {  1305,  1335,  -780,  -745, 88969, 91031},
        {   558,   568,   310,   325,     0,     0},
        {   615,   627,   128,   146,237074,238448},
        {  1580,  1600,   220,   245, 89313, 90687},
        {  1555,  1570,   295,   315,359542,360458},
        {  1125,  1155, -1003,  -970,326480,328198}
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
} // namespace side11
