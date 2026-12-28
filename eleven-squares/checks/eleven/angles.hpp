// Integer angle enclosures. Units are 1/1024 degree.
// All partial sums and endpoint comparisons are directed outwards.
#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <stdexcept>

namespace cert {
using std::min;
using std::max;
using i64 = std::int64_t;
using wide = __int128_t;
constexpr int deg=1024, Q=90*deg, H=Q/2, turn=4*Q;
constexpr i64 S=1000000000LL;
struct Enclosure { int lo,hi; };
inline Enclosure neg(Enclosure v) { return {-v.hi,-v.lo}; }
inline Enclosure sn[Q+1], cs[Q+1];
inline void require(bool ok) {
    if(!ok) throw std::logic_error("integer certificate condition failed");
}
inline i64 ceildiv(wide a, wide b) { return i64((a+b-1)/b); }

// 3.141592653 < pi < 3.141592654. See the Machin check in the companion file.
// Taylor sums of degrees 19 and 17 enclose sin(x) over [0,pi/2].
inline void init_trig() {
    for(int k=0;k<=Q;k++) {
        i64 x=i64(k)*3141592653LL/(2*Q);
        i64 y=ceildiv(i64(k)*3141592654LL,2*Q);
        i64 a=x,b=y,lo=a,hi=b;
        for(int n=3;n<=19;n+=2) {
            wide den=wide(S)*S*n*(n-1);
            a=i64(wide(a)*x*x/den);
            b=ceildiv(wide(b)*y*y,den);
            if(n%4==3) {
                lo-=b;
                if(n!=19) hi-=a;
            } else {
                lo+=a; hi+=b;
            }
        }
        require(lo<=hi && lo<=S && hi>=0);
        sn[k]={int(max(i64(0),lo)),int(min(S,hi))};
    }
    for(int k=0;k<=Q;k++) cs[k]=sn[Q-k];
}
inline i64 upper(int a,int b,int u) {
    return i64(a)*(a<0?cs[u].lo:cs[u].hi)
          +i64(b)*(b<0?sn[u].lo:sn[u].hi);
}

// Lower bound for the first feasible u in [l,h] satisfying
// a*cos(u)+b*sin(u)>=t, with 0<=l<=h<=Q. The sentinel means no solution.
// A maximum can occur at an interior point only when a,b>0 (or a=b=0).
// In that case the derivative b*cos(u)-a*sin(u) must vanish there.
constexpr int impossible=8*Q;
inline int first(int a,int b,int t,int l,int h) {
    i64 target=i64(t)*S;
    if(upper(a,b,l)>=target) return l;
    if(t>0 && a*a+b*b<t*t) return impossible;
    bool peak=(a>0 && b>0 && upper(b,-a,l)>=0);
    auto maybe=[&](int m) {
        return upper(a,b,m)>=target || (peak && upper(-b,a,m)>=0);
    };
    if(!maybe(h)) return impossible;
    while(h-l>1) {
        int m=(l+h)/2;
        if(maybe(m)) h=m;
        else l=m;
    }
    return l;
}

// Angle of (x,y) in the right half-plane. Only used for x>=0.
// For a rectangle touching the origin, overestimate the range.
inline int arg_lo(int x,int y) {
    if(x==0 && y==0) return -Q;
    if(y==0) return 0;
    if(x==0) return y>0?Q:-Q;
    int l=0,h=Q;
    int p=y<0?-y:y;
    while(h-l>1) {
        int m=(l+h)/2;
        if(y>0 ? upper(-p,x,m)<=0 : upper(p,-x,m)>0) l=m;
        else h=m;
    }
    return y>0?l:-h;
}

// Lower bound on acos(clamp(t/sqrt(m),-1,1)). The numerator is signed.
inline int ac_lo(i64 t, i64 m) {
    require(m>0);
    if(t==0) return Q;
    wide r=wide(t)*t;
    if(r>=m) return t<0?2*Q:0;
    r*=wide(S)*S;
    int l=0,h=Q;
    while(h-l>1) {
        int z=(l+h)/2;
        auto v=(t<0?cs[z].hi:cs[z].lo);
        wide p=wide(v)*v*m;
        if(t<0?p>r:p>=r) l=z; else h=z;
    }
    return t>0?l:2*Q-h;
}
} // namespace cert
