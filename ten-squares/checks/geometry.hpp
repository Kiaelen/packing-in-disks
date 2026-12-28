// Box geometry for the three-inner-square case. Requires C++17 and __int128.
#pragma once
#include "angles.hpp"

namespace cert {
constexpr int depth=8, N=1<<depth, half=N/2;
inline int sq(int x) { return x*x; }
struct Box {
    int a,b,c,d; // x in [a,b]/N, y in [c,d]/N, in the square's own frame
    Box reflect() const { return {a,b,-d,-c}; }
    Box child(int j) const {
        int x=(a+b)/2,y=(c+d)/2;
        require(b-a==d-c && b-a>=2 && 2*x==a+b && 2*y==c+d);
        return {j&2?x:a,j&2?b:x,j&1?y:c,j&1?d:y};
    }
    int near_y() const { return max(0,max(c,-d)); }
    int maxnorm2() const { return sq(b)+sq(max(-c,d)); }
    // Necessary condition for a "narrow" square (d < 1 and x < 0.80657).
    bool inner() const {
        return near_y()<=b && sq(a)+sq(near_y())<=N*N && a*100000<=80657*N;
    }
    bool outer() const {
        return near_y()<=b && maxnorm2()>=N*N
            && sq(a+half)+sq(near_y()+half)<=9*N*N/2;
    }
};
struct Pose {
    int beta_min, beta_max; // beta = center angle minus local x-axis angle
    int w[4];               // maxima of x,y,-x,-y
    explicit Pose(const Box &r)
        : beta_min(max(-H,arg_lo(r.c>=0?r.b:r.a,r.c))),
          beta_max(min( H,-arg_lo(r.d<=0?r.b:r.a,-r.d))),
          w{r.b,r.d,-r.a,-r.c} {
        require(beta_min<=beta_max);
    }
};

// For a directed center gap Delta in [0,pi] the local axes differ by
// delta = Delta + beta_i - beta_j. Write delta=z*Q+u in four quadrants.
// Project onto each face normal of either square. For fixed z and normal,
// a*cos(u)+b*sin(u)>=t is necessary, with a,b enlarged and t reduced.
// A gap exceeding pi always passes a lower bound capped at pi.
inline int gap(const Pose &i,const Pose &j) {
    int best=2*Q;
    int L=i.beta_min-j.beta_max, U=i.beta_max-j.beta_min;
    for(int z=-1;z<=2;z++) {
        int l=max(0,L-z*Q), h=min(Q,best+U-z*Q);
        if(l>h) continue;
        int bound=impossible;
        for(int k=0;k<4;k++) {
            int p=(k-z+4)%4;
            bound=min(bound,first(j.w[p]-half,j.w[(p+3)%4]-half,
                                  half-i.w[(k+2)%4],l,h));
            p=(k+z+4)%4;
            bound=min(bound,first(i.w[p]-half,i.w[(p+1)%4]-half,
                                  half-j.w[(k+2)%4],l,h));
            if(bound==l) break;
        }
        best=min(best,max(0,bound+z*Q-U));
        if(best==0) break;
    }
    return best;
}

// 1.306562 < r0 < 1.306563. A lower bound on the counterclockwise
// extent of the component containing the center ray on the r0-circle.
constexpr int base=1000000, rr_lo=1306562, rr_hi=1306563;
inline int circle_ac(int t) {
    i64 p=i64(t>=0?rr_lo:rr_hi)*N;
    return ac_lo(i64(t)*base,p*p);
}
inline int extent(const Box &o,const Pose &p) {
    int right=min(circle_ac(o.b-half),circle_ac(-o.c-half)-Q);
    // The far vertical side may terminate the arc on the negative side.
    if(i64(o.a+half)*base<i64(N)*rr_hi && o.c<0)
        right=min(right,circle_ac(-o.a-half)-2*Q);
    return max(0,right-p.beta_max);
}

inline void verify_constants() {
    // r0^2=1+1/sqrt(2)
    for(i64 v:{rr_lo,rr_hi}) {
        wide d=wide(v)*v-wide(base)*base;
        require(d>0);
        wide t=2*d*d-wide(base)*base*base*base;
        require(v==rr_lo?t<0:t>0);
    }
    // Every center has d <= (sqrt(17)-1)/2 < 1.562.
    require(4124*4124>17*1000*1000);
    // For two outer centers the cosine upper bound on [1,1.562]^2
    // is attained at a corner and is less than cos(37 degrees).
    i64 c=cs[37*deg].lo;
    require(2*c>S && 2000*c>1562*S &&
            2*sq(1562)*c>(2*sq(1562)-sq(1000))*S);
}
} // namespace cert
