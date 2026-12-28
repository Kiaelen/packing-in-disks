// Directed angles between the edge frames of inner squares.
// All coordinates have denominator 4096. Angles have unit 1/1024 degree.
// Requires C++17, signed 128-bit integers and the accompanying angles.hpp.
#pragma once
#include "angles.hpp"
#include <deque>
#include <vector>

namespace cert {
using std::array;
using std::vector;
constexpr int N=4096, half=N/2;
constexpr int wall=2214, radius=1333; // units 1/1000
constexpr int M=39*deg+746;           // lower bound on an outer arc
constexpr int T=34*deg;               // lower bound on an outer center gap
constexpr int cache_width=N/256;
inline int sq(int x) { return x*x; }
struct Box {
    // Local coordinates are in [a,b] x [c,d], scaled by N.
    // On inner boxes use [a,b) for membership. This covers x<1.
    int a,b,c,d;
    Box reflect() const { return {a,b,-d,-c}; }
    Box child(int j) const {
        int x=(a+b)/2,y=(c+d)/2;
        require(b-a==d-c && b-a>=2 && 2*x==a+b && 2*y==c+d);
        return {j&2?x:a,j&2?b:x,j&1?y:c,j&1?d:y};
    }
    int near_y() const { return max(0,max(c,-d)); }
    int maxnorm2() const { return sq(b)+sq(max(-c,d)); }
    bool inner(int xmax=100) const {
        return 100*a<=xmax*N && near_y()<b && sq(a)+sq(near_y())<N*N;
    }
    bool outer() const {
        return near_y()<=b && maxnorm2()>=N*N
            && i64(sq(a+half)+sq(near_y()+half))*1000*1000<=i64(wall)*wall*N*N;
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

// For a center gap Delta >= g the directed frame difference is
// delta = Delta + beta_i - beta_j. Its lower bound is sought directly.
// If delta >= 2Q+L there is nothing to check. Otherwise write delta=zQ+u.
// Project onto each face normal of either square. For fixed z and normal,
// a*cos(u)+b*sin(u)>=t is necessary, with a,b enlarged and t reduced.
inline int frame(const Pose &i,const Pose &j,int g=0) {
    int L=i.beta_min-j.beta_max;
    int best=2*Q+L;
    for(int z=-1;z<=2;z++) {
        int l=max(0,g+L-z*Q), h=min(Q,best-z*Q);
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
        best=min(best,bound+z*Q);
        if(best==g+L) break;
    }
    return best;
}
// Lower bound on the angle of the CCW end of the component containing
// the center ray at radius r=1.333, measured from the outer frame axis.
inline int circle_ac(int t) {
    return ac_lo(i64(t)*1000,i64(radius)*N*radius*N);
}
inline int endpoint(const Box &o) {
    int end=min(circle_ac(o.b-half),circle_ac(-o.c-half)-Q);
    // For a negative center angle, the far x-side can cut the component.
    if((o.a+half)*1000<N*radius && o.c<0)
        end=min(end,circle_ac(-o.a-half)-2*Q);
    return end;
}

inline void verify_constants() {
    // d^2+d+1/2 <= R^2 and R <= 2.214 imply d < 1.657.
    require(sq(2157)+sq(500)>sq(wall));
    // The test circle meets the center ray inside each outer square.
    require(1000+500>radius && 1657-500<radius);
    // The outer cosine bound on [1,1.657]^2 is maximal at a corner.
    i64 c=cs[T].lo;
    require(2*c>S && 2000*c>1657*S &&
            2*sq(1657)*c>(2*sq(1657)-sq(1000))*S);
}

inline void verify_width(const Box &b) {
    if(!b.outer() || endpoint(b)+endpoint(b.reflect())>=M) return;
    require(b.b-b.a>=2);
    for(int k=0;k<4;k++) verify_width(b.child(k));
}

// Distances to the center ray and CCW arc endpoint of the first outer
// square after i, measured from the actual inner frame axis alpha_i.
// Reflecting the inner box gives the two bounds for a preceding square.
struct Bounds { int center=turn, end=turn; };
struct Outer {
    Box b;
    Pose p;
    int v;
    array<int,4> children{{-1,-1,-1,-1}};
    explicit Outer(Box r):b(r),p(r),v(endpoint(r)) {}
};

class OuterSearch {
    std::deque<Outer> tree;
    array<int,2> roots{};
    int build(Box b) {
        if(!b.outer()) return -1;
        int id=int(tree.size());
        tree.emplace_back(b);
        if(b.b-b.a>cache_width) {
            for(int k=0;k<4;k++) tree[id].children[k]=build(b.child(k));
        }
        return id;
    }
    void visit(const Pose &p,const Outer &o,int target,Bounds &best) const {
        int delta=frame(p,o.p);
        int g=max(p.beta_min,delta+o.p.beta_min);
        int e=max(g,delta+o.v);
        if(g>=best.center && e>=best.end) return;
        int width=o.b.b-o.b.a;
        if(width==target) {
            best.center=min(best.center,g);
            best.end=min(best.end,e);
            return;
        }
        // Coarse nodes are cached. Deeper nodes are generated on demand.
        for(int k:{2,3,0,1}) {
            if(width>cache_width) {
                int id=o.children[k];
                if(id>=0) visit(p,tree[id],target,best);
            } else {
                Box child=o.b.child(k);
                if(child.outer()) visit(p,Outer(child),target,best);
            }
        }
    }
public:
    OuterSearch() {
        init_trig();
        verify_constants();
        for(int s:{0,1}) {
            // x >= 1/sqrt(2), d < 1.657. Both signs of y are covered.
            Box b{5*N/8,21*N/8,(s-1)*2*N,s*2*N};
            verify_width(b);
            roots[s]=build(b);
            require(roots[s]>=0);
        }
    }
    Bounds side(const Pose &p,int target) const {
        require(target>0 && target<=N && (target&(target-1))==0);
        Bounds best;
        for(int id:roots) visit(p,tree[id],target,best);
        return best;
    }
};

inline bool close_boxes(const Box &a,const Box &b) {
    // Either both contain the origin in their interiors, or the sum
    // of the two center radii is strictly smaller than one.
    i64 p=a.maxnorm2(),q=b.maxnorm2(),z=N*N-p-q;
    return (a.b<half && b.b<half) || (z>0 && z*z>4*p*q);
}

inline int center_gap(const Box &a,const Box &b) {
    // For inner centers, (p+q-1)/(2 sqrt(pq)) increases in each
    // squared radius p and q on (0,1]. No inner center can be at O.
    i64 p=min(N*N,a.maxnorm2()),q=min(N*N,b.maxnorm2());
    return max(60*deg,ac_lo(p+q-N*N,4*p*q));
}

struct Inner {
    Box b;
    Pose p;
    Bounds fwd,back;
    Inner(Box r,const OuterSearch &outer,int target)
        : b(r),p(r),fwd(outer.side(p,target)),
          back(outer.side(Pose(r.reflect()),target)) {}
};

using Edge=array<int,9>;
inline void include_pair(Edge &r,const Inner &x,const Inner &y) {
    if(close_boxes(x.b,y.b)) return;
    int g=frame(x.p,y.p,center_gap(x.b,y.b));
    int c=x.fwd.center+y.back.center;
    int e=x.fwd.end+y.back.end;
    r[0]=min(r[0],g);
    r[1]=min(r[1],max(g,c));
    for(int m=2;m<=8;m++)
        r[m]=min(r[m],max({g,c+(m-1)*T,e+(m-2)*M}));
}

// For each ordered pair of inner boxes, minimize the necessary
// difference of their frame angles over pairs of finer subboxes.
// These extra subdivisions apply only to one pair at a time.
class ChainTable {
    int size;
    vector<Edge> table;
    static void refine(Box b,int extra,int xmax,int target,
                       const OuterSearch &outer,vector<Inner> &dest) {
        if(!b.inner(xmax)) return;
        if(extra==0) {
            dest.emplace_back(b,outer,target);
            return;
        }
        for(int k=0;k<4;k++) refine(b.child(k),extra-1,xmax,target,outer,dest);
    }
public:
    ChainTable(const vector<Box> &boxes,const OuterSearch &outer,int extra,
               int target,int xmax=100):size(int(boxes.size())),table(boxes.size()*boxes.size()) {
        vector<vector<Inner>> fine(size);
        for(int i=0;i<size;i++) refine(boxes[i],extra,xmax,target,outer,fine[i]);
        for(int i=0;i<size;i++) for(int j=0;j<size;j++) {
            auto &e=table[std::size_t(i)*size+j];
            e.fill(2*turn);
            for(const auto &x:fine[i]) for(const auto &y:fine[j]) include_pair(e,x,y);
        }
    }
    const Edge &operator()(int i,int j) const {
        return table[std::size_t(i)*size+j];
    }
};

struct Level {
    vector<Box> boxes;
    vector<array<int,4>> children;
    Level(const vector<Box> &prev,const vector<int> &active,int xmax=100)
        : children(prev.size()) {
        for(int i=0;i<int(prev.size());i++) if(active[i]) {
            for(int k=0;k<4;k++) {
                auto b=prev[i].child(k);
                children[i][k]=-1;
                if(b.inner(xmax)) {
                    children[i][k]=int(boxes.size());
                    boxes.push_back(b);
                }
            }
        }
    }
};

inline vector<Box> initial() {
    return {{0,N,-N,0},{0,N,0,N}};
}
} // namespace cert
