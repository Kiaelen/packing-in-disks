// Falsification tests, separate from the proof. Reuse the first checker.
#define main original_main
#include "three.cpp"
#undef main
#include <string>
#include <cstdlib>
#include <random>
#include <cmath>
using namespace cert;
using std::cout;

// Force an actual equality configuration through the angular checker by
// labeling one axis center of radius one as "inner". It violates the narrow
// cutoff, so bypass just that cutoff and check all subsequent steps.
int inject(Box b) {
    inner.emplace_back(b);
    return int(inner.size())-1;
}
void contacts() {
    for(int s:{0,1}) roots[s]=make_outer({5*N/8,13*N/8,(s-1)*N,s*N});
    patterns.push_back({2,2,3});
    int count=0;
    for(int h=1;h<=depth;h++) {
        int w=N>>h;
        for(int a:{116,128,139}) {
            // The two near-axis centers have radii a/N and (N-a)/N.
            // Top and bottom midpoints are at radius 1. Four corners are
            // (±1,±1). Complete the middle row with centers at ±(1+d).
            int u=a/w*w, v=(N-a)/w*w;
            for(int signs=0;signs<8;signs++) {
                auto tile=[&](int x,int s) {
                    int y=(signs&(1<<s))?-w:0;
                    return Box{x,x+w,y,y+w};
                };
                Box right=tile(u,0),top=tile(N-w,1),left=tile(v,2);
                if(h>=3) require(!top.inner());
                int i=inject(right), j=inject(top), k=inject(left);
                require(remaining(i,j,k,h,1)==1);
                require(edge(i,j,h)[2]<=Q && edge(j,k,h)[2]<=Q && edge(k,i,h)[3]<=2*Q);
                count++;
            }
        }
    }
    cout<<"PASS "<<count<<" dyadic contact boxes (artificial labels, cutoff bypassed)\n";
}
// Compare the interval routines with explicit angles and exact touching poses.
void angle_checks() {
    const long double q=acosl(-1.0L)/(2*Q);
    for(int i=0;i<=Q;i++) {
        long double s=S*sinl(i*q);
        require(sn[i].lo<=s+1e-6L && s<=sn[i].hi+1e-6L);
    }
    std::mt19937 gen(29013);
    int n=0;
    for(int z=0;z<200000;z++) {
        int l=int(gen()%Q),h=l+int(gen()%(Q+1-l)),sample=l+int(gen()%(h-l+1));
        int a=int(gen()%1201)-600,b=int(gen()%1201)-600;
        int t=int(floorl(a*cosl(q*sample)+b*sinl(q*sample)));
        require(first(a,b,t,l,h)<=sample);
        if(a||b) {
            int x=std::abs(a);
            require(arg_lo(x,b)*q<=atan2l(b,x)+1e-12L);
            int m=a*a+b*b;
            int r=int(gen()%1501)-750;
            long double v=acosl(std::clamp(r/sqrtl(m),-1.0L,1.0L));
            require(ac_lo(r,m)*q<=v+1.e-12L);
        }
        n++;
    }
    cout<<"PASS sine table and "<<n<<" angle tests\n";
}
struct TilePose { int x,y; long double theta; };
void pairs() {
    const long double p=acosl(-1.L),t=2*p/turn;
    std::mt19937 gen(4185);
    int n=0;
    for(int m=0;m<200000;m++) {
        auto sample=[&](){int x=int(1+gen()%400);return TilePose{x,int(gen()%(2*x+1))-x,(gen()%turn)*t};};
        auto a=sample(),b=sample();
        long double r=hypotl(a.x,a.y),s=hypotl(b.x,b.y);
        long double u=a.theta-atan2l(a.y,a.x),v=b.theta-atan2l(b.y,b.x);
        long double dx=s*cosl(b.theta)-r*cosl(a.theta), dy=s*sinl(b.theta)-r*sinl(a.theta);
        long double h=half*(1+fabsl(cosl(u-v))+fabsl(sinl(u-v)));
        long double sep=0;
        for(auto f:{u,v}) {
            sep=std::max({sep,fabsl(dx*cosl(f)+dy*sinl(f)),fabsl(dx*sinl(f)-dy*cosl(f))});
        }
        if(sep<h+1e-7L)continue;
        int w=1<<int(gen()%7);
        auto box=[&](TilePose z) {
            int x=z.x-int(gen()%std::min(w+1,z.x+1)), y=z.y-int(gen()%(w+1));
            return Box{x,x+w,y,y+w};
        };
        Pose pa(box(a)),pb(box(b));
        long double delta=b.theta-a.theta;
        if(delta<0)delta+=2*p;
        require(gap(pa,pb)*t<=delta+1e-12L);
        require(gap(pb,pa)*t<=2*p-delta+1e-12L);
        n++;
    }
    require(n>50000);
    cout<<"PASS "<<n<<" separated pairs, both directions\n";
}
int main(){
    init_trig();
    verify_constants();
    angle_checks();
    pairs();
    contacts();
}
