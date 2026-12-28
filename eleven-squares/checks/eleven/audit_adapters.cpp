// Reference comparison for the C++ integer window adapters.
// Test coverage is finite. See audit_windows.py for exact angle and box checks.
#include "tilt.hpp"
#include "side.hpp"
#include "fringe.hpp"
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <random>

using I=std::int64_t;
struct Box {int a,b,c,d;};
struct Bounds {I x,y,X,Y,l,h,s;};
constexpr Bounds data(int k,int id) {
    if(k==0){
        const auto w=tilt11::window[id];
        return {w.x-w.dx,w.y-w.dy,w.x+w.dx,w.y+w.dy,w.angle-w.da,w.angle+w.da,1000000};
    }
    if(k==1){
        const auto w=fringe11::window[id];
        return {w.xl,w.yl,w.xh,w.yh,w.lo,w.hi,1000};
    }
    const auto w=side11::window[k-2][id];
    return {w.xl,w.yl,w.xh,w.yh,w.lo,w.hi,1000};
}
constexpr I lower_integer(I numerator,I denominator){
    return numerator>=0 ? numerator/denominator : -((-numerator+denominator-1)/denominator);
}
constexpr bool line_intersection(I a,I b,I period){
    // There exists an integer multiple of period in [a,b].
    return -lower_integer(-a,period)<=lower_integer(b,period);
}

template<int N,int D>
bool reference(int k,int i,Box x,I low,I high,bool reflected){
    if(i<1 || i>11 || x.a>x.b || x.c>x.d || low>high) return false;
    auto lim=data(k,i);
    I sig=reflected?-1:1;
    I a=reflected?-high:low,b=reflected?-low:high;
    for(int q=0;q<(i==7?1:4);q++){
        // Independent test on all four geometric corners, in the four
        // clockwise coordinate frames for increasing physical axis angle.
        bool ok=true;
        constexpr int cosine[4]={1,0,-1,0}, sine[4]={0,1,0,-1};
        for(I u:{x.a,x.b})for(I v:{x.c,x.d}){
            I s=(cosine[q]*u+sine[q]*v*sig)*lim.s;
            I t=(cosine[q]*v*sig-sine[q]*u)*lim.s;
            ok=ok && lim.x*N<=s && s<=lim.X*N && lim.y*N<=t && t<=lim.Y*N;
        }
        if(!ok) continue;
        if(i==7) return low==0 && high==0;
        I L=lim.l*D-(a+I(q)*90*D)*lim.s;
        I U=lim.h*D-(b+I(q)*90*D)*lim.s;
        if(line_intersection(L,U,360*lim.s*D))return true;
    }
    return false;
}

std::mt19937_64 rng(2083141);
I rnd(I m){return I(rng()%std::uint64_t(m));}

template<int N,int D>
void test(int per_site){
    int total=0,yes=0;
    auto call=[&](int k,int i,Box x,int l,int h,bool flip){
        bool want=reference<N,D>(k,i,x,l,h,flip);
        bool got=k==0?tilt11::fits<N,D>(i,x,l,h,flip):
                 k==1?fringe11::fits<N,D>(i,x,l,h,flip):
                      side11::fits<N,D>(k-2,i,x,l,h,flip);
        if(got!=want){
            std::cerr<<"inconsistent integer test "<<N<<" "<<D<<" "<<k<<" "<<i<<"\n";
            std::exit(1);
        }
        ++total;
        yes+=int(got);
    };
    constexpr int low=std::numeric_limits<int>::min(),high=std::numeric_limits<int>::max();
    for(int k=0;k<2+side11::count;k++){
        for(bool mirror:{false,true})for(int i=1;i<=11;i++){
            const auto w=data(k,i);
            const auto interior=[&](I l,I h,int n,int mode,bool upper){
                I a=-lower_integer(-l*n,w.s), b=lower_integer(h*n,w.s);
                I q=mode==0?(a+b)/2:upper?b:a;
                return mode==2?q+rnd(5)-2:q;
            };
            for(int j=0;j<per_site;j++){
                int mode=int(rnd(3));
                I a=interior(w.x,w.X,N,mode,false), b=interior(w.x,w.X,N,mode,true);
                I c=interior(w.y,w.Y,N,mode,false), d=interior(w.y,w.Y,N,mode,true);
                I l=interior(w.l,w.h,D,mode,false), h=interior(w.l,w.h,D,mode,true);
                int q=i==7?0:int(rnd(4));
                for(int count=0;count<q;count++){
                    I t=a,u=b;
                    a=-d;b=-c;c=t;d=u;
                }
                I offset=i==7?0:(360*(rnd(7)-3)-90*q)*D;
                l+=offset;h+=offset;
                if(mirror){
                    I t=c;c=-d;d=-t;t=l;l=-h;h=-t;
                }
                Box x{int(a),int(b),int(c),int(d)};
                call(k,i,x,int(l),int(h),mirror);
                if(!j){
                    call(k,i,x,low,high,mirror);
                    call(k,i,x,high,low,mirror);
                    call(k,i,{low,high,low,high},int(l),int(h),mirror);
                    call(k,i,{low,low,high,high},low,low,mirror);
                }
            }
        }
        call(k,0,{0,0,0,0},0,0,false);
        call(k,12,{0,0,0,0},0,0,true);
    }
    if(yes==0 || yes==total) std::exit(2);
    std::cout<<"PASS scales "<<N<<" "<<D<<", tests "<<total<<", accepted "<<yes<<"\n";
}

int main(){
    constexpr int a[11]={7,6,9,2,1,3,5,8,11,4,10};
    for(int i=0;i<11;i++){
        int r=a[(11-i)%11];
        if(a[i]!=tilt11::ordered_id[i] || a[i]!=side11::ordered_id[i] ||
           a[i]!=fringe11::ordered_id[i] || r!=tilt11::reflected_ordered_id[i] ||
           r!=side11::reflected_ordered_id[i] || r!=fringe11::reflected_ordered_id[i])
            return 3;
    }
    test<8192,1024>(1500);
    test<1000000,1000000>(600);
    test<1000,1000>(600);
    test<11393,1739>(600);
}
