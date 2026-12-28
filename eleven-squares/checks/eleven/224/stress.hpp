// Independent cross-section stress bound. Requires brgeo.hpp and init_trig().
#pragma once
#include "../brgeo.hpp"
#include <array>
#include <limits>
namespace cert {
namespace sections {
constexpr i64 scale=1000000;
inline i64 down(i64 x,i64 y){return x>=0?x/y:-((-x+y-1)/y);}
inline i64 up(i64 x,i64 y){return -down(-x,y);}
struct Interval{int a,b;};
inline void unite(Interval& d,Interval q){d.a=min(d.a,q.a);d.b=max(d.b,q.b);}
inline Interval negate(Interval q){return {-q.b,-q.a};}
inline Interval product(Interval p,Interval q){
    i64 t=i64(p.a)*q.a,r=i64(p.a)*q.b,s=i64(p.b)*q.a,u=i64(p.b)*q.b;
    return {int(down(min(min(t,r),min(s,u)),S)),int(up(max(max(t,r),max(s,u)),S))};
}
inline Interval sum(Interval p,Interval q){return {p.a+q.a,p.b+q.b};}
inline Enclosure sine(int u){return u<0?neg(sn[-u]):sn[u];}

// Per-square envelope in the axes nearest a chosen reference direction.
// Coordinates use denominator N, frame-angle units are 1/1024 degree.
struct Envelope {
    Interval x{3*N,-3*N},y{3*N,-3*N},angle{turn,-turn};
    void add(Box b,int l,int h){
        require(l<=h);
        // Shift a frame by whole quarter turns, leaving the physical square fixed.
        int k=int(down(i64(l)+h+Q,2*Q));
        Interval a{b.a,b.b},c{b.c,b.d};
        switch((k%4+4)%4){
            case 0:unite(x,a);unite(y,c);break;
            case 1:unite(x,negate(c));unite(y,a);break;
            case 2:unite(x,negate(a));unite(y,negate(c));break;
            case 3:unite(x,c);unite(y,negate(a));break;
        }
        unite(angle,{l-k*Q,h-k*Q});
    }
};
struct Edge{int i,j,w,preferred;};
// Rows use respectively the x- and y-increments of the parallel pattern.
constexpr Edge edges[13]={
    {1,7,19048,-5470},{7,6,19048,-5470},{6,0,19048,-6400},
    {3,2,4050,-14360},{5,10,16324,10940},{10,4,16324,10940},
    {3,1,4993,11540},{1,5,11545,15470},{0,9,11317,-10744},
    {9,4,11317,-10744},{2,6,14291,-4070},{6,8,14291,-2820},{8,4,14291,-3960}
};
using Pattern=std::array<Envelope,11>;

struct Projection{
    Interval x,y;
    int span;
    i64 slopeLo,slopeHi,secLo,secHi;
    i64 torque=0;
    bool init(const Envelope& z,int phi){
        int l=z.angle.a-phi,h=z.angle.b-phi;
        if(l>h||l< -12*deg||h>12*deg)return false;
        int a=max(-l,h),b=max(0,max(l,-h));
        Interval c{cs[a].lo,cs[b].hi},s{sine(l).lo,sine(h).hi};
        require(4*sn[a].hi<c.a);
        span=int(i64(c.a-sn[a].hi)*half/S);
        x=sum(product(z.x,c),product(z.y,negate(s)));
        y=sum(product(z.x,s),product(z.y,c));
        slopeLo=down(i64(s.a)*scale,s.a<0?c.a:c.b);
        slopeHi=up(i64(s.b)*scale,s.b>0?c.a:c.b);
        secLo=down(scale*S,c.b);secHi=up(scale*S,c.a);
        return true;
    }
    i64 upper(i64 m) const {return m*(m>=0?slopeHi:slopeLo);}
};
struct Stress {
    int gx[11]{},gy[11]{},mass[11]{};
    i64 wall[11]{};
    // The supplied disk radius is r/10^8. Use 221400000 for 2.214.
    explicit Stress(i64 r){
        require(r>0&&r<=221400000);
        for(int k=0;k<13;k++){
            auto [i,j,w,p]=edges[k];int *g=k<6?gx:gy;
            g[i]-=w;g[j]+=w;mass[i]+=w;mass[j]+=w;
        }
        for(int i=0;i<11;i++){
            wide v=wide(r)*r*N*N*(i64(gx[i])*gx[i]+i64(gy[i])*gy[i]);
            i64 a=0,b=1LL<<30;
            while(a<b){
                i64 m=(a+b)/2;
                if(wide(m)*m*10000000000000000LL>=v)b=m;else a=m+1;
            }
            require(a<(1LL<<30));
            wall[i]=a-i64(half)*(std::abs(gx[i])+std::abs(gy[i]));
        }
    }
    bool checkAt(const Pattern &z,int phi) const {
        Projection p[11]{};
        i64 bound=0;
        for(int i=0;i<11;i++){
            auto &a=p[i];
            if(!a.init(z[i],phi))return false;
            i64 x=gx[i]>=0?z[i].x.b:z[i].x.a;
            i64 y=gy[i]>=0?z[i].y.b:z[i].y.a;
            i64 d=min(wall[i],x*gx[i]+y*gy[i])-i64(half)*mass[i];
            bound+=d*(d>0?a.secHi:a.secLo);
        }
        int L[13],U[13],P[13];
        for(int k=0;k<13;k++){
            auto [i,j,w,h]=edges[k];
            const auto &a=p[i],&b=p[j];
            Interval x=k<6?a.x:a.y,y=k<6?b.x:b.y;
            // The two cross-section midpoints preserve this order.
            if(y.a-x.b<N/4)return false;
            Interval u=k<6?a.y:negate(a.x),v=k<6?b.y:negate(b.x);
            int l=L[k]=max(u.b-a.span,v.b-b.span);
            int r=U[k]=min(u.a+a.span,v.a+b.span);
            if(l>r)return false;
            int t=P[k]=max(l,min(r,h*N/10000));
            p[i].torque+=i64(w)*t;p[j].torque-=i64(w)*t;
        }
        for(auto &v:p)bound+=v.upper(v.torque);
        if(bound<0)return true;
        // Optimize only over the already certified transversal intervals.
        for(int iter=0;iter<4;iter++){
            i64 before=bound;
            for(int k=0;k<13;k++){
                auto [i,j,w,h]=edges[k];auto &a=p[i],&b=p[j];
                int l=L[k]-P[k],r=U[k]-P[k],best=0;
                i64 change=0,prev=a.upper(a.torque)+b.upper(b.torque);
                int x=int(down(-a.torque,w)),y=int(down(b.torque,w));
                for(int q:{l,r,x,x+1,y,y+1}){
                    if(q<l||q>r)continue;
                    i64 m=i64(w)*q;
                    i64 d=a.upper(a.torque+m)+b.upper(b.torque-m)-prev;
                    if(d<change){change=d;best=q;}
                }
                P[k]+=best;
                a.torque+=i64(w)*best;b.torque-=i64(w)*best;
                bound+=change;
            }
            if(bound<0)return true;
            if(bound==before)break;
        }
        return false;
    }
    // Return true only on certified infeasibility of the entire product.
    bool operator()(const Pattern &z) const {
        int l=turn,h=-turn;
        for(const auto &a:z){
            if(a.angle.a>a.angle.b)return false;
            l=min(l,a.angle.a);h=max(h,a.angle.b);
        }
        if(h-l>24*deg)return false;
        int c=(l+h)/2;
        for(int t:{0,c,c-2*deg,c+2*deg,l+12*deg,h-12*deg})
            if(checkAt(z,t))return true;
        return false;
    }
};
} // namespace sections
} // namespace cert
