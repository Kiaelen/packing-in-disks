// Local angular stress for the 224 branch with nearly coincident middle rays.
// Requires the center order 0,1,...,10 (inner sites 0,3,6).
#pragma once
#include "stress.hpp"
namespace cert {
namespace tie224 {
using sections::Interval;
using sections::Envelope;
using sections::Pattern;
using sections::negate;
using sections::product;
using sections::sum;
using sections::down;
using sections::up;
constexpr i64 M=1000000;
constexpr i64 radiansDen=180LL*deg*S;
constexpr i64 piL=3141592653LL,piH=3141592654LL;
constexpr int psiQ=-25154,psiR=-30169;
constexpr int ref[11]={0,0,0,0,0,0,psiQ,psiQ,psiR,psiR,0};
inline i64 floorwide(wide p,wide q){return p>=0?i64(p/q):-i64((-p+q-1)/q);}
inline i64 ceilwide(wide p,wide q){return -floorwide(-p,q);}
inline i64 rootUp(wide t){
    i64 a=0,b=1LL<<35;
    while(a<b){
        i64 m=(a+b)/2;
        if(wide(m)*m*10000000000000000LL>=t)b=m;else a=m+1;
    }
    require(a<(1LL<<35));return a;
}
inline Interval axis(const Envelope& q,int k){
    switch(k&3){
        case 0:return q.x;
        case 1:return q.y;
        case 2:return negate(q.x);
        default:return negate(q.y);
    }
}
struct Contact{
    int i,j,k,weight;
    int fx,fy;
};
constexpr Contact cross[]={
    {3,6,1,316831,1,-1},{7,5,0,181573,-1,1},
    {7,8,2,258205,1,1},{10,9,1,318709,1,-1}
};
constexpr Contact flat[]={
    {10,0,0,296097,0,0},{0,3,0,296097,0,0},{3,4,0,296097,0,0},
    {1,2,0,123611,0,0},{1,10,1,193021,0,0},{2,3,1,316831,0,0},
    {4,5,1,155760,0,0},{6,7,1,288157,0,0},{9,8,1,258736,0,0}
};
struct Tilt {
    i64 r;
    i64 g[11][2]{},wall[11]{},constant=0;
    static constexpr int orderWeight=86701;
    static constexpr i64 mid[2]={658269,1658269};
    void place(int i,int k,int w){g[i][k&1]+=(k&2)?-w:w;}
    explicit Tilt(i64 R):r(R){
        require(r>0&&r<=221400000);
        require(cs[0].hi==S && cs[0].lo>S-100 && sn[Q/2].lo>700000000);
        for(auto [i,j,k,w,fx,fy]:flat){
            place(i,k,-w);place(j,k,w);constant-=i64(w)*N;
        }
        for(auto [i,j,k,w,fx,fy]:cross){
            int d=ref[j]-ref[i];
            auto c=cs[std::abs(d)],s=sections::sine(-d);
            place(i,k,-w);constant-=i64(w)*half;
            // Round both components of the nominal target normal. Its dot
            // product with any target corner has norm bounded by the disk.
            for(int b=0;b<2;b++){
                auto t=b?s:c;
                i64 a=down(i64(w)*(i64(t.lo)+t.hi),2*S);
                i64 err=max(std::abs(a*S-i64(w)*t.lo),std::abs(a*S-i64(w)*t.hi));
                constant+=up(err*3*N,S);
                place(j,k+b,int(a));
                int h=((k+b)&1)?fy:fx;
                if((k+b)&2)h=-h;
                constant+=a*h*half;
            }
        }
        for(int b=0;b<2;b++){
            i64 a=orderWeight*M/mid[b];
            g[6+b][0]+=b?-a:a;
            constant+=2*N;
        }
        for(int i=0;i<11;i++){
            i64 x=std::abs(g[i][0]),y=std::abs(g[i][1]),a=min(x,y),b=max(x,y);
            require(b<1000000);
            i64 q=a*a+b*b;
            if(wide(4)*r*r*a*a<=wide(q)*10000000000000000LL)
                wall[i]=rootUp(wide(N)*N*(r*r-2500000000000000LL)*b*b)-b*half;
            else wall[i]=rootUp(wide(N)*N*r*r*q)-(a+b)*half;
        }
    }
    // Retain only the listed possibilities for a separating normal.
    static bool guards(const Envelope& a,const Envelope& b,int k,bool both){
        int l=b.angle.a-a.angle.b,h=b.angle.b-a.angle.a;
        if(l< -Q||h>Q)return false;
        int x[4]={a.x.b,a.y.b,-a.x.a,-a.y.a};
        int y[4]={b.x.b,b.y.b,-b.x.a,-b.y.a};
        for(int z=-1;z<=0;z++){
            int u=max(0,l-z*Q),v=min(Q,h-z*Q);if(u>v)continue;
            for(int p=0;p<4;p++){
                if(p!=k){
                    int d=(p-z)&3;
                    if(first(y[d]-half,y[(d+3)&3]-half,half-x[(p+2)&3],u,v)<impossible)
                        return false;
                }
                if(!both||p!=((k+2)&3)){
                    int d=(p+z+4)&3;
                    if(first(x[d]-half,x[(d+1)&3]-half,half-y[(p+2)&3],u,v)<impossible)
                        return false;
                }
            }
        }
        return true;
    }
    // For the opposite normal on the target, its signed separating
    // margin minus the chosen corner inequality is exactly
    // (x_i+x_j)(1-cos d)+(t_j-t_i+t_corner)sin d-|sin d|/2.
    static bool dominates(const Envelope& i,const Envelope& j,int k,int fx,int fy){
        int l=j.angle.a-i.angle.b,h=j.angle.b-i.angle.a;
        if(l< -Q||h>Q)return false;
        int r=((k&2)?-1:1)*((k&1)?fy:fx);
        int t=((k&2)?-1:1)*((k&1)?-fx:fy)*half;
        require(r==-1);
        auto a=axis(i,k+1),b=axis(j,k+1);
        i64 v=max(0,axis(i,k).b+axis(j,k).b);
        if(h>0&&v*sn[h].hi>i64(a.a-b.b-t+half)*(S+cs[h].lo))return false;
        if(l<0&&v*sn[-l].hi>i64(b.a-a.b+t+half)*(S+cs[-l].lo))return false;
        return true;
    }
    struct Term{int i,j;i64 plus,minus;};
    static Term slope(int i,int j,int w,i64 l,i64 h){
        i64 p=ceilwide(wide(h)*w*(h>=0?piH:piL),radiansDen);
        i64 m=floorwide(wide(l)*w*(l>=0?piL:piH),radiansDen);
        return {i,j,p,m};
    }
    static Term contact(int i,int j,int w,i64 l,i64 h,i64 loss,int E){
        // E bounds the absolute difference of the small angle errors.
        i64 u=up(i64(E)*piH,180LL*deg*1000);
        i64 q=up(loss*u,2*M);
        if(h<0)h+=up(-h*u*u,6*M*M);
        if(l>0)l-=up(l*u*u,6*M*M);
        return slope(i,j,w,l-q,h+q);
    }
    bool operator()(const Pattern &z)const{
        int lo[11],hi[11],ends[22];Term edge[14]{};int m=0;
        i64 val=constant;
        for(int i=0;i<11;i++){
            if(z[i].angle.a>z[i].angle.b)return false;
            ends[2*i]=lo[i]=z[i].angle.a-ref[i];
            ends[2*i+1]=hi[i]=z[i].angle.b-ref[i];
            if(lo[i]< -10*deg||hi[i]>10*deg)return false;
            i64 x=g[i][0]>0?z[i].x.b:z[i].x.a;
            i64 y=g[i][1]>0?z[i].y.b:z[i].y.a;
            val+=min(wall[i],x*g[i][0]+y*g[i][1]);
        }
        for(int b=0;b<2;b++){
            const auto &q=z[6+b];
            i64 x=max(-q.x.a,q.x.b),y=q.y.a;
            if(y<=x)return false;
            i64 e=max(std::abs(q.y.a*M-mid[b]*N),std::abs(q.y.b*M-mid[b]*N));
            // atan(x/y)=x/mid plus a reciprocal error and cubic remainder.
            val+=i64(orderWeight)*(up(x*e,y*mid[b])+up(N*x*x*x,3*y*y*y));
        }
        edge[m++]=slope(7,6,orderWeight,N,N);
        auto span=[&](int i,int j){return max(hi[i]-lo[j],hi[j]-lo[i]);};
        for(auto [i,j,k,w,fx,fy]:flat){
            if(!guards(z[i],z[j],k,true))return false;
            auto a=axis(z[i],k),b=axis(z[j],k);
            auto p=axis(z[i],k+1),q=axis(z[j],k+1);
            i64 loss=max(0,max(half-b.a,half+a.b));
            edge[m++]=contact(i,j,w,min(p.a,q.a)+half,max(p.b,q.b)-half,loss,span(i,j));
        }
        for(auto [i,j,k,w,fx,fy]:cross){
            if(!guards(z[i],z[j],k,dominates(z[i],z[j],k,fx,fy)))return false;
            auto a=axis(z[j],k),b=axis(z[j],k+1);
            int h=(k&2)?-1:1;
            int u=h*((k&1)?fy:fx)*half,v=h*((k&1)?-fx:fy)*half;
            a=sum(a,{u,u});b=sum(b,{v,v});
            int d=ref[j]-ref[i];
            auto c=cs[std::abs(d)],s=sections::sine(d);
            Interval x{c.lo,c.hi},y{s.lo,s.hi};
            auto R=sum(product(a,x),product(b,negate(y)));
            auto T=sum(product(a,y),product(b,x));
            edge[m++]=contact(i,j,w,T.a,T.b,max(0,-R.a),span(i,j));
        }
        require(m==14);
        std::sort(ends,ends+22);
        for(int k=1;k<22;k++){
            if(ends[k]==ends[k-1])continue;
            int fixed=0,open=0;
            for(int i=0;i<11;i++){
                if(lo[i]>=ends[k])fixed|=1<<i;
                else if(hi[i]>=ends[k])open|=1<<i;
            }
            i64 best=-(1LL<<50);
            for(int t=open;;t=(t-1)&open){
                int p=fixed|t; i64 q=0;
                for(auto e:edge){
                    bool a=p&(1<<e.i),b=p&(1<<e.j);
                    if(a!=b)q+=a?e.plus:-e.minus;
                }
                best=max(best,q);
                if(!t)break;
            }
            val+=best*(ends[k]-ends[k-1]);
        }
        return val<0;
    }
};
} // namespace tie224
} // namespace cert
