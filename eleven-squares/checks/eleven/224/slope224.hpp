// A separable angular bound using relative intervals and torque balance.
#pragma once
#include "flat224.hpp"

namespace cert::slope224 {
using flat224::Term;
using sections::Pattern;
using sections::Interval;
using flat224::Relative;
using sections::up;
using sections::down;
struct Range { i64 minus,plus; }; // angle difference in [-minus, plus]
inline i64 fee(Term t,Range r,i64 c){
    return max(i64(0),max(r.plus*(t.plus-c),r.minus*(c-t.minus)));
}
struct Convex {
    // Value at the leftmost integer and a run-length encoding of forward differences.
    struct Run {i64 length,diff;};
    Run seq[32]{};int n=0;
    i64 base=0;
    void add(i64 len,i64 d){
        if(len<=0)return;
        if(n&&seq[n-1].diff==d){seq[n-1].length+=len;return;}
        require(n<32&&(!n||seq[n-1].diff<d));seq[n++]={len,d};
    }
    void path(const Term *cost,const Range* span,i64 B,std::initializer_list<int> ids){
        // Signed one-based edge labels. A negative label reverses the step.
        i64 pts[8];int size=2;pts[0]=-B;pts[1]=B;
        auto insert=[&](i64 a){
            require(size<8);
            if(a<=-B||a>=B)return;
            int i=size++;while(i>0&&pts[i-1]>a){pts[i]=pts[i-1];--i;}
            pts[i]=a;
        };
        for(int id:ids){
            int i=std::abs(id)-1,sgn=id<0?-1:1;
            auto t=cost[i];auto r=span[i];
            if(t.plus<=t.minus){
                insert(sgn*t.plus);insert(sgn*t.minus);
            }else if(r.plus+r.minus){
                i64 a=down(r.plus*t.plus+r.minus*t.minus,r.plus+r.minus);
                insert(sgn*a);insert(sgn*(a+1));
            }
        }
        auto at=[&](i64 c){
            i64 h=0;
            for(int id:ids){
                int i=std::abs(id)-1;
                h+=fee(cost[i],span[i],id<0?-c:c);
            }
            return h;
        };
        base=at(-B);i64 v=base;
        for(int j=1;j<size;j++)if(pts[j]>pts[j-1]){
            i64 next=at(pts[j]),length=pts[j]-pts[j-1];
            i64 d=(next-v)/length;
            require(d*length==next-v);
            add(length,d);v=next;
        }
    }
    void merge(const Convex& x,const Convex& y){
        // The infimum over all splits of an integral argument takes
        // the available increments of either summand in sorted order.
        base=x.base+y.base;
        for(int i=0,j=0;i<x.n||j<y.n;){
            auto p=(j==y.n||(i<x.n&&x.seq[i].diff<y.seq[j].diff))?x.seq[i++]:y.seq[j++];
            add(p.length,p.diff);
        }
    }
    void pointwise(const Convex& a,const Convex& b){
        base=a.base+b.base;
        int i=0,j=0;
        i64 x=a.seq[0].length,y=b.seq[0].length;
        for(;;){
            i64 r=min(x,y);
            add(r,a.seq[i].diff+b.seq[j].diff);
            x-=r;y-=r;
            if(!x&&++i==a.n)return;
            if(!y&&++j==b.n)return;
            if(!x)x=a.seq[i].length;
            if(!y)y=b.seq[j].length;
        }
    }
    static i64 minimum(const Convex& a,const Convex& b,const Convex& c){
        i64 v=a.base+b.base+c.base;
        int i=0,j=0,k=0;
        i64 x=a.seq[0].length,y=b.seq[0].length,z=c.seq[0].length;
        for(;;){
            i64 d=a.seq[i].diff+b.seq[j].diff+c.seq[k].diff;
            if(d>=0)return v;
            i64 r=min(x,min(y,z));
            v+=r*d;x-=r;y-=r;z-=r;
            if(!x&&++i==a.n)return v;
            if(!y&&++j==b.n)return v;
            if(!z&&++k==c.n)return v;
            if(!x)x=a.seq[i].length;
            if(!y)y=b.seq[j].length;
            if(!z)z=c.seq[k].length;
        }
    }
};
inline i64 network(const Term* t,const Range* r,i64 B=100000){
    Convex u,v,w,x,y,a,b;
    u.path(t,r,B,{1,2});w.path(t,r,B,{4,11,-7});
    v.path(t,r,B,{3,9,10});y.path(t,r,B,{12,13});
    x.path(t,r,2*B,{-5,-6,-8});
    a.merge(u,w);b.merge(v,y);
    return Convex::minimum(a,b,x);
}
inline i64 skewNetwork(const Term* t,const Range* r,i64 B=500000){
    require(B>0&&!(B&1));
    Convex u,v,w,x,y,z,s,a,b,c,d;
    u.path(t,r,B,{2,3});v.path(t,r,B,{-6,5,7});
    w.path(t,r,B,{4,8,-12});x.path(t,r,B,{11});
    y.path(t,r,B/2,{9});z.path(t,r,B/2,{-1});
    s.path(t,r,2*B,{13,-10,-14});
    a.merge(u,v);c.merge(y,z);d.pointwise(c,x);b.merge(w,d);
    return Convex::minimum(a,b,s);
}
struct Cap {
    static constexpr i64 scale=4096;
    static constexpr i64 den=100000000;
    static constexpr int width=3*N;
    wide r2;
    std::array<int,width+1> height;
    explicit Cap(i64 r):r2(wide(r)*r*N*N){
        require(r>0&&r<=221400000);
        for(int q=0;q<=width;q++){
            wide s=(r2-wide(q)*q*den*den)*scale*scale;
            int a=0,b=width*scale;
            while(a<b){
                int m=(a+b)/2;
                if(wide(m)*m*den*den>=s)b=m;else a=m+1;
            }
            height[q]=a;
        }
    }
    i64 support(const sections::Envelope &z,i64 gx,i64 gy,i64 wall)const{
        auto x=gx<0?sections::negate(z.x):z.x;
        auto y=gy<0?sections::negate(z.y):z.y;
        i64 a=std::abs(gx),b=std::abs(gy),q=a*a+b*b;
        require(max(a,b)<1000000);
        i64 v=min(wall,a*x.b+b*y.b);
        if(!q)return v;
        auto capAlong=[&](Interval u,i64 p,i64 t){
            // X=u+1/2. The tangent point of the circle has coordinate R*p/|g|.
            int L=u.a+half,H=u.b+half;
            auto above=[&](int h){return h>0&&wide(h)*h*den*den*q>r2*p*p;};
            int e=L;
            if(!above(L)){
                if(above(H))return;
                e=H;
            }
            require(std::abs(e)<=width);
            v=min(v,p*e+up(t*height[std::abs(e)],scale)-half*(p+t));
        };
        capAlong(x,a,b);capAlong(y,b,a);
        return v;
    }
    i64 support(const sections::Envelope &z,i64 a,i64 b) const {
        i64 q=a*a+b*b;
        return support(z,a,b,tie224::rootUp(r2*q)-half*(std::abs(a)+std::abs(b)));
    }
};
} // namespace cert::slope224


namespace cert::slope224 {
struct Robust : sections::Stress {
    Cap cap;
    int degree[11]{};
    explicit Robust(i64 r):Stress(r),cap(r){
        for(auto t:sections::edges){++degree[t.i];++degree[t.j];}
    }
    i64 share(const Pattern &z,const i64* base,int i,int k,int w,int loss,int E,int sign) const{
        require(0<E&&E<=Q);
        i64 d=degree[i];
        auto at=[&](i64 eta){
            i64 t=d*w*eta,m=down(t,S),r=t-m*S;
            i64 a=gx[i]-(k?m:0),b=gy[i]+(k?0:m);
            int tr=tie224::axis(z[i],k+1).b;
            i64 slope=up(r*tr-std::abs(t)*half,S);
            return cap.support(z[i],a,b)+slope;
        };
        i64 l=sn[E].lo,h=up(i64(E)*tie224::piH,180*deg);
        i64 extra=up(i64(w)*loss*(S-cs[E].lo),S);
        i64 delta=max(at(sign*l),at(sign*h))-base[i];
        return up(delta+d*extra,d*E);
    }
    bool operator()(const Pattern &z,const Relative *r=nullptr)const {
        int lo[11],hi[11],ends[22];
        i64 val=0,base[11];
        for(int i=0;i<11;i++){
            auto p=z[i].angle;
            if(p.a>p.b||p.a< -22*deg||p.b>22*deg)return false;
            ends[2*i]=lo[i]=p.a;ends[2*i+1]=hi[i]=p.b;
            base[i]=cap.support(z[i],gx[i],gy[i],wall[i]);
            val+=base[i]-i64(half)*mass[i];
        }
        Term t[13]{};Range span[13]{};
        int cost[13][2];
        auto check=[&](){return val<0&&(flat224::zeroDivergence(t)||val+network(t,span)<0);};
        for(int e=0;e<13;e++){
            auto row=sections::edges[e];
            int i=row.i,j=row.j,w=row.w,k=e<6?0:1;
            int l=lo[j]-hi[i],h=hi[j]-lo[i];
            if(r)for(int a=0;a<3;a++){
                auto u=(*r)[i][a],v=(*r)[j][a];
                l=max(l,v.a-u.b);h=min(h,v.b-u.a);
            }
            if(l>h)return false;
            auto left=z[i],right=z[j];
            left.angle={0,0};right.angle={l,h};
            if(!tie224::Tilt::guards(left,right,k,true))return false;
            auto a=tie224::axis(z[i],k),b=tie224::axis(z[j],k);
            auto p=tie224::axis(z[i],k+1),q=tie224::axis(z[j],k+1);
            int I=cost[e][0]=max(0,half+a.b),J=cost[e][1]=max(0,half-b.a);
            int P=max(0,-l),M=max(0,h);
            span[e]={M,P};
            auto of=[&](Interval tr,int loss,int E){
                return tie224::Tilt::contact(i,j,w,tr.a+half,tr.b-half,loss,E);
            };
            i64 pos=P?max(of(p,I,P).plus,of(q,J,P).plus):-10000000;
            i64 neg=M?min(of(p,I,M).minus,of(q,J,M).minus):10000000;
            t[e]={i,j,pos,neg};
        }
        if(check())return true;
        for(int e=0;e<13;e++){
            auto row=sections::edges[e];
            int i=row.i,j=row.j,w=row.w,k=e<6?0:1;
            auto pair=[&](int E,int sign){
                i64 a=share(z,base,i,k,w,cost[e][0],E,sign);
                i64 b=share(z,base,j,k,w,cost[e][1],E,sign);
                return max(a,b);
            };
            if(span[e].plus)t[e].plus=min(t[e].plus,pair(int(span[e].plus),1));
            if(span[e].minus)t[e].minus=max(t[e].minus,-pair(int(span[e].minus),-1));
        }
        if(check())return true;
        flat224::Cut c(t,13);std::sort(ends,ends+22);
        if(val+c.upper(0,2047)*(ends[21]-ends[0])<0)return true;
        for(int k=1;k<22;k++){
            if(ends[k]==ends[k-1])continue;
            int low=0,high=0;
            for(int i=0;i<11;i++){
                if(lo[i]>=ends[k])low|=1<<i;
                if(hi[i]>=ends[k])high|=1<<i;
            }
            val+=c.upper(low,high)*(ends[k]-ends[k-1]);
        }
        return val<0;
    }
};
} // namespace cert::slope224
