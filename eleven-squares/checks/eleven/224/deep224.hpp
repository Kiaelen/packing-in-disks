// Harden the skew-contact stress using the convex support of the disk cap.
#pragma once
#include "tie224.hpp"
namespace cert::tie224 {
struct Refined : Tilt {
    explicit Refined(i64 r):Tilt(r){}
    i64 support(const Envelope &z,i64 x,i64 y) const {
        i64 box=x*(x<0?z.x.a:z.x.b)+y*(y<0?z.y.a:z.y.b);
        i64 a=min(std::abs(x),std::abs(y)),b=max(std::abs(x),std::abs(y));
        require(b<1000000);
        i64 q=a*a+b*b;
        i64 h=wide(4)*r*r*a*a<=wide(q)*10000000000000000LL
            ?rootUp(wide(N)*N*(r*r-2500000000000000LL)*b*b)-b*half
            :rootUp(wide(N)*N*r*r*q)-(a+b)*half;
        return min(box,h);
    }
    void sharpen(Term& t,const Envelope &z,const Contact& e,int pos,int neg,int loss,i64 baseline) const{
        int j=e.j, d=ref[j]-ref[e.i],k=e.k;
        auto c=cs[std::abs(d)],s=sections::sine(d);
        auto at=[&](int eta){
            i64 w=i64(e.weight)*eta;
            i64 a[2],err=0;
            for(int i=0;i<2;i++){
                auto trig=i?c:s;
                i64 m=floorwide(wide(w)*(i64(trig.lo)+trig.hi),wide(2)*S*S);
                auto side=[&](i64 v){
                    wide q=wide(w)*v-wide(m)*S*S;
                    return ceilwide(3*N*(q<0?-q:q),wide(S)*S);
                };
                err+=max(side(trig.lo),side(trig.hi));
                a[(k+i)&1]=((k+i)&2)?-m:m;
            }
            return support(z,g[j][0]+a[0],g[j][1]+a[1])+err+half*(a[0]*e.fx+a[1]*e.fy);
        };
        auto endpoint=[&](int E,int sign){
            require(0<E&&E<=Q);
            int l=sn[E].lo,h=int(up(E*piH,180*deg));
            i64 extra=up(i64(e.weight)*loss*(S-cs[E].lo),S);
            return max(at(sign*l),at(sign*h))+extra-baseline;
        };
        if(pos>0)t.plus=min(t.plus,up(endpoint(pos,1),pos));
        if(neg>0)t.minus=max(t.minus,-up(endpoint(neg,-1),neg));
    }
    bool operator()(const Pattern &z)const{
        int lo[11],hi[11],ends[22];Term edge[14]{};int m=0;
        i64 val=constant,H[11];
        for(int i=0;i<11;i++){
            if(z[i].angle.a>z[i].angle.b)return false;
            ends[2*i]=lo[i]=z[i].angle.a-ref[i];
            ends[2*i+1]=hi[i]=z[i].angle.b-ref[i];
            if(lo[i]< -10*deg||hi[i]>10*deg)return false;
            i64 x=g[i][0]>0?z[i].x.b:z[i].x.a;
            i64 y=g[i][1]>0?z[i].y.b:z[i].y.a;
            val+=(H[i]=min(wall[i],x*g[i][0]+y*g[i][1]));
        }
        for(int b=0;b<2;b++){
            const auto &q=z[6+b];
            i64 x=max(-q.x.a,q.x.b),y=q.y.a;
            if(y<=x)return false;
            i64 e=max(std::abs(q.y.a*M-mid[b]*N),std::abs(q.y.b*M-mid[b]*N));
            // atan(x/y)=x/mid plus a reciprocal error and cubic remainder.
            i64 charge=i64(orderWeight)*(up(x*e,y*mid[b])+up(N*x*x*x,3*y*y*y));
            if(b==1&&y>=half){
                i64 a=up(orderWeight*e,y*mid[b])+up(i64(orderWeight)*N*x*x,3*y*y*y);
                i64 u=support(q,g[7][0]-a,g[7][1]),v=support(q,g[7][0]+a,g[7][1]);
                charge=min(charge,max(u,v)-H[7]);
            }
            val+=charge;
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
        for(auto e:cross){
            auto [i,j,k,w,fx,fy]=e;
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
            sharpen(edge[m-1],z[j],e,hi[i]-lo[j],hi[j]-lo[i],max(0,-R.a),H[j]);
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
} // namespace cert::tie224
