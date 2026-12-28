#pragma once
#include "slope224.hpp"
namespace cert::tie224 {
struct Strong : Tilt {
    const slope224::Cap& cap;
    explicit Strong(i64 r,const slope224::Cap& c):Tilt(r),cap(c){
        require(cap.r2==wide(r)*r*N*N);
    }
    i64 support(const Envelope &z,i64 x,i64 y) const {
        i64 box=x*(x<0?z.x.a:z.x.b)+y*(y<0?z.y.a:z.y.b);
        i64 a=min(std::abs(x),std::abs(y)),b=max(std::abs(x),std::abs(y));
        require(b<1000000);
        i64 q=a*a+b*b;
        i64 h=wide(4)*r*r*a*a<=wide(q)*10000000000000000LL
            ?rootUp(wide(N)*N*(r*r-2500000000000000LL)*b*b)-b*half
            :rootUp(wide(N)*N*r*r*q)-(a+b)*half;
        return cap.support(z,x,y,min(box,h));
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
    bool operator()(const Pattern &z,const flat224::Relative *rel=nullptr)const{
        int lo[11],hi[11],ends[22];Term edge[14]{};int m=0;
        i64 val=constant,H[11];
        for(int i=0;i<11;i++){
            if(z[i].angle.a>z[i].angle.b)return false;
            ends[2*i]=lo[i]=z[i].angle.a-ref[i];
            ends[2*i+1]=hi[i]=z[i].angle.b-ref[i];
            if(lo[i]< -10*deg||hi[i]>10*deg)return false;
            i64 x=g[i][0]>0?z[i].x.b:z[i].x.a;
            i64 y=g[i][1]>0?z[i].y.b:z[i].y.a;
            val+=(H[i]=cap.support(z[i],g[i][0],g[i][1],min(wall[i],x*g[i][0]+y*g[i][1])));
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
        slope224::Range limits[14]{};
        auto span=[&](int i,int j){
            int l=lo[i]-hi[j],h=hi[i]-lo[j];
            if(rel)for(int a=0;a<3;a++){
                auto u=(*rel)[i][a],v=(*rel)[j][a];
                l=max(l,u.a-v.b-ref[i]+ref[j]);
                h=min(h,u.b-v.a-ref[i]+ref[j]);
            }
            return Interval{l,h};
        };
        auto record=[&](Term t,Interval s){
            int P=max(0,s.b),M=max(0,-s.a);
            if(P==0)t.plus=-10000000;
            if(M==0)t.minus=10000000;
            limits[m]={M,P};
            edge[m++]=t;
        };
        auto d76=span(7,6);
        if(d76.a>d76.b)return false;
        record(slope(7,6,orderWeight,N,N),d76);
        for(auto [i,j,k,w,fx,fy]:flat){
            auto s=span(i,j);
            if(s.a>s.b)return false;
            auto l=z[i],h=z[j];l.angle={0,0};h.angle={-s.b,-s.a};
            if(!guards(l,h,k,true))return false;
            auto a=axis(z[i],k),b=axis(z[j],k);
            auto p=axis(z[i],k+1),q=axis(z[j],k+1);
            int P=max(0,s.b),M=max(0,-s.a);
            int I=max(0,half+a.b),J=max(0,half-b.a);
            auto u=contact(i,j,w,p.a+half,p.b-half,I,P);
            auto v=contact(i,j,w,q.a+half,q.b-half,J,P);
            i64 pos=max(u.plus,v.plus);
            u=contact(i,j,w,p.a+half,p.b-half,I,M);
            v=contact(i,j,w,q.a+half,q.b-half,J,M);
            record({i,j,pos,min(u.minus,v.minus)},s);
        }
        for(auto e:cross){
            auto [i,j,k,w,fx,fy]=e;
            auto limitsIJ=span(i,j);
            if(limitsIJ.a>limitsIJ.b)return false;
            auto l=z[i],r=z[j];l.angle={0,0};
            r.angle={ref[j]-ref[i]-limitsIJ.b,ref[j]-ref[i]-limitsIJ.a};
            if(!guards(l,r,k,dominates(l,r,k,fx,fy)))return false;
            auto a=axis(z[j],k),b=axis(z[j],k+1);
            int h=(k&2)?-1:1;
            int u=h*((k&1)?fy:fx)*half,v=h*((k&1)?-fx:fy)*half;
            a=sum(a,{u,u});b=sum(b,{v,v});
            int d=ref[j]-ref[i];
            auto c=cs[std::abs(d)],s=sections::sine(d);
            Interval x{c.lo,c.hi},y{s.lo,s.hi};
            auto R=sum(product(a,x),product(b,negate(y)));
            auto T=sum(product(a,y),product(b,x));
            int loss=max(0,-R.a),P=max(0,limitsIJ.b),M=max(0,-limitsIJ.a);
            auto term=contact(i,j,w,T.a,T.b,loss,P);
            term.minus=contact(i,j,w,T.a,T.b,loss,M).minus;
            sharpen(term,z[j],e,P,M,loss,H[j]);
            record(term,limitsIJ);
        }
        require(m==14);
        if(val+slope224::skewNetwork(edge,limits)<0)return true;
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
