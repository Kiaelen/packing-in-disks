// Piecewise linear upper bounds for the cross-section stress.
// Pressure composes with the same Pattern, frame choices and edge weights as Stress.
#pragma once
#include "stress.hpp"
namespace cert {
namespace sections {
struct Pressure : Stress {
    explicit Pressure(i64 r):Stress(r){}
    static i64 ratio(int q,bool upper){
        auto s=sine(q);
        auto c=cs[std::abs(q)];
        if(upper)return up(i64(s.hi)*scale,s.hi>0?c.lo:c.hi);
        return down(i64(s.lo)*scale,s.lo>0?c.hi:c.lo);
    }
    // Find m,b with d*sec(t) <= b/scale + m*tan(t) on the whole interval.
    static i64 line(i64 d,int l,int h,i64& m){
        int mid=(l+h)/2;
        auto s=sine(mid);
        m=down(d*(i64(s.lo)+s.hi),2*S);
        if(d>=0){
            // The function d*sqrt(1+u^2)-m*u is convex.
            auto endpoint=[&](int q){
                return d*up(scale*S,cs[std::abs(q)].lo)-m*ratio(q,m<0);
            };
            return max(endpoint(l),endpoint(h));
        }
        // A tangent below sqrt(1+u^2) gives an upper bound after multiplication by d.
        i64 e=max(std::abs(d*s.lo-m*S),std::abs(d*s.hi-m*S));
        i64 c=cs[std::abs(mid)].lo;
        return d*down(c*scale,S)+up(e*scale,4*S);
    }
    static bool edge(const Pattern &z,int phi,const Projection* p,int k,int& L,int& U){
        auto [i,j,w,h]=edges[k];auto &a=p[i],&b=p[j];
        Interval x=k<6?a.x:a.y,y=k<6?b.x:b.y;
        Interval u=k<6?a.y:negate(a.x),v=k<6?b.y:negate(b.x);
        if(y.a-x.b<N/4)return false;
        int dl=max(y.b-x.a,x.b-y.a),dt=max(v.b-u.a,u.b-v.a);
        int l0=z[i].angle.a-phi,r0=z[i].angle.b-phi;
        int l1=z[j].angle.a-phi,r1=z[j].angle.b-phi;
        int a0=max(-l0,r0),a1=max(-l1,r1);
        if(i64(dt)*S+i64(dl)*sn[max(a0,a1)].hi<i64(N)*S){
            // Only the forward normals can separate. For either choice of
            // normal, both endpoints of the other facing side respect that line.
            int c0=cs[a0].lo,c1=cs[a1].lo;
            int zl=u.b+int(up(i64(half)*(sine(r0).hi-c0),S));
            int zh=u.a+int(down(i64(half)*(sine(l0).lo+c0),S));
            int yl=v.b+int(up(i64(half)*(-sine(l1).lo-c1),S));
            int yh=v.a+int(down(i64(half)*(-sine(r1).hi+c1),S));
            L=max(zl,yl);U=min(zh,yh);
            return true;
        }
        // Common cross sections work without choosing a separating axis.
        L=max(u.b-a.span,v.b-b.span);
        U=min(u.a+a.span,v.a+b.span);
        return L<=U;
    }
    bool certify(const Pattern& z,int phi) const {
        Projection p[11]{};int t[22];i64 coeff[11],bound=0;
        for(int i=0;i<11;i++){
            if(!p[i].init(z[i],phi))return false;
            auto &v=p[i];
            i64 x=gx[i]>=0?z[i].x.b:z[i].x.a;
            i64 y=gy[i]>=0?z[i].y.b:z[i].y.a;
            i64 d=min(wall[i],x*gx[i]+y*gy[i])-i64(half)*mass[i];
            bound+=line(d,z[i].angle.a-phi,z[i].angle.b-phi,coeff[i]);
            t[2*i]=int(v.slopeLo);t[2*i+1]=int(v.slopeHi);
        }
        i64 L[13],U[13];
        for(int k=0;k<13;k++){
            int l,h;if(!edge(z,phi,p,k,l,h))return false;
            L[k]=i64(l)*edges[k].w;U[k]=i64(h)*edges[k].w;
        }
        std::sort(t,t+22);
        for(auto v:coeff)bound+=v*t[0];
        for(int r=1;r<22;r++){
            if(t[r]==t[r-1])continue;
            int fixed=0,open=0;
            for(int i=0;i<11;i++){
                if(p[i].slopeLo>=t[r])fixed|=1<<i;
                else if(p[i].slopeHi>=t[r])open|=1<<i;
            }
            i64 best=-(1LL<<49);
            for(int sub=open;;sub=(sub-1)&open){
                int s=fixed|sub;
                i64 sum=0;
                for(int i=0;i<11;i++)if(s&(1<<i))sum+=coeff[i];
                for(int k=0;k<13;k++){
                    bool a=s&(1<<edges[k].i),b=s&(1<<edges[k].j);
                    if(a!=b)sum+=a?L[k]:-U[k];
                }
                best=max(best,sum);
                if(!sub)break;
            }
            bound+=best*(t[r]-t[r-1]);
        }
        return bound<0;
    }
    bool operator()(const Pattern &z) const{
        int l=turn,h=-turn;
        for(const auto& a:z){
            if(a.angle.a>a.angle.b)return false;
            l=min(l,a.angle.a);h=max(h,a.angle.b);
        }
        if(h-l>24*deg)return false;
        int c=(l+h)/2;
        for(int t:{0,c,c-2*deg,c+2*deg,l+12*deg,h-12*deg})
            if(certify(z,t))return true;
        return false;
    }
};
} // namespace sections
} // namespace cert
