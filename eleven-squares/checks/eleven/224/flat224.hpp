// Alternative near-parallel stress using the exact local separating axes.
#pragma once
#include "tie224.hpp"
namespace cert {
namespace flat224 {
using Term=tie224::Tilt::Term;
using sections::Pattern;
using Relative=std::array<std::array<sections::Interval,3>,11>;
struct Range{i64 l,h;};
inline Range meet(Range a,Range b){return {max(a.l,b.l),min(a.h,b.h)};}
inline Range negRange(Range a){return {-a.h,-a.l};}
inline Range addRange(Range a,Range b){return {a.l+b.l,a.h+b.h};}
inline bool zeroDivergence(const Term* a){
    Range r[13];
    for(int j=0;j<13;j++)r[j]={a[j].plus,a[j].minus};
    // The five internal chains B-H-G, G-A-J-E, D-C-G, B-F-K-E,
    // G-I-E carry the torques u,v,w,x,y, with D-B carrying -w.
    Range u=meet(r[0],r[1]),v=meet(r[2],meet(r[8],r[9]));
    Range w=meet(r[3],meet(r[10],negRange(r[6])));
    Range x=meet(r[4],meet(r[5],r[7])),y=meet(r[11],r[12]);
    for(auto q:{u,v,w,x,y})if(q.l>q.h)return false;
    Range ok=meet(addRange(u,w),meet(negRange(x),addRange(y,v)));
    return ok.l<=ok.h;
}
struct Cut {
    static constexpr i64 none=-(1LL<<50);
    i64 w[11][11][2][2]{};
    explicit Cut(const Term* a,int n){
        for(int k=0;k<n;k++){
            auto [i,j,p,q]=a[k];
            w[i][j][1][0]+=p;w[j][i][0][1]+=p;
            w[i][j][0][1]-=q;w[j][i][1][0]-=q;
        }
    }
    template<int n> void path(i64 (&v)[2][2],const int (&p)[n],int lo,int hi)const {
        for(int i=0;i<2;i++){
            i64 a[2]={i?none:0,i?0:none};
            for(int k=1;k<n;k++){
                auto &z=w[p[k-1]][p[k]];
                i64 b=max(a[0]+z[0][0],a[1]+z[1][0]);
                i64 c=max(a[0]+z[0][1],a[1]+z[1][1]);
                int bit=1<<p[k];
                a[0]=(lo&bit)?none:b;
                a[1]=(hi&bit)?c:none;
            }
            for(int j=0;j<2;j++)v[i][j]+=a[j];
        }
    }
    i64 upper(int lo,int hi)const{
        i64 p[2][2]{},q[2][2]{},r[2][2]{};
        path(p,{1,7,6},lo,hi);path(p,{1,3,2,6},lo,hi);
        path(q,{6,0,9,4},lo,hi);path(q,{6,8,4},lo,hi);
        path(r,{1,5,10,4},lo,hi);
        i64 best=none;
        for(int i=0;i<2;i++)if(i?hi&2:!(lo&2))
            for(int j=0;j<2;j++)for(int k=0;k<2;k++)
                best=max(best,p[i][j]+q[j][k]+r[i][k]);
        return best;
    }
};
struct Flat : sections::Stress {
    explicit Flat(i64 r):Stress(r){}
    bool operator()(const Pattern &z,const Relative *r=nullptr) const{
        int lo[11],hi[11],ends[22];
        i64 val=0;
        for(int i=0;i<11;i++){
            auto p=z[i].angle;
            if(p.a>p.b||p.a< -16*deg||p.b>16*deg)return false;
            ends[2*i]=lo[i]=p.a;ends[2*i+1]=hi[i]=p.b;
            i64 x=gx[i]>=0?z[i].x.b:z[i].x.a;
            i64 y=gy[i]>=0?z[i].y.b:z[i].y.a;
            val+=min(wall[i],x*gx[i]+y*gy[i])-i64(half)*mass[i];
        }
        Term t[13]{};
        for(int e=0;e<13;e++){
            auto row=sections::edges[e];int i=row.i,j=row.j,w=row.w,k=e<6?0:1;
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
            auto of=[&](sections::Interval tr,int loss,int span){
                return tie224::Tilt::contact(i,j,w,tr.a+half,tr.b-half,max(0,loss),span);
            };
            int up=max(0,-l),down=max(0,h);
            i64 pos=max(of(p,half+a.b,up).plus,of(q,half-b.a,up).plus);
            i64 neg=min(of(p,half+a.b,down).minus,of(q,half-b.a,down).minus);
            t[e]={i,j,pos,neg};
            if(l>=0)t[e].plus=-10000000;
            if(h<=0)t[e].minus=10000000;
        }
        if(val<0&&zeroDivergence(t))return true;
        Cut c(t,13);std::sort(ends,ends+22);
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
} // namespace flat224
} // namespace cert
