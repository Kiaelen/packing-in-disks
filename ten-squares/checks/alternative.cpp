// Independent verification, C++17. It uses no files or routines from the
// first implementation. Compile with g++ -std=c++17 -O3 alternative.cpp.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <deque>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
using I=int64_t;
using Big=__int128_t;
using Mask=uint64_t;
void check(bool x) { if(!x) throw runtime_error("alternative check failed"); }
constexpr int unit=10000, quarter=90*unit, roundtrip=4*quarter;
constexpr int eps=4; // 0.0004 deg; bounds atan table + K*b/a + root() + r2 errors (< 1.85 units)
constexpr int K=1<<20;
constexpr I scale=1000000000000LL;
int lookup[K+1];

// Divide into octants and tabulate atan on [0,1]. For t>1/2 use
// pi/4 - atan((1-t)/(1+t)). All Taylor arguments are in [0,1/2].
I small_atan(I a,I b) {
    I x=scale*a/b;
    I sum=0,z=x;
    for(int j=1;j<37;j+=2) {
        sum+=(j%4==1?1:-1)*(z/j);
        z=I(Big(z)*x*x/(Big(scale)*scale));
    }
    return sum;
}
// Enclose atan(1/q) at scale 10^18, term by term. The last included
// term is negative. One more positive term bounds the omitted tail.
pair<Big,Big> mach(int q) {
    constexpr Big M=Big(1000000000)*1000000000;
    Big lo=0,hi=0,pow=q;
    int terms=q==5?14:4;
    for(int i=0;i<terms;i++){
        Big denominator=pow*(2*i+1), t=M/denominator;
        if(i%2) {lo-=t+1; hi-=t;}
        else {lo+=t; hi+=t+1;}
        pow*=q*q;
    }
    hi+=M/(pow*(2*terms+1))+1;
    return {lo,hi};
}
void check_constants() {
    auto a=mach(5),b=mach(239);
    Big lo=16*a.first-4*b.second,hi=16*a.second-4*b.first;
    check(3141592653589LL*Big(1000000)<lo && hi<3141592653590LL*Big(1000000));
    check(785398163397LL*Big(4000000)<lo && hi<785398163398LL*Big(4000000));
    Big r=1707106781186LL-scale;
    check(2*r*r<Big(scale)*scale && Big(scale)*scale<2*(r+1)*(r+1));
}
void atan_table() {
    for(int i=0;i<=K;i++) {
        I angle=i<=K/2 ? small_atan(i,K) :
            785398163397LL-small_atan(K-i,K+i);
        lookup[i]=int(angle*(2*quarter)/3141592653590LL);
    }
}
int polar(I x,I y) {
    check(x||y);
    I a=abs(x),b=abs(y);
    int bits=a>=b?lookup[K*b/a]:quarter-lookup[K*a/b];
    if(x<0) bits=2*quarter-bits;
    return y<0?-bits:bits;
}
I root(I z) {
    check(z>=0);
    I l=0,h=1;
    while(h<=z/h) h*=2;
    while(h-l>1) {
        I m=(l+h)/2;
        if(m*m<=z)l=m;else h=m;
    }
    return l;
}
I square(I x) { return x*x; }

// Independent radial proof. Use four separately clipped quadrants.
constexpr int U=1000*(1<<14);
struct Tile {
    int l,r,b,t;
    I near() const {
        return square(l)+square(max(0,max(b,-t)));
    }
    I far() const {
        return square(r)+max(square(b),square(t));
    }
    I wall(int n) const {
        return square(l+n/2)+square(max(0,max(b,-t))+n/2);
    }
    Tile part(int j) const {
        int mx=(l+r)/2,my=(b+t)/2;
        check(r-l>1 && t-b>1 && mx*2==l+r && my*2==b+t);
        return {j%2?mx:l,j%2?r:mx,j/2?my:b,j/2?t:my};
    }
};
int inc(int x,int r) {
    if(x<=0)return 0;
    if(x>=r)return quarter;
    return polar(root(square(r)-square(x)),x);
}
int arc(Tile z,int r) {
    int result=0;
    for(int i:{-1,1})for(int j:{-1,1}) {
        int x0=i==1?z.r-U/2:-z.l-U/2;
        int x1=i==1?z.l+U/2:-z.r+U/2;
        int y0=j==1?z.t-U/2:-z.b-U/2;
        int y1=j==1?z.b+U/2:-z.t+U/2;
        int l=max(quarter-inc(x1,r),inc(y0,r));
        int h=min(quarter-inc(x0,r),inc(y1,r));
        result+=max(0,h-l-2*eps);
    }
    return result;
}
using Weights=vector<pair<int,int>>;
int cover(Tile z,const Weights &w,int group,int64_t target) {
    if(z.b>z.r || z.wall(U)>9*square(U)/2) return 0;
    if(group<2 && z.near()>square(U)) return 0;
    if(group==0 && I(z.l)*100000>I(U)*80657) return 0;
    I result=0;
    for(auto [r,t]:w) result+=I(t)*arc(z,r*(U/1000));
    if(result>=target) return 1;
    int leaves=0;
    for(int j=0;j<4;j++)leaves+=cover(z.part(j),w,group,target);
    return leaves;
}
void radial() {
    Weights w={{120,30028},{180,25273},{540,274644},{900,50879},{930,25699},
      {970,24422},{1000,22403},{1040,27449},{1090,54292},{1120,43834},{1175,421076}};
    I mass=0;
    for(auto [r,t]:w)mass+=t;
    check(3*155200+133300+6*67000>mass);
    cout<<"alternative radial cover";
    for(int group=0;group<3;group++) {
        int m=group==0?155200:group==1?133300:67000;
        int n=cover({0,2*U,0,2*U},w,group,I(roundtrip)*m);
        check(n>0);
        cout<<" "<<n;
    }
    Weights f={{200,1},{550,22},{600,17},{800,6},{1200,54}};
    I total=0;
    for(auto [r,t]:f)total+=t;
    // Use pi < 22/7 for the total, and pi > 3.14 for the individual targets.
    check(5*(90+37)*7>44*total);
    for(int group:{1,2}){
        I cost=group==1?90:37;
        int n=cover({0,2*U,0,2*U},f,group,(cost*25*roundtrip+156)/157);
        check(n>0);
        cout<<" "<<n;
    }
    cout<<endl;
}

// The second angular test works with the vertices of a common inner rectangle.
// It never partitions the relative rotation into quadrants.
constexpr int D=256, halfD=D/2;
constexpr int limit=2*quarter;
I lengths[8*D*D+1];
struct Point {
    int radius2,theta;
    Point(int x,int y):radius2(x*x+y*y),theta(x||y?polar(x,y):0){}
};
struct Frame {
    Tile z;
    int angle0,angle1;
    int edge[4];
    array<Point,4> points;
    explicit Frame(Tile t):z(t),
       angle0((t.b==0 && t.r==0?-quarter:polar(t.b<0?t.l:t.r,t.b))-eps),
       angle1((t.t==0 && t.r==0?quarter:polar(t.t>0?t.l:t.r,t.t))+eps),
       edge{t.l+halfD,t.b+halfD,-t.r+halfD,-t.t+halfD},
       points{{{t.r-halfD,t.t-halfD},{t.r-halfD,t.b+halfD},
               {t.l+halfD,t.t-halfD},{t.l+halfD,t.b+halfD}}} {
        angle0=max(-quarter/2,angle0);
        angle1=min(quarter/2,angle1);
        check(angle0<=angle1);
        for(auto p:points)check(p.radius2<=8*D*D);
        sort(points.begin(),points.end(),[](auto &p,auto &q){return p.radius2<q.radius2;});
    }
};
// Find an overestimate of the cap of rotations where the vertex can lie
// outside a given supporting line. A negative return denotes an empty cap.
int cap(const Point &p,int height) {
    int s=p.radius2-height*height;
    if(height<=0 && s<=0) return limit;
    if(s<0) return -1;
    // A right angle is exact but its center p.theta is rounded.
    if(height==0) return quarter+2*eps;
    return min(limit,polar(I(height)*K,lengths[s]+(height>0?1:0))+2*eps);
}
// Allow phases u in [a,b]. For each corner advance u past any forbidden
// open interval containing it. Iterate until a common phase is reached.
int sweep(int a,int b,const Frame &source,const Frame &other,int sign,int n) {
    int height=source.edge[n];
    int start[4],width[4],count=0;
    int u=a;
    auto jump=[&](int k) {
        int rem=(u-start[k])%roundtrip;
        if(rem<0)rem+=roundtrip;
        if(rem>width[k]) u+=roundtrip-rem;
    };
    for(auto &p:other.points) {
        int alpha=cap(p,height);
        if(alpha<0)return 10*roundtrip;
        if(alpha>=limit)continue;
        start[count]=sign*(n*quarter-p.theta)-alpha;
        width[count]=2*alpha;
        jump(count++);
        if(u>b)return 10*roundtrip;
    }
    for(;;) {
        int previous=u;
        for(int k=0;k<count;k++)jump(k);
        if(u>b)return 10*roundtrip;
        if(u==previous)return u;
    }
}
int bearing(const Frame& a,const Frame& b) {
    int lower=a.angle0-b.angle1, upper=a.angle1-b.angle0;
    int best=limit+upper;
    for(int i=0;i<4;i++) {
        best=min(best,sweep(lower,best,a,b,1,i));
        best=min(best,sweep(lower,best,b,a,-1,i));
        if(best<=upper)return 0;
    }
    return best-upper;
}

// Circle arc, measured directly by a polar vector to the intersection
// with each bounding side. The radial squared value is scaled by 10^12.
// upper=false encloses acos(z/(D*r)) from below; upper=true from above
// (up to polar() rounding error, covered by eps).
int cut(int z,bool upper=false) {
    if(z==0) return quarter;
    bool big_y=(z<0)^upper;
    I r2=I(D)*D*(big_y ? 1707106781187LL : 1707106781186LL);
    I t=I(z)*1000000;
    if(t*t>=r2)return z<0?limit:0;
    return polar(t,root(r2-t*t)+(big_y?1:0));
}
struct Outside {
    Frame a;
    int plus,minus;
    vector<int> children;
    int arm(int c,int angle) const {
        int z=min(cut(a.z.r-halfD,false),quarter-cut(c+halfD,true));
        if(c<0 && cut(a.z.l+halfD,true)>0)
            z=min(z,-cut(a.z.l+halfD,true));
        return max(0,z-angle-2*eps);
    }
    explicit Outside(Tile t):a(t),plus(arm(t.b,a.angle1)),minus(arm(-t.t,-a.angle0)){}
};
deque<Outside> outside;
vector<int> forest;
void fill_outer(Tile z,vector<int> &all) {
    if(max(z.b,-z.t)>z.r||z.far()<square(D)||z.wall(D)>9*square(D)/2)return;
    if(z.r-z.l>D) {
        for(int a=0;a<4;a++)fill_outer(z.part(a),all);
        return;
    }
    all.push_back(int(outside.size()));
    auto &s=outside.emplace_back(z);
    if(z.r-z.l>1)
        for(int a=0;a<4;a++)fill_outer(z.part(a),s.children);
}
constexpr int step=quarter/2;
struct Sides {
    int a=limit,b=limit;
};
void minimize(const Frame &in,int size,int sign,Sides &m,const vector<int> &v) {
    for(int j:v) {
        auto &o=outside[j];
        int angle=sign>0?bearing(in,o.a):bearing(o.a,in);
        int endpoint=angle+(sign>0?o.plus:o.minus);
        if(angle>=m.a && endpoint>=m.b)continue;
        if(o.a.z.r-o.a.z.l<=size) {
            m.a=min(m.a,angle);
            m.b=min(m.b,endpoint);
        } else minimize(in,size,sign,m,o.children);
    }
}
using Dist=array<int,8>;
struct Inside {
    Frame a;
    Sides before,after;
    bool ready=false;
    vector<int> children;
    unordered_map<int,Dist> memo;
    explicit Inside(Tile t):a(t){}
    void prepare() {
        if(ready)return;
        int s=max(1,(a.z.r-a.z.l)/2);
        minimize(a,s,1,after,forest);
        minimize(a,s,-1,before,forest);
        ready=true;
    }
};
deque<Inside> inside;
void make_inner(Tile z,vector<int>& ids) {
    if(max(z.b,-z.t)>z.r || z.near()>square(D)||100000*z.l>80657*D) return;
    ids.push_back(int(inside.size()));
    inside.emplace_back(z);
}
const Dist& lengths_for(int i,int j) {
    auto &u=inside[i],&v=inside[j];
    auto it=u.memo.find(j);
    if(it!=u.memo.end())return it->second;
    u.prepare();v.prepare();
    Dist d;
    d[0]=max(60*unit,bearing(u.a,v.a));
    for(int k=1;k<=7;k++) {
        d[k]=max(d[0],u.after.a+v.before.a+(k-1)*37*unit);
        if(k>=2) d[k]=max(d[k],u.after.b+v.before.b+(k-2)*step);
    }
    return u.memo.emplace(j,d).first->second;
}
struct Entry { int a,b,c; Mask choices; };
vector<array<int,3>> all_words;
Mask possibilities(int a,int b,int c,Mask flags) {
    auto &x=inside[a].a.z, &y=inside[b].a.z, &z=inside[c].a.z;
    if((x.r<halfD)+(y.r<halfD)+(z.r<halfD)>1)return 0;
    for(auto [u,v]:{pair{x.far(),y.far()},pair{y.far(),z.far()},pair{x.far(),z.far()}}) {
        if(u+v<square(D) && square(square(D)-u-v)>4*u*v)return 0;
    }
    auto &ab=lengths_for(a,b), &bc=lengths_for(b,c), &ca=lengths_for(c,a);
    if(ab[0]+bc[0]+ca[0]>roundtrip)return 0;
    auto &ac=lengths_for(a,c), &ba=lengths_for(b,a), &cb=lengths_for(c,b);
    Mask pass=0;
    while(flags) {
        int u=__builtin_ctzll(flags);
        auto [i,j,k]=all_words[u];
        // Three cyclic lower bounds on forward phases and three upper
        // bounds from the reverse phases.
        if(ab[i]+bc[j]+ca[k]<=roundtrip
           && ab[i]+ba[7-i]<=roundtrip
           && bc[j]+cb[7-j]<=roundtrip
           && ca[k]+ac[7-k]<=roundtrip)
            pass|=Mask(1)<<u;
        flags&=flags-1;
    }
    return pass;
}
void exhaustive() {
    for(int i=0;i<=8*D*D;i++)lengths[i]=root(I(i)*K*K);
    fill_outer({0,2*D,-2*D,0},forest);
    fill_outer({0,2*D,0,2*D},forest);
    vector<int> roots;
    make_inner({0,D,-D,0},roots);make_inner({0,D,0,D},roots);
    check(roots.size()==2);
    for(int i=0;i<=7;i++)for(int j=0;j<=7-i;j++)
        all_words.push_back({i,j,7-i-j});
    check(all_words.size()==36);
    vector<Entry> layer;
    for(int a:roots)for(int b:roots)for(int c:roots)
        layer.push_back({a,b,c,(Mask(1)<<all_words.size())-1});
    for(int d=D;d>1 && !layer.empty();d/=2) {
        vector<Entry> following;
        for(int i=0,end=int(inside.size());i<end;i++) {
            auto &t=inside[i];
            if(t.a.z.r-t.a.z.l==d) {
                for(int j=0;j<4;j++)make_inner(t.a.z.part(j),t.children);
            }
            t.memo.clear();t.memo.rehash(0);
        }
        I n=0;
        for(auto [x,y,z,w]:layer) {
            for(int a:inside[x].children)for(int b:inside[y].children)for(int c:inside[z].children) {
                n++;
                Mask alive=possibilities(a,b,c,w);
                if(alive) following.push_back({a,b,c,alive});
            }
        }
        cout<<"ordered triples at scale "<<D*2/d<<" tested "<<n<<" remaining "<<following.size()<<endl;
        layer.swap(following);
    }
    check(layer.empty());
}
int main() {
    check_constants();
    atan_table();
    check(cap(Point(3,1),0)>=quarter+eps);
    check(cap(Point(0,0),0)==limit);
    radial();
    exhaustive();
    cout<<"PASS all ordered patterns and both radial checks"<<endl;
}
