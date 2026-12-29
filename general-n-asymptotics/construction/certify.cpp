/*
  Constructive certificate for a linear upper bound on disk waste.
  C++17 plus a signed 128-bit integer. No input data or floating point.
  All retained phase witnesses are checked by direct packet geometry.
*/
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

using namespace std;
using I = long long;
using Wide = __int128_t;
constexpr I P = 100000000, BILLION = 1000000000;
constexpr int MAXH = 64, NEG = -10000000;
void require(bool yes) {
  if (!yes) { cerr << "invalid certificate\n"; exit(1); }
}
struct Angle {
  I x, y, d;
  Angle(I q, I p): x(q*q-p*p), y(2*p*q), d(q*q+p*p) {}
};
I up(Wide x, Wide y) {
  require(x >= 0 && y > 0);
  return I((P*x+y-1)/y);
}
struct Pack { int start, n; };
using Side = vector<Pack>;

// The next two functions can check any proposed packets without
// knowing the search method. Widths have common denominator x*y*d.
using Profile = array<Wide, MAXH>;
Profile place(Angle u, int H, const Side& a) {
  auto [x,y,d] = u;
  Profile need{};
  I prior = 0;
  for (Pack p : a) {
    require(p.start >= 0 && p.start < H && p.n > 0 && p.n <= 10*H);
    I lo = p.start*d, hi = lo+p.n*x;
    require(prior <= lo && hi+y <= H*d);
    prior = hi;
    for (int j = p.start+1; j <= H && (j-1)*d < hi+y; ++j) {
      // The inner edge has minimum x at height min(j,hi/d).
      // If that vertex is below row j, go up the short edge to j-1.
      Wide z = Wide(d)*d*y;
      if (hi < j*d) z -= Wide(y)*y*(j*d-hi);
      if (hi < (j-1)*d) z -= Wide(x)*x*((j-1)*d-hi);
      need[j-1] = max(need[j-1],z);
    }
  }
  return need;
}
int direct(Angle u,int H,const Side& left,const Side& right,int phase) {
  auto [x,y,d] = u;
  require(0 <= phase && phase < P);
  auto l=place(u,H,left), r=place(u,H,right);
  int ans=0;
  for (Pack p:left) ans+=p.n;
  for (Pack p:right) ans+=p.n;
  Wide den=Wide(x)*y*d;
  for (int j=1;j<=H;++j) {
    Wide total=2*Wide(j)*y*y*d + l[j-1] + r[j-1];
    // Divide first. Multiplying the undiscarded total by P could
    // overflow in the largest slope band. Its remainder is small.
    ans-=int(total/den)+int(P*(total%den)>phase*den);
  }
  return ans;
}

// Search. A label is b at zero and gains a point at each v[k]/P.
// Missing thresholds are P. Only the first j entries matter at row j.
struct Label {
  int b;
  int v[MAXH];
  int at(int j,int f) const {
    return b+int(upper_bound(v,v+j,f)-v);
  }
  void offer(const Label& prev,int n,I cost,int j) {
    int base=prev.b+n-int((cost+P-1)/P);
    if (b>=base+j) return;
    if (b<base) {
      int s=min(j,base-b);
      for(int k=0;k<j-s;k++) v[k]=v[k+s];
      for(int k=j-s;k<j;k++) v[k]=P;
      b=base;
    }
    int skip=b-base, jump=int((cost-1)%P)+1;
    for(int k=skip;k<j;k++) {
      int l=k?prev.v[k-1]:0, h=k+1==j?int(P):prev.v[k];
      v[k-skip]=min(v[k-skip],max(l,min(jump,h)));
    }
  }
};
struct Move { int src,dst,n; I need; bool last; };
struct Search {
  int H,cap,m,states;
  Angle u;
  vector<vector<Move>> out,in;
  vector<I> width;
  static int id(int l,int r) {
    if (l<r) swap(l,r);
    return l*(l+1)/2+r;
  }
  Search(int H,int cap,Angle u):H(H),cap(cap),u(u),out(cap),width(H+1) {
    auto [x,y,d]=u;
    require(x>0 && y>0 && d<=10*x);
    for(int j=1;j<=H;j++) width[j]=up(2*Wide(j)*y,x);
    out[0].push_back({0,0,0,0,true});
    vector<I> tips;
    for(int i=0;i<cap;i++) {
      if(i+1<cap) out[i].push_back({i,i+1,0,up(d,x),false});
      else {
        // Fill the prefix of an already reserved interval, leaving
        // at least one full row for a new packet.
        int k=1;
        for(int t=2;t<cap;t++) if(t*d%x < k*d%x) k=t;
        out[i].push_back({i,cap-k,int(k*d/x),up(d,x),false});
      }
      Move stop{i,0,0,0,false}, finish=stop;
      for(I n=i*d/x+1;n*x<=(i+1)*d;n++) {
        I e=(i+1)*d-n*x;
        I z=up(Wide(d)*d-Wide(y)*e,Wide(x)*d);
        Wide tip=Wide(d-y)*y-Wide(d)*e;
        if(tip>0) {
          out[i].push_back({i,cap+int(tips.size()),int(n),z,false});
          tips.push_back(up(tip,Wide(x)*y));
        } else {
          stop={i,0,int(n),z,e>=y};
          if(e>=y) finish=stop;
        }
      }
      if(stop.n) out[i].push_back(stop);
      if(finish.n && finish.n!=stop.n) out[i].push_back(finish);
    }
    for (I tip:tips) {
      auto moves=out[0];
      for(auto &e:moves) { e.src=int(out.size()); e.need=max(e.need,tip); }
      out.push_back(move(moves));
    }
    m=int(out.size());
    in.resize(m);
    for(auto &list:out) for(auto e:list) in[e.dst].push_back(e);
    states=id(m,0);
  }

  // For each attained phase threshold find the two complete schedules
  // that prove its value. Check actual geometry, not the stored costs.
  int witness(const vector<Label>& table,int f) const {
    int l=0,r=0;
    Side left,right;
    for(int j=H;j>0;j--) {
      auto prev=table.data()+(j-1)*states;
      int target=prev[states+id(l,r)].at(j,f);
      bool found=false;
      for(auto a:in[l]) {
        if(j==H&&!a.last) continue;
        for(auto b:in[r]) {
          if(j==H&&!b.last) continue;
          auto &z=prev[id(a.src,b.src)];
          if(z.b==NEG) continue;
          I w=width[j]+a.need+b.need;
          int delta=a.n+b.n-int((w+P-1-f)/P);
          if(z.b+delta>target || z.b+j-1+delta<target) continue;
          if(z.at(j-1,f)+delta!=target) continue;
          if(a.n) left.push_back({j-1-(a.src<cap?a.src:0),a.n});
          if(b.n) right.push_back({j-1-(b.src<cap?b.src:0),b.n});
          l=a.src; r=b.src; found=true;
          break;
        }
        if(found) break;
      }
      require(found);
    }
    require(l==0&&r==0);
    reverse(left.begin(),left.end());
    reverse(right.begin(),right.end());
    return direct(u,H,left,right,f);
  }

  I solve(vector<Label>& table, I& checked) const {
    if(table.size() < size_t(H+1)*states) table.resize((H+1)*states);
    auto p=table.data();
    for(int k=0;k<states;k++) p[k].b=NEG;
    p[0].b=0;
    for(int j=1;j<=H;j++,p+=states) {
      auto q=p+states;
      for(int k=0;k<states;k++) q[k].b=NEG;
      for(int l=0;l<m;l++) for(int r=0;r<=l;r++) {
        auto &prev=p[id(l,r)];
        if(prev.b==NEG) continue;
        for(auto a:out[l]) if(j!=H||a.last)
          for(auto b:out[r]) if(j!=H||b.last)
            q[id(a.dst,b.dst)].offer(prev,a.n+b.n,width[j]+a.need+b.need,j);
      }
    }
    const Label& z=*p;
    require(z.b!=NEG);
    int start=0;
    I mean=0;
    // On [start,stop), the very same packing works throughout by
    // widening the middle rows. No optimality of the search is used.
    for(int i=0;i<=H;i++) {
      int stop=i==H?int(P):z.v[i];
      require(start<=stop && stop<=P);
      if(start<stop) {
        int score=witness(table,start);
        require(score>=z.b+i);
        mean+=I(stop-start)*score;
        ++checked;
      }
      start=stop;
    }
    return mean;
  }
};

// Integrate each pair of half bands. The second term uses the chord
// at the top endpoint as anchor. Its one internal division rounds down.
I gains(Angle a, Angle b, int H,I mean,bool upper) {
  Wide width=Wide(b.y)*a.d-Wide(a.y)*b.d;
  Wide slope=Wide(a.x)*b.d-Wide(b.x)*a.d;
  Wide no=Wide(H)*P;
  Wide num=width*mean + (upper?1-H:H+1)*slope*no;
  if(upper) num+=Wide(2*H)*width*no*a.y/a.x;
  Wide den=Wide(a.d)*b.d*no;
  return num>0?I(2*BILLION*num/den):0;
}
int main(int argc,char**argv) {
  if(argc<4) { cerr<<"certify H Q cap [trace]\n";return 2; }
  int H=atoi(argv[1]),Q=atoi(argv[2]),cap=atoi(argv[3]);
  require(2<=cap && cap<=H && H<=MAXH && Q>=2 && Q<=32768);
  I total=0, checked=0;
  int used=0;
  vector<Label> data;
  for(int p=1;p<Q;p++) {
    Angle a(2*Q,2*p-1),u(2*Q,2*p),b(2*Q,2*p+1);
    if(u.d>10*u.x) break;
    I mean=Search(H,cap,u).solve(data,checked);
    I gain=gains(a,u,H,mean,false)+gains(u,b,H,mean,true);
    total+=gain;
    used+=gain>0;
    if(argc>4)cout<<p<<" "<<mean<<" "<<gain<<" "<<total<<"\n";
  }
  cout<<"H="<<H<<" Q="<<Q<<" cap="<<cap<<" positive="<<used
      <<" witnesses="<<checked<<" gain_ticks="<<total
      <<" waste_ticks="<<3*BILLION-total<<'\n';
}
