/* Unit side lengths and radians in a right-handed frame. Visual checks only. */
(function () {
  'use strict';
  const {layouts,radii,bounds} = globalThis.DISK_DATA;
  const PI = Math.PI, TAU=2*PI, EPS=1e-9, L=(Math.sqrt(17)-1)/2;
  const arcRadius=Math.sqrt(1+Math.SQRT1_2);
  const {sin,cos,sqrt,abs,min,max,hypot,atan2} = Math;
  const copy = list => list.map(q=>[...q]);
  const original = n => copy(layouts[n]);
  const clamp = (v,a,b)=>min(b,max(a,v));
  const mod = a => (a%TAU+TAU)%TAU;
  const point = ([x,y,a],u,v)=>[x+u*cos(a)-v*sin(a),y+u*sin(a)+v*cos(a)];
  const corners = q=>[point(q,-.5,-.5),point(q,.5,-.5),point(q,.5,.5),point(q,-.5,.5)];
  const radial = q=>max(...corners(q).map(p=>hypot(...p)));
  const size = tiles=>max(...tiles.map(radial));
  function axes([x,y,a]){return [[cos(a),sin(a)],[-sin(a),cos(a)]]}
  function clearance(A,B){
    const d=B[2]-A[2],sum=.5*(1+abs(cos(d))+abs(sin(d)));
    return max(...[...axes(A),...axes(B)].map(([u,v])=>abs((B[0]-A[0])*u+(B[1]-A[1])*v)-sum));
  }
  function inspect(tiles,r=radii[tiles.length]){
    const hits=[],touch=[],wall=[],outside=[],bad=new Set();
    tiles.forEach((a,i)=>{
      let p=corners(a);
      p.forEach(t=>{if(abs(hypot(...t)-r)<EPS)wall.push([i,t])});
      if(radial(a)>r+EPS)outside.push(i);
      for(let j=0;j<i;j++){
        let v=clearance(a,tiles[j]);
        if(v < -EPS){hits.push([j,i]);bad.add(j);bad.add(i)}
        if(abs(v)<=EPS)touch.push([j,i]);
      }
    });
    return {hits,touch,wall,bad,outside,r:size(tiles)};
  }
  function movers(n){return n===10?[4,5,6,7,8,9]:n===11?[6]:[]}
  function limit(tiles,i){
    if(tiles.length===11 && i===6) return [1,...bounds];
    if(tiles.length!==10 || i<4)return null;
    if(i===4)return [1,1,L];
    if(i===5)return [1,-L,-1];
    return [0,i===6?-L:tiles[i-1][0]+1,i===9?L:tiles[i+1][0]-1];
  }
  function slide(tiles,i,value){
    let lim=limit(tiles,i);if(!lim)return;
    let [axis,l,h]=lim;tiles[i][axis]=clamp(value,l,h);
  }
  function motion(n,t){
    let q=original(n);
    if(n===11)q[6][1]=bounds[0]+(bounds[1]-bounds[0])*(.5+.5*sin(t));
    if(n===10){
      q[4][1]=1+(L-1)*(.5+.5*sin(t));
      q[5][1]=-1-(L-1)*(.5+.5*sin(t+1.8));
      const b=[0,1,2,3].map(i=>.5+.5*sin(t+i*.9)).sort((a,b)=>a-b);
      b.forEach((s,i)=>q[6+i][0]=-L+i+s*(2*L-3));
    }
    return q;
  }
  // Intersect each edge line with a test circle. Between consecutive crossings
  // the two local coordinate tests have constant truth values.
  function arcs(q,r){
    const [x,y,ang]=q,cuts=[0,TAU];
    axes(q).forEach(([u,v],idx)=>{
      for(let side of [-.5,.5]){
        let s=(x*u+y*v+side)/r;
        if(abs(s)>1)continue;
        let shift=ang+idx*PI/2,angle=Math.acos(clamp(s,-1,1));
        cuts.push(mod(shift+angle),mod(shift-angle));
      }
    });
    cuts.sort((a,b)=>a-b);
    let intervals=[];
    for(let i=1;i<cuts.length;i++){
      let a=cuts[i-1],b=cuts[i],m=(a+b)/2;
      if(b-a<1e-10)continue;
      if(axes(q).every(([u,v])=>abs((r*cos(m)-x)*u+(r*sin(m)-y)*v)<=.5+1e-12)){
        let last=intervals.at(-1);
        if(last && abs(a-last[1])<1e-9)last[1]=b;
        else intervals.push([a,b]);
      }
    }
    return intervals;
  }
  function arcInfo(tiles,r){
    const paths=tiles.map(q=>arcs(q,r));
    const spans=paths.map(xs=>xs.reduce((a,[s,e])=>a+e-s,0)*180/PI);
    return {paths,spans,total:spans.reduce((s,x)=>s+x,0)};
  }
  function groups(tiles){
    const centers=tiles.map(([x,y],i)=>({i,angle:mod(atan2(y,x)),d:hypot(x,y)}));
    const inner=centers.filter(o=>o.d<1).sort((a,b)=>a.angle-b.angle);
    let groups=inner.map(({angle,i},k)=>{
      let end=inner[(k+1)%inner.length].angle+(k===inner.length-1?TAU:0);
      let outer=centers.filter(o=>o.d>=1 && mod(o.angle-angle)<end-angle);
      return {angle,i,end,outer};
    });
    return groups;
  }
  function overlapRegion(A,B){
    let pts=corners(A);
    for(let [u,v] of axes(B))for(let sign of [-1,1]){
      let d=([x,y])=>sign*((x-B[0])*u+(y-B[1])*v)-.5;
      let p=[];
      for(let i=0;i<pts.length;i++){
        let a=pts[i],b=pts[(i+1)%pts.length],l=d(a),r=d(b);
        if(l<=0)p.push(a);
        if((l>0)!==(r>0))p.push([a[0]+(b[0]-a[0])*l/(l-r),a[1]+(b[1]-a[1])*l/(l-r)]);
      }
      pts=p;
    }
    return pts;
  }
  globalThis.Pack={PI,TAU,EPS,L,radii,bounds,arcRadius,copy,original,clamp,point,corners,radial,size,clearance,inspect,movers,limit,slide,motion,arcs,arcInfo,groups,overlapRegion};
})();
