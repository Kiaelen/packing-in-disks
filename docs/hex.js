/* The orientation is the angle of a side normal. All dimensions use side one.
   Unlike square drawings here, the circumradius of a hexagon is exactly one. */
(function(){
'use strict';
const {PI,TAU,clamp,point,copy,EPS}=Pack;
const {cos,sin,tan,atan2,atan,abs,hypot,sqrt,max,min}=Math;
const h=sqrt(3)/2,deg=PI/180,L=PI/3,A=1/(2*sin(PI/5));
const radii={4:(21-sqrt(145))/4,5:sqrt(3.5+sqrt(5)/10+sqrt(3+6/sqrt(5)))};
const distance={4:2*h*(3-radii[4]),5:h+A*cos(PI/5)};
const K=12*(h-distance[4]/2)/PI, q=h-distance[5]/2;
const unit=t=>[cos(t),sin(t)];
const polar=(t,d)=>[d*cos(t),d*sin(t)];
const dot=(p,u)=>p[0]*u[0]+p[1]*u[1];
function rotate(p,a){return [p[0]*cos(a)-p[1]*sin(a),p[1]*cos(a)+p[0]*sin(a),p[2]+a]}
function cross(x=distance[4],y=radii[4]-1){
 return [[x,0,0],[0,y,0],[-x,0,0],[0,-y,0]];
}
function ring(n=5,d=distance[5]){
 return Array.from({length:n},(_,i)=>rotate([d,0,0],i*TAU/n));
}
function original(n){
 if(n===4)return cross();
 if(n===5)return ring().map(([x,y,a])=>[x,y,a>PI?a-TAU:a]);
 throw Error('Expected four or five regular hexagons.');
}
const corners=p=>Array.from({length:6},(_,i)=>point(p,...unit(PI/6+i*L)));
const normals=p=>Array.from({length:6},(_,i)=>unit(p[2]+i*L));
const radial=p=>max(...corners(p).map(t=>hypot(...t)));
const size=tiles=>max(...tiles.map(radial));
function projectMin(p,t){const u=unit(t);return min(...corners(p).map(v=>dot(v,u)))}
// A separating axis must be a side normal of at least one hexagon.
function clearance(p,b){
 let gap=-Infinity;
 const vp=corners(p),vb=corners(b);
 for(const u of [...normals(p).slice(0,3),...normals(b).slice(0,3)]){
  const x=vp.map(v=>dot(v,u)),y=vb.map(v=>dot(v,u));
  gap=max(gap,min(...x)-max(...y),min(...y)-max(...x));
 }
 return gap;
}
function inspect(tiles,r=radii[tiles.length]){
 const hits=[],touch=[],wall=[],outside=[],bad=new Set();
 tiles.forEach((p,i)=>{
   corners(p).forEach(v=>{if(abs(hypot(...v)-r)<EPS)wall.push([i,v])});
   if(radial(p)>r+EPS)outside.push(i);
   for(let j=0;j<i;j++){
     const delta=clearance(p,tiles[j]);
     if(delta< -EPS){hits.push([j,i]);bad.add(i);bad.add(j)}
     else if(delta<=EPS)touch.push([j,i]);
   }
 });
 return {hits,touch,wall,outside,bad,r:size(tiles)};
}
function overlapRegion(p,b){
 let region=corners(p);
 for(const u of normals(b)){
   const excess=v=>dot(v,u)-dot(b,u)-h,acc=[];
   for(let i=0;i<region.length;i++){
     const a=region[i],c=region[(i+1)%region.length],x=excess(a),y=excess(c);
     if(x<=0)acc.push(a);
     if((x>0)!==(y>0)){const w=x/(x-y);acc.push([a[0]+w*(c[0]-a[0]),a[1]+w*(c[1]-a[1])])}
   }
   region=acc;
 }
 return region;
}
function mark(n,y){
 const x=sqrt(radii[n]**2-(y+.5)**2)-h;
 const f=n===4?(x/2+h*y-distance[4]/2)/K:2*atan(y<=.25?.454*y:.032+.32*y);
 return {x,y,f};
}
function onBoundary(n,x,y){
 if(n===4)return mark(n,y);
 // Extend radially in the tile frame. The positive root solves |λc+v|²=R².
 const p=x*h+.5*y,d2=x*x+y*y;
 const v=radii[5]**2-1,lambda=v/(sqrt(p*p+d2*v)+p);
 return mark(n,y*lambda);
}
function twin(n,a){
 const mx=sqrt(radii[n]**2-3)-.5;
 a=clamp(a,.58,mx);
 const {f}=onBoundary(n,h*(a+.5),.75-a/2);
 return {tiles:[[a,h,PI/6],[a,-h,PI/6]],a,mx,raw:atan2(h,a),corrected:PI/6+f};
}
const bound=(n,s)=>{
 if(n===4)return K*(PI/4-s);
 const J=u=>q*cos(u)+1.06*sin(u);
 return s<48*deg?J(48*deg-s):s<=L?A*sin(54*deg-s):-J(s-L);
};
globalThis.Hex={PI,TAU,deg,h,A,L,K,radii,distance,original,point,corners,copy,clamp,inspect,radial,size,overlapRegion,clearance,rotate,cross,ring,polar,unit,projectMin,mark,twin,bound};
})();
