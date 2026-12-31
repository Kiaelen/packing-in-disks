/* All diagram primitives use the geometry in positions.js. A unit of diagram
   length is converted to CSS pixels only when the SVG viewport is laid out. */
(function(){
'use strict';
const {PI,TAU,radii,original,inspect,corners,movers}=Pack;
const {cos,sin,abs,hypot}=Math;
const f=x=>Math.round(x*1e3)/1e3;
const svg=(tag,attr,inner='')=>`<${tag} ${attr}>${inner}</${tag}>`;
const line=(x,y,a,b,c='hair',extra='')=>svg('line',`x1="${f(x)}" y1="${f(y)}" x2="${f(a)}" y2="${f(b)}" class="${c}" ${extra}`);
const dot=(x,y,r,c='pin',extra='')=>svg('circle',`cx="${f(x)}" cy="${f(y)}" r="${f(r)}" class="${c}" ${extra}`);
const txt=(x,y,l,c='diagram-text',extra='')=>svg('text',`x="${f(x)}" y="${f(y)}" class="${c}" text-anchor="middle" ${extra}`,l);
const poly=(pts,c='tile',extra='')=>svg('polygon',`points="${pts.map(([x,y])=>f(x)+','+f(y)).join(' ')}" class="${c}" ${extra}`);
const path=(d,c,extra='')=>svg('path',`d="${d}" class="${c}" ${extra}`);
function arcPath(x,y,r,a,b){
  let p=t=>f(x+cos(t)*r)+','+f(y-sin(t)*r);
  if(b-a>TAU-1e-7)return `M${p(a)}A${r},${r} 0 1 0 ${p(a+PI)} A${r},${r} 0 1 0 ${p(b)}`;
  return `M${p(a)}A${r},${r} 0 ${b-a>PI?1:0} 0 ${p(b)}`;
}
function arc(x,y,r,a,b,color,width=4,more=''){
  return path(arcPath(x,y,f(r),a,b),'curve',`fill="none" stroke="${color}" stroke-width="${width}" ${more}`);
}
function space(r,rad=200,x=250,y=250){
  const k=rad/r;
  function at([u,v]){return [x+u*k,y-v*k]}
  return {r,rad,x,y,k,at,ps:q=>corners(q).map(at),polar:(t,d=rad)=>[x+cos(t)*d,y-sin(t)*d]};
}
function mini(n,which='a',free=true){
  const tiles=original(n),s=space(radii[n],46,50,50),mobile=movers(n);
  let a=dot(50,50,46,'mini-wall');
  tiles.forEach((q,i)=>a+=poly(s.ps(q),'mini-tile '+(free && mobile.includes(i)?'gold':'mi'+i%3)));
  return svg("svg",`viewBox="0 0 100 100" class="mini ${which}" aria-hidden="true"`,a);
}
function frame(s,ticks=false,axes=true){
  let {x,y,rad:r,polar}=s,p='';
  if(axes){
    p+=line(x-r-27,y,x+r+27,y,'hair axis')+line(x,y-r-28,x,y+r+28,'hair axis');
    for(let i=0;i<4;i++)p+=line(...polar(i*PI/2,r-9),...polar(i*PI/2,r+17),'reg');
  }
  if(ticks){
    for(let i=0;i<120;i++)p+=line(...polar(i*PI/60,r+6),...polar(i*PI/60,r+(i%15===0?17:i%5?9:13)),i%5===0?'gradation major':'gradation');
  }
  return dot(x,y,r,'rim')+p;
}
const uid='disk';
const defs=`<defs>
<pattern id="screen" width="4" height="4" patternUnits="userSpaceOnUse" patternTransform="rotate(24)"><circle cx="2" cy="2" r=".64" fill="#173581" opacity=".25"/></pattern>
<pattern id="etch" width="5" height="5" patternUnits="userSpaceOnUse" patternTransform="rotate(34)"><path d="M 0,0 V 5" stroke="#7e4606" opacity=".26" stroke-width="1.2"/></pattern>
<pattern id="clash" width="6" height="6" patternUnits="userSpaceOnUse" patternTransform="rotate(42)"><rect width="6" height="6" fill="#fcbdad"/><path d="M 0,0 V 6" stroke="#c4312a" stroke-width="4"/></pattern>
</defs>`;
function heroTile(n,s,q,i){
  let mv=movers(n).includes(i);
  let c=mv?'gold':n===11?['b','p','a','a','b','a','','b','c','b','c'][i]:n===12?(['a','c','b','a','p','b','c','b','p','a','a','c'][i]):['b','a','a','b'][i];
  const ps=s.ps(q);
  return poly(ps,'tile fill-'+c)+poly(ps,'grain',`fill="url(#${mv?'etch':'screen'})"`);
}
function hero(tiles,s,zh){
  let n=tiles.length, {x,y,rad,polar,at}=s,ms=movers(n);
  let h=defs+frame(s,true);
  const {wall}=inspect(tiles);
  const choice=wall.find(([i,[u,v]])=>u>0.6 && v>0 && (n!==12||v>1.5));
  const [ax,ay]=at(choice[1]);
  tiles.forEach((q,i)=>{
    h+=svg('g',`data-id="${i}" class="piece ${ms.includes(i)?'can-drag':''}"`,heroTile(n,s,q,i));
  });
  h+=dot(x,y,rad,'rim-top');
  h+=line(x,y,ax,ay,'radius-base')+line(x,y,ax,ay,'radius-dash');
  const a=Math.atan2(y-ay,ax-x),[lx,ly]=polar(a,rad*.62);
  h+=txt(lx-7,ly-10,`R<tspan baseline-shift="sub" font-size="14">${n}</tspan>`,'varmark');
  for(const [i,p] of wall)h+=dot(...at(p),4.4,'contact');
  h+=dot(x,y,5,'origin');
  if(n===11||n===10){
    const index=n===11?6:5;
    const cx=n===11?93:99,cy=n===11?460:481;
    h+=svg('g','id="callout"',callout(s,tiles[index],cx,cy,zh));
  }else{
    h+=txt(90,474,zh?'完全固定':'No sliding','hand','transform="rotate(-9 90 474)"');
    h+=path("M132 453 Q164 452 174 415 M166 422 L174 415 177 427",'scribble');
  }
  return h;
}
function callout(s,q,x,y,zh){
  const [a,b]=s.at(q),xx=a-s.k*.33,yy=b+s.k*.25;
  const d=`M${x+29} ${y-24} Q${x+51} ${yy+19} ${xx} ${yy} m-13 -5 l13 5 -9 10`;
  return path(d,'scribble back')+path(d,'scribble')+txt(x,y,zh?'拖动试试':'Drag me','hand',`transform="rotate(-12 ${x} ${y})"`);
}
function simple(tiles,s,scheme,labels){
  return tiles.map((q,i)=>poly(s.ps(q),'tile fill-'+(scheme?scheme(q,i):'p'))+
    (labels?txt(...s.at([q[0],q[1]-.052]),labels===true?String(i+1):labels(q,i),'piece-num'):'')).join('');
}
function circularMark(s,diam,cls){
  return dot(s.x,s.y,s.k*diam,cls);
}
function screenPoint(svgEl,e){
  const p=svgEl.createSVGPoint();p.x=e.clientX;p.y=e.clientY;
  const m=p.matrixTransform(svgEl.getScreenCTM().inverse());return [m.x,m.y];
}
function project(s,[a,b]){return [(a-s.x)/s.k,(s.y-b)/s.k]}
globalThis.Ink={svg,line,dot,txt,poly,path,arcPath,arc,space,mini,frame,hero,heroTile,simple,callout,circularMark,screenPoint,project,defs};
})();
