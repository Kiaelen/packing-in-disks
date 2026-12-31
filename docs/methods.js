'use strict';
/* These are small geometric examples. Each graphic uses the same projections,
   corner coordinates or arc intersections as the detailed studies. */
function MethodLesson(ui,panel,method,compact=false){
 const {t,$,all,url}=ui,{line,txt,dot,poly,arc,space,svg}=Ink;
 const {sin,cos,asin,PI,sqrt,min,max,abs}=Math;
 const data={
  shadows:{
   title:t('Do the shadows overlap?','影子重叠，就一定撞上了吗？'),
   intro:t('Take two neighbors from the five-hexagon packing. They touch at one vertex. Turn the picture and drop each tile straight down onto a horizontal line. The two colored bars show the resulting intervals.','从五块正六边形的构型里取出一对邻居，它们只在一个顶点相接。转动整幅图，把两块竖直投影到水平线上。下方的两条色带就是所得的区间。'),
   note:t('If the intervals just meet, the vertical line through the contact separates the interiors. Overlapping shadows only tell us that this particular direction fails. Try every angle from $48^\\circ$ to $60^\\circ$.','若区间只在端点相接，过接触点的竖线就把两块的内部隔开。影子重叠时，只能说这个方向不管用。试试从 $48^\\circ$ 转到 $60^\\circ$。'),
   label:t('Angle of the normal','法线偏角'),first:40,lo:28,hi:80,marks:[[40,'40°'],[48,'48°'],[54,'54°'],[60,'60°'],[70,'70°']],
   proof:t('Five hexagons · the pivoting line','五块正六边形 · 会转的分离线'),n:5,step:2
  },
  split:{
   title:t('Why choose this particular circle?','为什么挑中这条测试圆？'),
   intro:t('In the ten-square construction, take a side tile $A$ at $(1.5,0)$ and a corner tile $C$ at $(1,1)$. A test circle cuts the blue and green arcs. Adjust the radius until the two arcs have equal lengths.','从十块的构造里，取中心在 $(1.5,0)$ 的边块 $A$ 和中心在 $(1,1)$ 的角块 $C$。测试圆截出蓝、绿两段弧。试着调节半径，让两段弧恰好一样长。'),
   note:t('The horizontal edge sits $\\tfrac{1}{2}$ above the origin. Let $\\gamma=\\arcsin(\\tfrac{1}{2}/r)$. Then $A$ takes $2\\gamma$ and $C$ takes $90^\\circ-2\\gamma$. Their smaller angle is largest when both are $45^\\circ$. That gives $r^{2}= 1+ \\frac{1}{\\sqrt{2}}$.','公共水平边比圆心高 $\\tfrac{1}{2}$。令 $\\gamma=\\arcsin(\\tfrac{1}{2}/r)$，则 $A$ 占 $2\\gamma$，$C$ 占 $90^\\circ-2\\gamma$。让较小的那段尽量大，正好是两段都占 $45^\\circ$ 的时候。于是 $r^{2}= 1+ \\frac{1}{\\sqrt{2}}$。'),
   label:t('Test radius','测试圆半径'),first:40,lo:0,hi:200,marks:[[0,'1.15'],[100,t('Equal arcs','两弧相等')],[200,'1.56']],
   proof:t('Ten squares · the $45^\\circ$ lemma','十块正方形 · $45^\\circ$ 引理'),n:10,step:2
  },
  common:{
   title:t('How many positions can one check cover?','一次核验能覆盖多少个位置？'),
   intro:t('Keep a unit square aligned with the axes. Let its center move anywhere in the dashed orange box of width $w$. The four outlines show the extreme placements. Every possible square contains the entire green region.','让一个单位正方形保持水平，中心可以在橙色虚线框内随意移动，框的边长为 $w$。四条轮廓是中心走到四角时的位置。无论中心在哪里，方块都盖住整片绿色区域。'),
   note:t('Along one axis the largest left endpoint is $w/2-\\tfrac{1}{2}$ and the smallest right endpoint is $\\tfrac{1}{2}- w/2$. The length common to all is $1- w$. A smaller box gives a larger guaranteed region, and therefore a better lower bound for any nonnegative measure.','只看横轴。最靠右的左端点是 $w/2-\\tfrac{1}{2}$，最靠左的右端点是 $\\tfrac{1}{2}- w/2$。所有位置共用的长度为 $1- w$。中心范围缩得越小，保证盖住的区域越大，非负测度的下界也就能估得越准。'),
   label:t('Width of the center box','中心范围边长'),first:44,lo:0,hi:100,marks:[[0,'0'],[25,'$\\tfrac{1}{4}$'],[50,'$\\tfrac{1}{2}$'],[75,'$\\tfrac{3}{4}$'],[100,'1']],
   proof:t('Twelve squares · the common rectangle','十二块正方形 · 公共矩形'),n:12,step:4
  }
 }[method];
 panel.dataset.kind=method;
 panel.innerHTML=`<div class="lesson-text"><h3>${data.title}</h3><p>${data.intro}</p></div>
 <figure class="lesson-figure">
  <svg viewBox="0 0 440 330" aria-hidden="true" class="lesson-art"></svg>
  <div class="knob-row"><label for="tech-control">${data.label}</label><output for="tech-control" class="tech-value"></output></div>
  <input id="tech-control" type="range" min="${data.lo}" max="${data.hi}" step="1" value="${data.first}">
  <div class="quick-values">${data.marks.map(([k,name])=>`<button type="button" data-value="${k}">${name}</button>`).join('')}</div>
  <figcaption class="tech-result"></figcaption>
 </figure>
 <div class="lesson-note"><p>${data.note}</p>${compact?'':`<a href="${url('proof',data.n,data.step)}/derive">${data.proof} <span aria-hidden="true">→</span></a>`}</div>`;
 const view=$('.lesson-art',panel),control=$('#tech-control',panel),number=$('.tech-value',panel),report=$('.tech-result',panel);
 const values=all('.quick-values button',panel);
 const rectangle=(x,y,w,h,c)=>svg('rect',`x="${x}" y="${y}" width="${w}" height="${h}" class="${c}"`);
 function shadows(degrees){
   const [a,b]=Hex.original(5),theta=degrees*PI/180;
   const center=Hex.distance[5]-Hex.h;
   const map=([x,y])=>{
     const u=x-center,v=y-.5;
     return [220+94*(u*cos(theta)-v*sin(theta)),182-94*(u*sin(theta)+v*cos(theta))];
   };
   const p=Hex.corners(a).map(map),q=Hex.corners(b).map(map);
   const left=min(...p.map(v=>v[0])),right=max(...q.map(v=>v[0]));
   const extent=(right-left)/94,meet=abs(extent)<1e-10;
   let d=rectangle(left,282,max(0,right-left),43,'overlap-band');
   const drop=(vs,y,cls)=>{
     const low=vs.reduce((a,b)=>a[0]<b[0]?a:b),high=vs.reduce((a,b)=>a[0]>b[0]?a:b);
     d+=line(...low,low[0],y,'shadow-guide')+line(...high,high[0],y,'shadow-guide');
     d+=line(low[0],y,high[0],y,cls);
   };
   drop(p,295,'shadow-a');drop(q,315,'shadow-b');
   d+=poly(p,'school-a')+poly(q,'school-c');
   d+=line(220,9,220,324,meet?'dividing':'trial-axis');
   d+=dot(220,182,5,'school-contact');
   d+=txt(...map(a),'A','school-label','dy=".34em"')+txt(...map(b),'B','school-label','dy=".34em"');
   const comment=meet?t('Zero overlap. The vertical line separates the tiles.','重叠长度为零。竖线成功分开两块。'):
      t('The shadows overlap by '+extent.toFixed(4)+'. The tiles still only touch.','影子重叠了 '+extent.toFixed(4)+'，两块本身仍只相接。');
   return [d,degrees+'°',comment];
 }
 function split(value){
   const r0=Pack.arcRadius, r=value<=100?1.15+(r0-1.15)*value/100:r0+(1.56-r0)*(value-100)/100;
   const s=space(1,135,83,233),pts=[[1.5,0,0],[1,1,0]];
   const {spans,paths}=Pack.arcInfo(pts,r),gamma=asin(.5/r);
   let d=poly(s.ps(pts[0]),'school-a')+poly(s.ps(pts[1]),'school-c');
   d+=line(45,s.y,398,s.y,'shadow-guide')+line(s.x,18,s.x,305,'shadow-guide');
   for(const a of [-gamma,gamma,PI/2-gamma])d+=line(s.x,s.y,...s.polar(a,s.k*r),'ray-mark');
   for(const j of [0,1])for(const [a,b] of paths[j])d+=arc(s.x,s.y,s.k*r,a,b,j?'#08796c':'#2053c4',7);
   d+=arc(s.x,s.y,49,0,gamma,'#995300',3);
   const [ax,ay]=s.polar(gamma/2,69);
   d+=DiskMath.plot(ax,ay+4,'\\gamma',28,17)+dot(s.x,s.y,4,'school-point');
   d+=txt(s.x-15,s.y+21,'O','school-label');
   d+=txt(...s.at([1.79,0]),'A','school-label','dy=".33em"')+txt(...s.at([1.25,1.25]),'C','school-label','dy=".33em"');
   for(const a of [-gamma,gamma,PI/2-gamma])d+=dot(...s.polar(a,s.k*r),4.5,'school-contact');
   const angles=spans.map(v=>v.toFixed(2)+'°');
   return [d,'r ≈ '+r.toFixed(5),'A  '+angles[0]+'　 ·　 C  '+angles[1]];
 }
 function common(value){
   const k=146,w=value/100,span=k*w,half=span/2,h=(k-span)/2;
   const x=220,y=165;
   let d=rectangle(x-h,y-h,2*h,2*h,'common-area');
   for(const a of [-1,1])for(const b of [-1,1]){
     d+=rectangle(x+a*half-k/2,y+b*half-k/2,k,k,'square-shift');
   }
   d+=rectangle(x-half,y-half,span,span,'center-box');
   for(const a of [-1,1])for(const b of [-1,1])d+=dot(x+a*half,y+b*half,5,'school-contact');
   d+=line(x-h,13,x+h,13,'school-dimension');
   for(const X of [x-h,x+h])d+=line(X,7,X,19,'school-dimension');
   return [d,'w = '+w.toFixed(2),t('Common area','公共面积')+'  (1 − w)² = '+((1-w)*(1-w)).toFixed(4)];
 }
 function render(){
   const value=Number(control.value);
   const [d,label,message]=({shadows,split,common})[method](value);
   view.innerHTML=d;
   const math=DiskMath.inline;
   if(method==='split'){
     number.innerHTML=math('r\\approx '+label.slice(4));
     const [a,b]=message.match(/\d+\.\d+/g);
     report.innerHTML=math('A\\colon '+a+'^\\circ')+' · '+math('C\\colon '+b+'^\\circ');
   }else if(method==='common'){
     number.innerHTML=math('w='+label.slice(4));
     report.innerHTML=t('Common area','公共面积')+' '+math('(1-w)^2='+message.split(' = ').pop());
   }else{number.value=label;report.textContent=message}

   control.setAttribute('aria-valuetext',label+'. '+message);
   values.forEach(b=>b.setAttribute('aria-pressed',String(Number(b.dataset.value)===value)));
 }
 values.forEach(b=>b.onclick=()=>{control.value=b.dataset.value;render()});
 control.oninput=render;render();
}
