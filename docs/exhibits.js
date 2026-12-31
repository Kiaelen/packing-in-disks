'use strict';
/* Every figure owns its controls. Two copies can appear in different chapters
   without sharing input state, pointer listeners, or SVG definition ids. */
function HexPanel(ui,{n,step},fig){
 Museum(ui,n,fig,n===4?['balance','rays','mark','envelope','contact','turns'][step-1]:['build','contact','mark','envelope','coeff','turns'][step-1]);
}
function Museum(ui,n,fig,kind){
const {t,fmt}=ui;
const {PI,TAU,deg,h,mark,point,bound,radii,distance,rotate,projectMin}=Hex;
const {pack}=HexArt;
const {poly,svg,line,dot,txt,space,path,frame,arc}=Ink;
const {max,min,abs,sin,cos,sqrt,atan2,hypot,round}=Math;
const he=n<10,R=he?radii[n]:Pack.radii[n],D=distance[n],opt=he?Hex.original(n):Pack.original(n);
const $=sel=>fig.querySelector(sel),all=sel=>Array.from(fig.querySelectorAll(sel));
const col={blue:'#1557c5',teal:'#057b77',ink:'#0d3159',gold:'#a75306',red:'#b53d21',soft:'#a1b9db'};
const c=(x,k=4)=>fmt(abs(x)<1e-11?0:x,k);
const fixed=(x,k=2)=>c(x,k)+'°';
const ink=(x,y,name,cls='ink-label')=>txt(x,y,name,cls);
const paint=(p,q,color=col.ink,width=2,dash='')=>line(...p,...q,'no-hit',`stroke="${color}" stroke-width="${width}" stroke-linecap="round" stroke-dasharray="${dash}"`);
const pin=(p,color=col.ink,r=5)=>dot(...p,r,'marker',`fill="${color}"`);
const trace=(ps,color,width=3,dash='')=>path(ps.map(([a,b],i)=>(i?'L':'M')+a.toFixed(2)+' '+b.toFixed(2)).join(' '),'no-hit',`fill="none" stroke="${color}" stroke-linejoin="round" stroke-width="${width}" stroke-dasharray="${dash}"`);
const each=(count,run)=>Array.from({length:count},(_,i)=>run(i)).join('');
const legend=(a,b)=>`<div class="plot-legend"><span><i></i>${a}</span><span><i></i>${b}</span></div>`;
const row=(id,label,lo,hi,inc,v)=>`<label class="range-row"><span>${label}</span><input type="range" data-knob="${id}" min="${lo}" max="${hi}" step="${inc}" value="${v}" aria-label="${label}"><output data-output="${id}"></output></label>`;
const option=(key,labels,selected=0)=>`<div class="options" data-set="${key}">${labels.map((l,i)=>`<button type="button" data-index="${i}" aria-pressed="${i===selected}">${l}</button>`).join('')}</div>`;
const knob=id=>$('[data-knob="'+id+'"]'),read=id=>Number(knob(id).value);
const out=(id,s)=>{$('[data-output="'+id+'"]').textContent=s};
const select=(id,index)=>all('[data-set="'+id+'"] button').forEach((b,i)=>b.setAttribute('aria-pressed',i===index));
const bind=(key,fn)=>all('[data-set="'+key+'"] button').forEach((b,i)=>b.onclick=()=>{select(key,i);fn(i)});
const buttons=(id,vals,run)=>bind('preset',i=>{knob(id).value=vals[i];run()});
const set=(height,controls,description,extra='')=>{
 fig.dataset.exhibit=kind;fig.classList.add('exhibit-panel');
 fig.innerHTML=`<div class="diagram-paper"><svg class="viz" viewBox="0 0 500 ${height}" aria-hidden="true"></svg></div>${extra}<div class="controls">${controls}</div><figcaption class="diag-cap"><div class="reading" aria-live="polite"></div><p>${description}</p></figcaption>`;
};
const draw=(picture,result,explanation)=>{
 $('.viz').innerHTML=picture;$('.reading').innerHTML=result;
 if(explanation!==undefined)$('.diag-cap p').innerHTML=explanation;
 DiskMath.prose($('.reading'));DiskMath.prose($('.diag-cap p'));
};
const hook=fn=>{all('input[type=range]').forEach(input=>input.oninput=fn);fn()};
const axes=(r=R,px=186,cy=202)=>space(r,px,250,cy);
const center=s=>[s.x,s.y];
const issue=msg=>`<span class="alert">${msg}</span>`;
const fine=msg=>`<span class="accepted">${msg}</span>`;
const chips=(i,x,names,values,eps=.000001)=>select(i,values.findIndex(p=>abs(p-x)<eps));
function balance(){
 const even=2*h/(.5+h),v0=D;
 const choices=[even,D,1.39];
 set(400,row('x',t('Horizontal x','横向距离 x'),1.19,1.42,'any',even)+option('preset',[t('Equal distances','等距离'),t('Balance','恰好平衡'),t('Past balance','越过平衡点')]),
 t('The dashed rim marks the optimum. The solid rim follows the most distant vertex.','虚线圆标出最小半径，实线圆跟随最远的顶点。'));
 function redraw(){
  const x=read('x'),y=2-x/(2*h),v=Hex.cross(x,y),rad=Hex.size(v),s=axes(rad,rad*79,200);
  const distSide=hypot(x+h,.5),distTip=y+1;
  let b=frame(s,false,false)+pack(v,s,(i)=>i%2?'sky':'sea');
  b+=dot(s.x,s.y,R*s.k,'reference-circle');
  b+=poly(v.map(s.at),'polygon-guide');
  for(const [i,p] of v.entries()){
   b+=pin(s.at(p));
   for(const a of Hex.corners(p))if(abs(hypot(...a)-rad)<1e-8)b+=pin(s.at(a),col.gold,6);
  }
  b+=paint(center(s),s.at(v[0]),col.blue)+paint(center(s),s.at(v[1]),col.teal)+pin(center(s));
  b+=ink(s.x+x*s.k*.5,188,'x')+ink(234,s.y-y*s.k*.5+5,'y');
  out('x',c(x,5));chips('preset',x,null,choices);
  const delta=rad-R;
  draw(b,t('Radius ','所需半径 ')+c(rad,7)+(abs(delta)<1e-9?' · '+fine(t('balanced','达到平衡')):' · +'+c(delta,6)),
  t('Sides ','平边 ')+c(distSide,5)+'　'+t('Tips ','尖角 ')+c(distTip,5)+'<br>'+t('The solid rim follows the larger value.','实线圆由较大的读数决定。'));
 }
 buttons('x',choices,redraw);hook(redraw);
}
function build(){
 set(412,row('copies',t('Copies','已放块数'),1,5,1,5)+option('layers',[t('Sectors','扇区'),t('Inner pentagon','内五边形'),t('Centers','五个中心')]),'');
 let mode=0;
 function redraw(){
  const k=read('copies'),s=axes(R,184,205),v=opt.slice(0,k);
  let b=frame(s,false,false);
  if(mode===0)b+=each(k,i=>{
   const a=(72*i-36)*deg;
   return paint(center(s),s.polar(a),col.teal,1.7,'5 4')+paint(center(s),s.polar(a+72*deg),col.teal,1.7,'5 4')+arc(s.x,s.y,194,a+.02,a+72*deg-.02,i%2?col.ink:col.teal,4);
  });
  b+=pack(v,s);
  if(mode===1||mode===0){
   b+=poly(opt.map(q=>s.at(point(q,-h,-.5))),mode===1?'pentagon-window':'pentagon-guide');
   b+=each(k,i=>paint(s.at(point(v[i],-h,-.5)),s.at(point(v[i],-h,.5)),col.gold,3.5));
  }
  if(mode===0)b+=arc(s.x,s.y,31,-36*deg,36*deg,col.blue,2.4)+ink(273,211,'72°');
  if(mode===1)b+=ink(287,211,'1')+ink(250,208,'O');
  if(mode===2)b+=poly(opt.map(s.at),'polygon-guide')+each(5,i=>pin(s.at(opt[i]),i<k?col.blue:'#a6bbd4',5))+paint(center(s),s.at(opt[0]),col.ink,2.2)+ink(305,191,'D');
  for(const [,p] of Hex.inspect(v,R).wall)b+=pin(s.at(p),col.blue);
  b+=pin(center(s),col.ink,3.7);
  out('copies',k+' / 5');draw(b,DiskMath.inline(k+'\\times72^\\circ='+(k*72)+'^\\circ'),
  [t('Each inward edge spans $72^\\circ$ at the center.','每条内侧边对应 $72^\\circ$ 的圆心角。'),t('The five inner edges are the sides of a unit regular pentagon.','五条朝内的边围成边长为一的正五边形。'),t('The larger pentagon connects the five possible center positions.','大五边形的顶点是五块的中心位置。')][mode]);
 }
 bind('layers',i=>{mode=i;redraw()});hook(redraw);
}
function rays(){
 const trial=n===4?.91:1.25,gap=360/n,maxA=Hex.twin(n,2).mx;
 const test=[.60,trial,maxA];
 set(414,row('offset',t('Shift a','平移量 a'),.58,maxA,'any',trial)+option('preset',[t('Start','起点'),t('Test pair','反例'),t('At the rim','触壁')],1),'',legend(t('Center rays','中心射线'),t('Assigned rays','指定方向')));
 function redraw(){
  const a=read('offset'),s=axes(R,184,205),{tiles,raw,corrected}=Hex.twin(n,a);
  let b=frame(s,false,false)+pack(tiles,s,i=>i?'p':'foam');
  const l=raw*2/deg,d=corrected*2/deg;
  const [x,y]=center(s);
  for(const j of [-1,1]){
   b+=paint([x,y],s.polar(j*raw),col.blue,2.6)+paint([x,y],s.polar(j*corrected,193),col.gold,2.6,'7 4');
   b+=pin(s.at([a,h*j]),col.blue)+pin(s.polar(j*corrected,193),col.gold,4);
  }
  b+=arc(x,y,39,-raw,raw,col.blue,2.4)+arc(x,y,64,-corrected,corrected,col.gold,2.5,'stroke-dasharray="5 2"');
  b+=pin([x,y])+ink(147,170,fixed(l),'ink-big-blue')+ink(147,252,fixed(d),'ink-big-gold');
  b+=ink(147,137,t('Centers','中心'),'table-key')+ink(147,219,t('Assigned','指定'),'table-key');
  b+=paint([x,y],s.at([a,0]),col.ink,1.5,'4 3')+pin(s.at([a,0]),col.ink,3.7);
  out('offset',c(a,5));chips('preset',a,null,test);
  const cmp=(value,op)=>DiskMath.inline(c(value,2)+'^\\circ'+op+gap+'^\\circ');
  draw(b,(l<gap-1e-8?issue(cmp(l,'\\lt ')):cmp(l,'\\ge '))+'　'+fine(cmp(d,abs(d-gap)<1e-8?'=':'\\ge ')),
   t('Both tiles fit. Only this pair is being tested.','两块都在圆内，图中只检验这一对。')+' '+t('Farthest vertex ','最远顶点 ')+c(Hex.size(tiles),5));
 }
 buttons('offset',test,redraw);hook(redraw);
}
function marker(){
 const end=(R-1)/2,choices=n===4?[0,end/2,end]:[0,.25,.2501,end];
 set(452,row('alt',t('Arc height y','弧上高度 y'),0,end,'any',n===4?end/2:.25)+option('preset',n===4?[t('Base','下端点'),t('Mid-height','中间'),t('Top','上端点')]:['0','0.25','0.2501',t('Top','上端点')],1),'',legend(t('Center ray','中心射线'),t('Assigned ray','指定方向')));
 function redraw(){
  const y=read('alt'),{x,f}=mark(n,y),s=space(R,300,88,301),v=[x,y,0],o=center(s),beta=atan2(y,x),p=s.at(v);
  const zeta=n===4?s.at([x-.1*(1-y/end),y]):s.at([.8*x,.8*y]);
  let b=arc(...o,300,-.285,1.175,col.ink,2)+paint(o,s.polar(0,323),'#7998bd',1.3,'6 4')+paint(o,s.polar(PI/6,327),'#7998bd',1.3,'6 4');
  b+=pack([v],s,()=> 'foam');
  const pts=Array.from({length:81},(_,i)=>{const r=mark(n,end*i/80);return s.at([r.x,r.y])});
  b+=trace(pts,col.teal,4.5);
  b+=paint(o,s.polar(beta,345),col.blue,2.2)+paint(o,s.polar(f,351),col.gold,2.6,'8 4')+paint(zeta,p,col.ink,2.5);
  b+=pin(o)+pin(p,col.teal)+pin(s.at([x+h,y+.5]),col.gold,5.6);
  b+=ink(65,310,'O')+ink(409,324,'0°')+ink(377,124,'30°');
  b+=DiskMath.plot(109,75,'f='+c(f/deg,3)+'^\\circ',190,23,'#8c4f02');
  b+=DiskMath.plot(110,106,'\\theta='+c(beta/deg,3)+'^\\circ',185,20);
  out('alt',c(y,5));chips('preset',y,null,choices);
  draw(b,n===4?DiskMath.inline('A='+c(x,6))+'　'+DiskMath.inline('K='+c(Hex.K,5)):DiskMath.inline('\\rho='+c(y<=.25?.454*y:.032+.32*y,6)),
    n===4?t('The green arc traces the possible extended centers. At both endpoints the two rays coincide.','绿色弧线给出延长后中心的位置。两端点处，两条射线重合。'):t('Try 0.25 and 0.2501. Each point is checked separately, so the small jump is allowed.','比较 0.25 和 0.2501。每个位置分别核验，因此允许这个小跳跃。'));
 }
 buttons('alt',choices,redraw);hook(redraw);
}
function contact(){
 const mid=n===4?60:54,lo=n===4?60:48,span=n===4?90:108;
 const pts=n===4?[46,60,74]:[42,48,54,60,66];
 const v=opt.slice(0,2),p=n===4?[D/2,(R-1)/2]:[D-h,.5];
 let showProjection=false;
 set(422,option('normal-view',[t('Contact','接触处'),t('See projections','看投影')])+row('normal',t('Angle s','角度 s'),30,80,.1,mid)+option('preset',pts.map(v=>v+'°'),n===4?1:2),
 t('Test the orientation of the line at the contact.','试着改变接触处直线的方向。'));
 function redraw(){
   let a=read('normal'),t1=-a*deg,d=Hex.projectMin(v[0],t1)+Hex.projectMin(v[1],t1+PI),valid=d>=-1e-9;
   const s=axes(R,175,193),o=center(s),z=s.at(p),u=[cos(t1),-sin(t1)],w=[sin(t1),cos(t1)];
   const from=(v,a)=>[z[0]+a*v[0],z[1]+a*v[1]];
   let b=frame(s,false,false)+pack(opt,s,i=>i>1?'muted':i===0?'sea':'p');
   for(const q of v)b+=paint(o,s.at(q),col.ink,1.7,'5 4')+pin(s.at(q));
   b+=paint(from(w,-138),from(w,148),valid?col.teal:col.red,3.1)+pin(z,valid?col.teal:col.red,5.8);
   for(const j of [-1,1]){
    const b1=from(u,61*j),b2=from(u,51*j);
    b+=paint(z,b1,col.ink,2,'4 3')+paint(b1,[b2[0]+w[0]*5,b2[1]+w[1]*5],col.ink)+paint(b1,[b2[0]-w[0]*5,b2[1]-w[1]*5],col.ink);
   }
   if(showProjection){
     // Rotate the entire pair until the tested normal is the positive x-axis.
     // In these coordinates interval 2 ends at -b₂ and interval 1 starts at b₁.
     const turned=v.map(tile=>rotate(tile,-t1)),r=space(R,74*R,250,196);
     const shift=rotate([p[0],p[1],0],-t1);
     const [zx,zy]=r.at(shift),bands=turned.map(tile=>Hex.corners(tile).map(pt=>r.at(pt)).sort(([a],[b])=>a-b));
     b=pack(turned,r,i=>i===0?'sea':'p');
     b+=paint([zx,14],[zx,325],valid?col.teal:col.red,2.5,'6 4')+pin([zx,zy],valid?col.teal:col.red,5);
     const left=bands[1].at(-1)[0],right=bands[0][0][0];
     for(const [i,band] of bands.entries()){
       const tone=i===0?col.teal:col.blue,y=i===0?305:286;
       const l=band[0],k=band.at(-1);
       for(const pt of [l,k])b+=paint(pt,[pt[0],y],tone,1.5,'4 4')+pin(pt,tone,4);
       b+=paint([l[0],y],[k[0],y],tone,9);
     }
     if(!valid)b+=svg('rect',`x="${right}" width="${left-right}" y="277" height="37" fill="#cc382b" opacity=".48"`);
     b+=DiskMath.plot(128,348,'-b_2='+c((left-250)/r.k,4),182,19)+DiskMath.plot(372,348,'b_1='+c((right-250)/r.k,4),182,19,'#12334b');
   }
   const x=v=>42+(v-30)*8.28;
   b+=paint([42,395],[456,395],'#d0deec',7)+paint([x(lo),395],[x(60),395],col.teal,8);
   if(n===4)b+=pin([x(60),395],col.teal,6);
   if(n===5)b+=ink(x(48),381,'48°');
   b+=ink(x(60),381,'60°')+pin([x(a),395],valid?col.ink:col.red,6);
   out('normal',fixed(a,1));chips('preset',a,null,pts);
   draw(b,`${DiskMath.inline('b_1+b_2='+c(d,5))}　${valid?fine(t('Separates','可以分开')):issue(t('Line cuts a tile','穿过内部'))}`,
    showProjection?t('The blue interval ends at $-b_{2}$. The green one begins at $b_{1}$. They can be separated exactly when $-b_{2}\\le b_{1}$.','蓝色区间的右端是 $-b_{2}$，绿色区间的左端是 $b_{1}$。能沿这个方向分开，恰好等价于 $-b_{2}\\le b_{1}$。'):t('Normal offsets ','法线偏差 ')+DiskMath.inline(c(a,1)+'^\\circ+'+c(span-a,1)+'^\\circ='+span+'^\\circ')+t('. The tiles stay still.','。两块始终没有移动。'));
 }
 bind('normal-view',i=>{showProjection=i===1;redraw()});
 buttons('normal',pts,redraw);hook(redraw);
}
function envelope(){
 const four=n===4;
 const lo=four?-90:0,hi=four?120:108,top=four?1.16:1,bottom=four?-1.65:-1;
 const marks=four?[-60,0,60]:[0,48,54,60,108];
 const labels=four?legend(t('Projection b','最小投影 b'),t('Upper bound','上界')):legend('B(s)',t('Reflected value','对称点的值'));
 set(342,(four?row('alt',t('Arc height','弧上高度'),0,(R-1)/2,'any',.3):'')+row('arg',four?t('Normal t','法线 t'):t('Offset s','偏差 s'),lo,hi,.1,four?60:48)+option('preset',marks.map(x=>x+'°'),four?2:1),'',labels);
 const x=a=>56+(a-lo)/(hi-lo)*415,y=v=>31+(top-v)/(top-bottom)*263;
 function redraw(){
   const a=read('arg'),u=four?mark(n,read('alt')):{f:0};
   const low=t=>four?projectMin([u.x,u.y,0],t*deg):bound(5,t*deg);
   const high=t=>four?bound(4,abs(t*deg-u.f)):bound(5,(108-t)*deg);
   const b=low(a),B=high(a),ok=!four||b>=h-D-1e-9;
   const curve=fn=>Array.from({length:(hi-lo)*2+1},(_,i)=>[x(lo+i/2),y(fn(lo+i/2))]);
   let pic='';
   for(const v of [-1,-.5,0,.5,1])pic+=paint([56,y(v)],[471,y(v)],v===0?'#6586ad':'#dae3ef',1.2)+ink(25,y(v)+6,c(v,1),'table-key');
   for(const v of four?[-90,-60,0,60,120]:[0,24,48,60,84,108])pic+=ink(x(v),322,v+'°','table-key');
   if(four)pic+=paint([56,y(h-D)],[471,y(h-D)],'#8a98ac',1.2,'4 4')+DiskMath.plot(107,y(h-D)-8,'h-D',76,17);
   else pic+=svg('rect',`x="${x(48)}" y="31" width="${x(60)-x(48)}" height="263" fill="#f4bc5033"`);
   pic+=trace(curve(low),col.blue,3.6)+trace(curve(high),col.gold,2.9,'7 4');
   pic+=paint([x(a),31],[x(a),294],col.ink,1.6,'4 4')+pin([x(a),y(b)],col.blue,7)+pin([x(a),y(B)],col.gold,4.6);
   out('arg',fixed(a,1));if(four)out('alt',c(u.y,4));chips('preset',a,null,marks);
   draw(pic,four?(ok?t('Slack ','上界减投影 ')+c(B-b,6):t('Below the eligibility threshold','未达到适用门槛')):DiskMath.inline('B(s)='+c(b,5))+'　'+DiskMath.inline('B(108^\\circ-s)='+c(B,5)),
    four?t('Only the part where the blue curve reaches or exceeds $h- D$ is needed.','只需检查蓝线达到或超过 $h- D$ 的部分。'):t('The two readings always sum to zero. Gold shading marks the tight interval.','两处读数之和恒为零。浅金色区域是取等号的区间。'));
 }
 buttons('arg',marks,redraw);hook(redraw);
}
function coeff(){
 const entries=globalThis.HEX_CHECKS,ratio=s=>{let [a,b=1]=s.split('/');return +a/+b};
 set(272,`<label class="domain-select"><span>${t('Polynomial','多项式')}</span><select class="poly-select">${entries.map((e,j)=>`<option value="${j}">${j+1} / 17　${e.name}　[${e.a}, ${e.b}]</option>`).join('')}</select></label>`+row('mix',t('Position u','位置 u'),0,1,.001,.5)+`<details class="rational"><summary>${t('Exact coefficients','显示精确系数')}</summary><div class="fractions"></div></details>`,'');
 const source=$('.poly-select');
 function redraw(){
  const q=entries[+source.value],a=q.c.map(ratio),t0=read('mix'),mx=max(...a);
  const weights=u=>[1,6,15,20,15,6,1].map((k,i)=>k*u**i*(1-u)**(6-i));
  const value=u=>weights(u).reduce((sum,w,i)=>sum+w*a[i],0);
  const w=weights(t0),base=219,hi=v=>base-161*v/mx,lineX=u=>49+402*u;
  let b=paint([22,base],[478,base],'#89a8c6',1.5);
  b+=each(7,i=>{
   const x=lineX(i/6),y=hi(a[i]);
   return svg('rect',`x="${x-20}" y="${y}" width="40" height="${max(0,base-y)}" fill="#4494d8" opacity="${.18+.8*w[i]}" rx="3"`)+paint([x-19,y],[x+19,y],col.blue,2)+DiskMath.plot(x,249,'b_'+i,44,18);
  });
  b+=trace(Array.from({length:121},(_,i)=>[lineX(i/120),hi(value(i/120))]),col.teal,3.5)+pin([lineX(t0),hi(value(t0))],col.gold,6.8);
  b+=ink(250,27,t('Bernstein coefficients and polynomial','Bernstein 系数与多项式'),'table-key');
  out('mix',c(t0,3));
  draw(b,DiskMath.inline('y='+c(q.a+t0*(q.b-q.a),5))+'　'+DiskMath.inline('P(u)\\approx '+c(value(t0),8)),
   t('Bar height is the coefficient, darkness its weight. The green curve is the weighted sum. Each row uses its own vertical scale.','柱高表示系数，深浅表示权重。绿线是加权和。每一行的纵轴单独缩放。'));
 }
 source.onchange=()=>{
  $('.fractions').innerHTML=entries[+source.value].c.map((q,i)=>`<div><span>${DiskMath.inline('b_'+i)}</span><code>${q}</code></div>`).join('');
  redraw();
 };
 source.value='1';source.onchange();hook(redraw);
}
function turns(){
 const gap=360/n,mid=gap/2;
 const s=axes(R,167,207);
 set(416,option('which',[t('At equality','等号构型'),t('One extra tile','再添一块')]),'');
 function redraw(extra){
   const parts=n+extra;
   let b=frame(s,false,false)+(extra?'':pack(opt,s,i=>n===4&&i%2?'sky':'foam'));
   if(!extra&&n===5)b+=poly(opt.map(q=>s.at(point(q,-h,-.5))),'pentagon-window');
   for(let j=0;j<parts;j++){
    const a=j*TAU/parts,z=(j+1)*TAU/parts,c=extra?col.red:j%2?col.blue:col.teal;
    const p=s.polar(a,171);
    b+=paint(center(s),p,c,1.7,'6 5')+arc(s.x,s.y,177,a+.018,z-.018,c,4.7);
    if(!extra)b+=pin(s.at(opt[j]),col.ink);
    b+=pin(p,c,4.7);
    const [x,y]=s.polar((a+z)/2,106);b+=ink(x,y+6,extra?'?':gap+'°');
   }
   b+=pin(center(s));
   if(!extra&&n===4)b+=each(4,j=>{const [x,y]=s.polar(j*PI/2,196);return ink(x,y+6,j%2?'30°':'60°','ink-key-blue')});
   draw(b,DiskMath.inline(parts+'\\times '+gap+'^\\circ='+(parts*gap)+'^\\circ'+(extra?'\\gt360^\\circ':'')),
    extra?t('The extra rays are schematic. Equal gaps would be only ','新射线只是示意。即便均分，每段也只有 ')+fixed(360/parts,1)+t('.','。'):n===4?t('Outer labels show the offsets from each assigned ray to a separating normal.','外侧数字标出每条指定射线和分离法线之间的偏差。'):t('The five center rays now coincide with the assigned directions.','此时五条中心射线与指定方向重合。'));
 }
 bind('which',redraw);redraw(0);
}
function slack(){
 const L=Pack.L,extra=2*L-3,fr=axes(R,180,194);
 const preset=[0,500,1000];
 set(456,row('share',t('Shift row','整排移动'),0,1000,1,500)+option('preset',[t('Far left','靠左'),t('Centered','居中'),t('Far right','靠右')],1),
  t('The strip magnifies the spare length at the two ends. All four squares stay in contact in this experiment.','色带放大了两端剩余的长度。这个实验中，四块始终紧挨着。'));
 function redraw(){
   const v=read('share'),u=v/1000,tiles=Pack.copy(opt),s=fr;
   for(let i=0;i<4;i++)tiles[i+6][0]=-L+i+u*extra;
   let b=frame(s,false,false)+Ink.simple(tiles,s,(_,i)=>i>=6?'gold':'ghost');
   for(let j=6;j<=9;j++)b+=pin(s.at(tiles[j]),col.ink,3.7);
   for(let sign of [-1,1]){
    b+=paint(s.at([sign*L,-.57]),s.at([sign*L,.57]),col.blue,1.7,'3 4');
   }
   const x=40+420*u;
   b+=paint([40,397],[460,397],'#d2e1f3',13);
   if(u>0)b+=paint([40,397],[x,397],col.teal,13);
   if(u<1)b+=paint([x,397],[460,397],col.blue,13);
   b+=pin([x,397],col.ink,5)+ink(116,436,t('Left ','左侧 ')+c(u*extra,5))+ink(385,436,t('Right ','右侧 ')+c((1-u)*extra,5));
   out('share',c((u-.5)*extra,5));chips('preset',v,null,preset);
   draw(b,DiskMath.inline('2L-3='+c(extra,8)+'\\ldots'));
 }
 buttons('share',preset,redraw);hook(redraw);
}
function tilt(){
 const labels=n===11?[t('Original tilt','原倾角'),t('Halfway','一半'),t('Parallel','全部摆正')]:[t('No turn','不转'),t('Halfway','转一半'),t('Full test','转到底')];
 const alpha=n===5?12:15;
 const vals=[0,50,100];
 set(414,row('twist',n===11?t('Straighten','摆正程度'):t('Turn','旋转量'),0,100,.5,n===11?100:50)+option('preset',labels),t('Center positions stay fixed. Red marks overlaps.','中心位置固定。红色表示重叠。'));
 function redraw(){
   const v=read('twist'),u=v/100,tiles=opt.map((p,i)=>[p[0],p[1],n===11?p[2]*(1-u):p[2]+(i===0?u*alpha*deg:0)]);
   const geom=he?Hex:Pack,check=geom.inspect(tiles,R),s=axes(R,R*79,207);
   let b=frame(s,false,false);
   tiles.forEach((q,i)=>{
     const move=n===11?abs(opt[i][2])>1e-8:i===0;
     if(move)b+=poly(geom.corners(opt[i]).map(s.at),'shadow-tile');
     b+=poly(geom.corners(q).map(s.at),'tile fill-'+(move?'gold':he?'foam':'p'));
   });
   check.hits.forEach(([i,j])=>{b+=poly(geom.overlapRegion(tiles[i],tiles[j]).map(s.at),'experiment-clash')});
   tiles.forEach((q,i)=>{
     b+=pin(s.at(q),col.ink,3.2);
     if(check.outside.includes(i))for(const p of geom.corners(q))if(hypot(...p)>R+1e-9)b+=pin(s.at(p),col.red,5.7);
   });
   b+=dot(s.x,s.y,s.rad,'rim-top');
   out('twist',n===11?c(v,1)+'%':fixed(u*alpha,2));chips('preset',v,null,vals);
   draw(b,(check.hits.length||check.outside.length?issue:fine)(t('Overlapping pairs ','重叠对数 ')+check.hits.length+' · '+t('Outside ','越界块数 ')+check.outside.length),
    t('Fixed centers. Farthest vertex ','保持各块中心不动。最远顶点距圆心 ')+c(check.r,6)+t('. The red points lie outside the original disk.','。红点表示越界顶点。'));
 }
 buttons('twist',vals,redraw);hook(redraw);
}
function diagonal(){
 const s=axes(R,181,205),vals=[1,1.2,Math.SQRT2];
 set(417,row('xy',t('Coordinate a','坐标 a'),.25,Math.SQRT2,'any',1.2)+option('preset',['1','1.2','$\\sqrt{2}$'],1),
 t('The dashed circle has radius two. The gold disk has radius $\\sqrt{2}$.','虚线圆半径为二。金色圆盘半径为 $\\sqrt{2}$。'));
 function redraw(){
   const a=read('xy'),d=a*Math.SQRT2;
   const pt=s.at([a,a]),ok=a<=1+1e-10;
   let b=frame(s,false,false)+Ink.simple(opt,s,()=> 'ghost');
   b+=dot(s.x,s.y,s.k*2,'inner-circle')+dot(s.x,s.y,s.k*Math.SQRT2,'coverage-disk');
   b+=paint(s.at([0,0]),pt,col.ink,2.6)+pin(s.at([0,0]))+pin(pt,ok?col.teal:col.red,6);
   b+=paint(pt,s.at([a,0]),col.blue,1.4,'4 4')+paint(pt,s.at([0,a]),col.blue,1.4,'4 4');
   b+=ink(pt[0]+24,pt[1]-14,'(a, a)',ok?'ink-key-blue':'ink-hot');
   out('xy',c(a,4));chips('preset',a,null,vals);
   draw(b,DiskMath.inline('\\sqrt2\\,a\\approx '+c(d,5))+' · '+(ok?fine(t('Covered','已覆盖')):issue(t('Outside the cross','十字以外'))));
 }
 buttons('xy',vals,redraw);hook(redraw);
}
function inkBudget(){
 const a=.8924536956408,b=.339171315603085;const m=4*a+8*b;
 set(240,row('inner',t('Inner squares','内块数量'),3,8,1,4)+option('preset',['3','4','5'],1),
 t('Each gold block contributes at least $\\alpha$. A blue block contributes at least $\\beta$.','每个金色内块至少贡献 $\\alpha$，每个蓝色外块至少贡献 $\\beta$。'));
 function redraw(){
  const k=read('inner'),v=k*a+(12-k)*b,x=u=>41+418*u/(8*a+4*b);
  let pic=DiskMath.plot(250,33,k+'\\alpha+'+(12-k)+'\\beta',300,25);
  for(let j=0;j<12;j++){
   const start=j<k?j*a:k*a+(j-k)*b,end=start+(j<k?a:b);
   pic+=svg('rect',`x="${x(start)}" y="76" width="${x(end)-x(start)-1.7}" height="57" class="tile fill-${j<k?'gold':'a'}" rx="3"`);
  }
  pic+=paint([x(m),57],[x(m),149])+DiskMath.plot(x(m),176,'4\\alpha+8\\beta',130,19)+ink(250,221,t('Excess ','超出量 ')+(k>4?'+':'')+c(v-m,6),'ink-label');
  chips('preset',k,null,[3,4,5]);out('inner',k);
  draw(pic,k===3?t('The first measure rules this out.','第一组测度已排除这种情况。'):k===4?fine(t('All twelve pay exactly their minimum.','每块都得恰好达到自己的下界。')):issue(t('More than the entire available mass.','已经超过全部可用总量。')));
 }
 buttons('inner',[3,4,5],redraw);hook(redraw);
}
const scenes={balance,build,rays,mark:marker,contact,envelope,coeff,turns,slack,tilt,diagonal,inkBudget};
scenes[kind]();
}
