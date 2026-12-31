'use strict';
function ProofDiagram(ui,{n,step,zh},target){
const {t,range,fmt,icon}=ui;
const fig=target||ui.$('#diagram');
const prefix=target?'story-'+step+'-':'';
const selector=q=>q.replace(/^#diagram /,'').replace(/#/g,'#'+prefix);
const $=q=>fig.querySelector(selector(q)),all=q=>Array.from(fig.querySelectorAll(selector(q)));
const {space,line,svg,arc,txt,poly,dot,frame,simple,path,circularMark}=Ink;
const {PI,TAU,radii,bounds,arcRadius,original,limit,slide,arcInfo,inspect,groups,point,clamp,L}=Pack;
const {round,floor,cos,sin,abs,hypot}=Math, tiles=original(n),r=radii[n];
const ns=(v,d=3)=>fmt(v,d),int=v=>v.toLocaleString('en-US');
const slate='#193e79',gold='#ba600c',blue='#1855c6',teal='#0a7476',red='#b43727';
const base=(rad=188,x=250,y=209)=>space(r,rad,x,y);
const text=(x,y,l,c='ink-label')=>txt(x,y,l,c);
function plot(h,controls='',cap=''){
  fig.innerHTML=`<div class="diagram-paper"><svg class="viz" id="viz" viewBox="0 0 500 ${h}" aria-hidden="true"></svg></div>
    <div class="controls">${controls}</div><figcaption class="diag-cap"><div class="reading" id="readout" aria-live="polite"></div>${cap?`<p>${cap}</p>`:''}</figcaption>`.replace(/\b(id|for)="/g,'$1="'+prefix);
}
const put=(picture,info='')=>{$('#viz').innerHTML=picture;const output=$('#readout');output.innerHTML=info;DiskMath.prose(output)};
function buttons(key,names,defaultIndex=0){
 return `<div class="options" id="${key}" role="group">${names.map((v,j)=>`<button type="button" aria-pressed="${j===defaultIndex}" data-at="${j}">${v}</button>`).join('')}</div>`;
}
function bind(key,onSelect){
 const list=all('#'+key+' button');
 list.forEach((b,i)=>b.onclick=()=>{
   list.forEach((other,j)=>other.setAttribute('aria-pressed',j===i));onSelect(i);
 });
}
function displayed(key,v){all('#'+key+' button').forEach((x,i)=>x.setAttribute('aria-pressed',i===v))}
const row=(id,label,min,max,inc,val)=>`<div class="range-row"><label for="${id}">${label.replace('ρ',()=>DiskMath.inline('\\rho'))}</label>${range(id,label,min,max,inc,val)}<output id="${id}-out" for="${id}"></output></div>`;
const out=(id,value)=>{$('#'+id+'-out').textContent=value};
const pin=(s,x,y)=>dot(...s.at([x,y]),4.7,'origin');
function tenMotion(){
 const s=base(),keys=[4,5,6,7,8,9];
 plot(418,buttons('which',[t('Top','上'),t('Bottom','下'),t('Row 1','横 1'),t('Row 2','横 2'),t('Row 3','横 3'),t('Row 4','横 4')])+row('pos',t('Position','坐标'),0,1000,1,100),t('Choose a square and slide it along the highlighted track.','选择方块，再沿允许的方向滑动高亮的那一块。'));
 let i=4;
 const input=$('#pos');
 function render(){
  const [a,l,h]=limit(tiles,i);
  const q=tiles[i],v=q[a],track=x=>s.at(a?[0,x]:[x,0]);
  out('pos',ns(v,4));
  let body=frame(s)+simple(tiles,s,(_,j)=>j<4?'b':j===i?'gold':'p');
  for(const k of keys)if(k!==i)body+=dot(...s.at(tiles[k]),5,'gold-pin');
  body+=line(...track(l),...track(h),'slider-track')+dot(...track(v),6,'origin');
  for(const p of [[-1.5,-1.5],[-1.5,1.5],[1.5,-1.5],[1.5,1.5]])body+=dot(...s.at(p),4.6,'contact');
  body+=line(s.x,s.y,...s.at([1.5,1.5]),'radius-dash')+pin(s,0,0);
  put(body,DiskMath.inline(ns(l,5)+'\\le '+(a?'y':'x')+'\\le '+ns(h,5)));
 }
 function choose(k){
   i=keys[k];const [a,l,h]=limit(tiles,i);
   input.disabled=h-l<1e-10;
   input.value=input.disabled?500:round((tiles[i][a]-l)/(h-l)*1000);render();
 }
 input.oninput=()=>{const [a,l,h]=limit(tiles,i);slide(tiles,i,l+(h-l)*input.value/1000);render()};
 bind('which',choose);choose(0);
}
function probe(){
 const ten=n===10,s=base();
 const marks=ten?[1,arcRadius,1.6,arcRadius]:[1.32,Math.SQRT2,1.7];
 plot(418,row('probe',t('Radius ρ','半径 ρ'),.65,2,'any',marks[ten?1:0])+buttons('marks',ten?['1.00',t('Unit chord','单位弦'),'1.60',t('At a joint','看交界点')]:['1.32','$\\sqrt{2}$','1.70'],ten?1:0),ten?t('Colored arcs lie inside squares. Dashed red arcs are gaps.','彩色弧落在方块内，红色虚线是未覆盖的圆弧。'):t('Look along the four diagonals for gaps in the test circle.','观察四条斜向半径附近有没有未被覆盖的弧。'));
 const input=$('#probe');
 function change(a,joint=false){
  const rad=Number(a);
  input.value=rad;out('probe',ns(rad,5));
  displayed('marks',joint?3:marks.findIndex(x=>abs(x-rad)<1e-8));
  let data=arcInfo(tiles,rad),body=frame(s)+simple(tiles,s,(_,i)=>joint&&i===3?'gold':joint&&i===9?'a':ten&&data.spans[i]<1e-7?'muted':'ghost');
  if(!ten)body+=circularMark(s,1.32,'support');
  const radius=s.k*rad;
  const each=data.paths.flatMap((rows,i)=>rows.map(([a,b])=>({a,b,i}))).sort((l,r)=>l.a-r.a);
  const palette=[blue,teal,'#985213','#713fae'];
  let end=0;
  const missing=(a,b)=>{if(b-a>1e-7)body+=arc(s.x,s.y,radius,a,b,red,5,'stroke-dasharray="5 3"')};
  for(let j=0;j<each.length;j++){
   const {a,b,i}=each[j];missing(end,a);
   body+=arc(s.x,s.y,radius,a,b,'white',9)+arc(s.x,s.y,radius,a,b,joint&&i<4?gold:joint?blue:ten?palette[i%4]:blue,5);
   end=Math.max(end,b);
  }
  missing(end,TAU);
  for(let v of each){
   if(abs(v.a)>1e-8)body+=dot(...s.polar(v.a,radius),3.25,'arc-point');
  }
  body+=dot(s.x,s.y,4,'origin');
  const exact=ten&&abs(rad-arcRadius)<1e-8;
  if(joint){
    const orient=PI/8,at=d=>s.polar(orient,radius+d*s.k);
    body+=line(s.x,s.y,...at(.49),'spoke');
    body+=dot(...at(.30),6,'gold-pin')+dot(...at(-.30),6,'contact')+dot(...at(0),4,'origin');
    $('#diagram .diag-cap p').textContent=t('At a shared endpoint, a step away from the origin enters the gold corner. A step inward enters the blue square. Equal arcs have to alternate these two behaviors, forcing four corners.','从公共端点向外走一小步就进入金色角块，向内则进入蓝色块。相邻两段等号弧在端点必须按这两种方式交替，所以恰有四个角块。');
  }else if(ten){
    $('#diagram .diag-cap p').textContent=t('Colored arcs lie inside squares. Dashed red arcs are gaps.','彩色弧落在方块内，红色虚线是未覆盖的圆弧。');
  }
  if(exact&&!joint){
   let a=PI/8,b=PI*3/8;
   body+=line(...s.polar(a,radius),...s.polar(b,radius),'chord')+line(s.x,s.y,...s.polar(a,radius),'spoke')+line(s.x,s.y,...s.polar(b,radius),'spoke');
   body+=text(...s.polar(PI/4,radius+21),'1')+text(...s.polar(PI/4,58),'45°');
  }
  const covered=clamp(data.total,0,360);
  put(body,exact?'$8\\times 45^\\circ= 360^\\circ$':t('Covered ','已覆盖 ')+ns(covered,2)+'° · '+t('Gap ','缺口 ')+ns(360-covered,2)+'°');
 }
 bind('marks',i=>change(marks[i],ten&&i===3));input.oninput=()=>change(input.value);change(marks[ten?1:0]);
}
function budget(){
 const cap=step===5;let I=4,K=3,N=cap?11:10;
 plot(292,cap?buttons('eleventh',[t('Ten squares','十块'),t('Eleven squares','十一块')],1)
 :row('inner',t('Inner I','内块 I'),0,10,1,I)+row('narrow',t('Narrow K','窄类 K'),0,I,1,K),
 cap?t('Both cases use the smallest allowed values of I and K.','两种情形均取 I、K 的最低允许值。'):t('A passing count still has to satisfy the geometry.','通过计数的候选仍须满足几何条件。'));
 function draw(){
  if(cap)I=K=N-8;
  else{
    I=+$('#inner').value;$('#narrow').max=I;K=Math.min(+$('#narrow').value,I);$('#narrow').value=K;out('inner',I);out('narrow',K);
  }
  const need=67000*N+66300*I+21600*K,over=need-999999;
  let body='';
  const side=29,width=442,unit=width/N;
  for(let j=0;j<N;j++){
   const x=side+j*unit;
   body+=svg('rect',`x="${x+2}" y="25" width="${unit-5}" height="${unit-5}" rx="3" class="tile fill-${j<K?'gold':j<I?'b':'ghost'}"`);
  }
  const cats=[[t('All squares','全部方块'),67000,N],[t('Inner bonus','内块加分'),66300,I],[t('Narrow bonus','窄类加分'),21600,K]];
  cats.forEach(([label,c,k],i)=>{
    body+=text(109,106+i*36,label,'table-key')+DiskMath.plot(271,106+i*36,int(c)+'\\times '+k,158,19)+text(418,106+i*36,int(c*k),'ink-label');
  });
  body+=line(30,199,470,199,'hair')+DiskMath.plot(250,248,int(need)+(over>0?'\\gt ':'\\le ')+'999{,}999',432,27,over>0?'#9c361c':'#1647b9');
  const fail=K<N-8;
  const value=fail?t('Too many outer arcs','外部圆弧过多')+' · '+DiskMath.inline((N-K)+'\\times 45^\\circ>360^\\circ'):over>0?t('Over budget by ','超出总量 ')+int(over):t('Passes both counts','满足两条计数条件');
  put(body,`<span class="${fail||over>0?'alert':'accepted'}">${value}</span>`);
 }
 if(cap)bind('eleventh',k=>{N=10+k;draw()});else $('#inner').oninput=$('#narrow').oninput=draw;
 draw();
}
function markers(){
 plot(423,row('turn',t('First cut','首条射线'),5,172,1,67),t('Counting sketch only. Marker positions do not claim a feasible packing.','只演示分组计数，标记位置不代表可行摆法。'));
 function draw(){
  const p=+$('#turn').value;out('turn',p+'°');
  const list=[p,184,276,360+p],marks=[10,55,100,160,205,250,314],s=space(1,163,250,210);
  const v=a=>a*PI/180;let body=frame(s,false,false),counts=[];
  for(let i=0;i<3;i++){
   const a=list[i],b=list[i+1],c=[blue,gold,teal][i];
   body+=line(s.x,s.y,...s.polar(v(a),192),'spoke')+arc(s.x,s.y,163,v(a+.7),v(b-.7),c,5);
   const ms=marks.filter(m=>m>=a&&m<b||m+360>=a&&m+360<b);
   ms.forEach(m=>{body+=dot(...s.polar(v(m)),10,'marker',`fill="${c}"`)});
   body+=text(...s.polar(v((a+b)/2),Math.min(123,81+i*15)).map((x,j)=>x+8*j),ms.length,'big-count');
   counts.push(ms.length);
  }
  body+=dot(s.x,s.y,5,'origin');
  put(body,DiskMath.inline(counts.join(' + ')+' = 7'));
 }
 $('#turn').oninput=draw;draw();
}
function gap(){
 const s=space(r,156,250,167);
 const [lo,hi]=bounds;
 plot(484,row('height',t('Height h','高度 h'),0,1000,1,500)+buttons('ends',[t('Bottom','下端点'),t('Middle','中点'),t('Top','上端点')],1),
 t('Magnified views show the two vertical gaps in side-length units.','下方两幅局部放大图显示竖直间隙，单位为正方形边长。'));
 const input=$('#height');
 function draw(v){
   const h=lo+(hi-lo)*v/1000;
   slide(tiles,6,h);out('height',ns(h,6));input.value=v;displayed('ends',[0,500,1000].indexOf(v));
   let body=frame(s,false,false)+simple(tiles,s,(_,i)=>i===6?'gold':i===7||i===5?'a':'ghost',(_,i)=>[5,6,7].includes(i)?i+1:'');
   const sq=tiles[6],lower=[sq[0],lo-.5],upper=[sq[0]+.5,hi+.5];
   for(let j=0;j<2;j++){
     const [a,b]=j?upper:lower,x=j?369:131,y=390,k=555;
     const centerY=b+(j?-1:1)*(hi-lo)*.5;
     const big=space(1,k,x-a*k,y+centerY*k);
     const id='inset'+j;
     const [px,py]=s.at([a,b]);
     const d=j?hi-h:h-lo;
     body+=dot(px,py,9,'focus-area')+path(`M${px+(j?9:-9)} ${py} L${j?427:73} ${py} V340`,'zoom-guide');
     body+=`<defs><clipPath id="${id}"><rect x="${x-108}" y="340" width="216" height="100" rx="6"/></clipPath></defs>`;
     let close=poly(big.ps(tiles[j?7:5]),'tile fill-a')+poly(big.ps(sq),'tile fill-gold');
     const q1=big.at([a,b]),q2=big.at([a,sq[1]+(j?.5:-.5)]);
     close+=line(...q1,...q2,'gap-line')+dot(...q1,3.8,'origin')+dot(...q2,3.8,'origin');
     body+=svg('g',`clip-path="url(#${id})"`,close);
     body+=svg('rect',`x="${x-108}" y="340" width="216" height="100" class="lens-frame" rx="6"`)+text(x,469,(j?t('Above','上方'):t('Below','下方'))+' '+ns(d,5));
   }
   put(body,t('Total travel ','可滑动总长度 ')+ns(hi-lo,8));
 }
 bind('ends',i=>draw(i*500));input.oninput=()=>draw(+input.value);draw(500);
}
function directions(){
 const s=base(177),g=groups(tiles);const i=g.findIndex(l=>l.outer.length===2);
 if(i<0)throw Error('Expected an outer group of two.');g.push(...g.splice(0,i));
 plot(418,buttons('sector',[t('All','全部'),'A · 2','B · 3','C · 3']),t('The dashed circle has radius one. Dots mark square centers.','虚线圆半径为一，圆点表示方块中心。'));
 function draw(v){
  const pallet=['b','mint','gold'],key=['#164baf','#16766d','#a55300'];
  const member=i=>g.findIndex(l=>l.outer.some(o=>o.i===i));
  let body=frame(s,false,false)+simple(tiles,s,(_,i)=>{let j=member(i);return j<0?'p':v===0||j===v-1?pallet[j]:'muted'});
  body+=circularMark(s,1,'inner-circle');
  g.forEach(({i,angle,end,outer},j)=>{
    let a=s.polar(angle,s.rad+6);
    body+=line(s.x,s.y,...a,'spoke')+dot(...s.at(tiles[i]),5.5,'origin');
    body+=arc(s.x,s.y,s.rad+5,angle+.03,end-.03,key[j],v===j+1?9:4);
    const [x,y]=s.polar((angle+end)/2,199);
    body+=text(x,y+6,'ABC'[j]);
    outer.forEach(o=>body+=dot(...s.at(tiles[o.i]),4.5,'marker',`fill="${key[j]}"`));
  });
  body+=dot(s.x,s.y,4,'origin');
  put(body,v===0?DiskMath.inline('2+3+3=8'):t('Outer squares in ','扇区 ')+`${'ABC'[v-1]}${t('',' 中的外块')} · ${g[v-1].outer.map(o=>o.i+1).join(', ')}`);
 }
 bind('sector',draw);draw(0);
}
function shared(){
 const s=space(1,142,250,207);
 plot(422,buttons('paths',[t('Both paths','两条路径'),t('Path A','路径 A'),t('Path B','路径 B')]),t('Cyclic order only. The two paths run counterclockwise from t and u.','只表示环绕次序。两条路径分别从 t 和 u 出发，按逆时针方向经过外块。'));
 const order=['q','O₀','O₁','t','O₂','O₃','u','O₄','O₅','O₆','O₇'];
 const a=i=>PI/2+i*TAU/11;
 function draw(v){
  let body=frame(s,false,false);
  for(let j=0;j<2;j++){
   if(v>0&&v!==j+1)continue;
   const left=j?6:3,right=j?14:11,d=j?190:169,c=j?teal:blue;
   body+=arc(250,207,d,a(left),a(right),c,4);
   body+=dot(...s.polar(a(left),d),6,'marker',`fill="${c}"`);
   body+=line(...s.polar(a(right),d-6),...s.polar(a(right),d+6),'reg',`style="stroke:${c};stroke-width:3"`);
  }
  order.forEach((key,i)=>{
    const [x,y]=s.polar(a(i));
    let active=v===0||v===1&&(i===0||i===3||i===4||i===5||i>6)||v===2&&(i===3||i===1||i===2||i>=6);
    const p=!active?'muted':key.length===1?'a':i>=7?'gold':'ghost';
    body+=svg('rect',`x="${x-19}" y="${y-19}" width="38" height="38" rx="${key.length===1?19:5}" class="tile fill-${p}"`)+(key.length===1?text(x,y+6,key):DiskMath.plot(x,y+6,'O_'+('₀₁₂₃₄₅₆₇'.indexOf(key[1])),42,18));
  });
  body+=text(250,202,t('Shared','共用位置'),'table-key')+DiskMath.plot(250,239,'O_4\\ldots O_7',152,24);
  put(body,v===0?t('Four shared outer positions','共用四个外块位置'):DiskMath.inline(v===1?'t\\cdot O_2\\,O_3\\cdot O_4\\,O_5\\,O_6\\,O_7\\cdot q':'u\\cdot O_4\\,O_5\\,O_6\\,O_7\\cdot O_0\\,O_1\\cdot t'));
 }
 bind('paths',draw);draw(0);
}
function contacts(){
 const s=base(),check=inspect(tiles);
 plot(418,buttons('edges',[t('Both','全部'),t('Rim','触壁'),t('Between squares','方块之间')]),t('Dots show wall contacts. A line joins the centers of each touching pair.','圆周上的点表示触壁顶点，线段连接互相接触的方块中心。'));
 function draw(v){
  let body=frame(s,false,false)+simple(tiles,s,(_,i)=>i===6?'gold':'ghost');
  if(v!==1)for(const [i,j] of check.touch)body+=line(...s.at(tiles[i]),...s.at(tiles[j]),'edge-link');
  if(v!==2)for(const [i,q] of check.wall)body+=line(...s.at(tiles[i]),...s.at(q),'wall-link')+dot(...s.at(q),5.8,'gold-pin');
  for(const q of tiles)body+=dot(...s.at(q),4.5,'contact');
  const caps=[check.wall.length+t(' wall contacts',' 处触壁'),check.touch.length+t(' touching pairs',' 对方块接触')];
  put(body,v?caps[v-1]:caps.join(' · '));
 }
 bind('edges',draw);draw(0);
}
function stability(){
 plot(335,row('excess',t('Extra radius','增加半径'),0,1000,1,500)+buttons('delta',[t('At optimum','最优'),t('Halfway','中间'),t('Upper limit','上限')],1),t('All axes use the same scale within the graph. The curves look straight over this tiny interval.','两条曲线共用一组坐标轴，在这段极短区间上看起来近似直线。'));
 const input=$('#excess');
 const max=3.866713551159957e-9;
 const delta=e=>e*(1+e/(2*r));
 function draw(v){
  input.value=v;displayed('delta',[0,500,1000].indexOf(v));
  const e=max*v/1000,D=delta(e),x=75+387*v/1000;
  $('#excess-out').innerHTML=DiskMath.inline(ns(e*1e9,4)+'\\times10^{-9}');
  let body=text(85,30,t('Bound','误差上界'),'table-key')+DiskMath.plot(163,30,'\\times10^6',83,18);
  const y=d=>263-d*1e6*132;
  for(let k=0;k<5;k++)body+=line(75,y(k*.4e-6),462,y(k*.4e-6),'hair')+text(45,y(k*.4e-6)+5,ns(k*.4,1),'table-key');
  body+=line(75,y(1.6e-6),75,263,'reg')+line(75,263,462,263,'reg')+line(x,51,x,263,'zoom-guide');
  for(const k of [201,402]){
    let c=k===201?blue:gold;
    const curve=Array.from({length:61},(_,j)=>(j?'L':'M')+(75+387*j/60)+' '+y(k*delta(max*j/60))).join(' ');
    body+=path(curve,'curve',`stroke="${c}" stroke-width="3" fill="none"`)+dot(x,y(k*D),6,'marker',`fill="${c}"`);
    body+=DiskMath.plot(420,y(k*delta(max*.89))-13,k+'\\Delta',94,18);
  }
  body+=text(75,292,'0','table-key')+text(434,292,'3.867','table-key')+text(220,321,t('Extra radius','半径增量'),'table-key')+DiskMath.plot(315,321,'\\times10^9',100,18);
  const show=val=>val>0?val.toExponential(3).replace(/e(-?\d+)/,'\\times 10^{$1}'):'0';
  put(body,DiskMath.inline('201\\Delta\\approx '+show(201*D))+'　'+DiskMath.inline('402\\Delta\\approx '+show(402*D)));
 }
 bind('delta',i=>draw(i*500));input.oninput=()=>draw(+input.value);draw(500);
}
function cross(){
 plot(420,buttons('corners',[t('Full grid','完整网格'),t('Remove corners','去掉四角')],1),t('The grid spacing stays fixed while the enclosing radius changes.','方格的边长保持不变，外接圆半径随构型变化。'));
 function draw(v){
  const wall=v?r:Math.sqrt(8),s=space(wall,wall*68,250,210);
  let body=frame(s)+simple(tiles,s,(_,i)=>i%2?'a':'p');
  for(let x of [-1.5,1.5])for(let y of [-1.5,1.5]){
    body+=poly(s.ps([x,y,0]),v?'missing-cell':'tile fill-gold');
  }
  const p=v?[2,1]:[2,2];
  body+=line(s.x,s.y,...s.at(p),'radius-dash')+dot(s.x,s.y,4,'origin')+dot(...s.at(p),5,'contact');
  if(v)for(let [,p] of inspect(tiles).wall)body+=dot(...s.at(p),4.7,'contact');
  put(body,v?t('12 squares · radius $\\sqrt{5}$','12 块 · 半径 $\\sqrt{5}$'):t('16 squares · radius $2\\sqrt{2}$','16 块 · 半径 $2\\sqrt{2}$'));
 }
 bind('corners',draw);draw(1);
}
function measures(){
 const coeff=[[.20,2955235135],[.44,622377870],[.54,11086314513],[.56,542913401],[1.23,11727426578],[1.28,21615044889],[1.36,7723453843],[1.4,13129167069],[1.44,7285467437],[1.49,4865329067],[1.54,16952833841],[1.6,2769430190],[1.66,3204398918]];
 plot(418,row('weight',t('Test circle','测试圆'),1,13,1,6),t('Gold squares are inner. The highlighted ring is one of thirteen in the first measure.','金色为内块。加粗的圆是第一组测度中十三条测试圆之一。'));
 const s=base();
 function draw(){
   const j=+$('#weight').value-1;
   const [rad,w]=coeff[j];out('weight',(j+1)+' / 13');
   let body=frame(s,false,false)+simple(tiles,s,q=>hypot(q[0],q[1])<=1?'gold':'ghost');
   for(const q of tiles)body+=dot(...s.at(q),3.5,'contact');
   for(const [v] of coeff)body+=circularMark(s,v,'measure-line');
   body+=circularMark(s,1,'inner-circle');
   const seg=arcInfo(tiles,rad);
   body+=circularMark(s,rad,'test-guide');
   seg.paths.forEach((a,i)=>a.forEach(([p,z])=>body+=arc(s.x,s.y,s.k*rad,p,z,hypot(tiles[i][0],tiles[i][1])<1?gold:blue,4)));
   put(body,DiskMath.inline('\\rho='+ns(rad,2))+'　'+DiskMath.inline('a='+ns(w/1e10,10)));
 }
 $('#weight').oninput=draw;draw();
}
function equality(){
 const a=.8924536956408,b=.339171315603085,m=4*a+8*b;
 plot(290,row('count',t('Inner k','内块数 k'),3,12,1,4),t('Gold denotes the inner contribution. Blue denotes the outer contribution. The vertical line marks the available mass.','金色是内块贡献，蓝色是外块贡献，竖线标出可用总量。'));
 function draw(){
  const k=+$('#count').value,score=k*a+(12-k)*b;
  out('count',k);
  const x=v=>35+v*430/(12*a);
  let body=DiskMath.plot(250,47,k+'\\alpha+'+(12-k)+'\\beta\\approx '+ns(score,6),400,26);
  for(let j=0;j<12;j++){
   const start=j<k?j*a:k*a+(j-k)*b,end=start+(j<k?a:b);
   body+=svg('rect',`x="${x(start)}" y="97" width="${x(end)-x(start)-1.3}" height="45" class="tile fill-${j<k?'gold':'a'}" rx="2"`);
  }
  body+=line(x(m),72,x(m),165,'chord')+DiskMath.plot(x(m),190,'4\\alpha+8\\beta\\approx '+ns(m,5),235,18);
  body+=text(250,254,t('Difference ','差额 ')+(k>4?'+':'')+ns(score-m,6),k>4?'math-alert':'math-total');
  put(body,k===3?t('The first estimate excludes $k= 3$.','第一条估计排除了 $k= 3$。'):k===4?t('Exact fit. Every square must attain equality.','恰好用尽。每个方块都必须取等号。'):t('These squares require too much mass.','这些方块需要的总量太大。'));
 }
 $('#count').oninput=draw;draw();
}
function rigid(){
 const s=base();
 plot(418,row('sides',t('Sides filled','填满边数'),0,4,1,4),t('Each dark dot on the unit circle is a side midpoint. Only two outer squares can meet there.','单位圆上的深色点是边的中点。每个中点只能接两块外块。'));
 function draw(){
  const v=+$('#sides').value;out('sides',v+' / 4');
  const slot=([x,y])=>y>1?1:x>1?2:y< -1?3:x< -1?4:0;
  let body=frame(s);
  tiles.forEach(q=>body+=poly(s.ps(q),slot(q)>v?'missing-cell':'tile fill-'+(slot(q)===0?'gold':'a')));
  for(let q of tiles)if(slot(q)<=v)body+=dot(...s.at(q),3.5,'contact');
  for(const [i,p] of inspect(tiles).wall)if(slot(tiles[i])<=v)body+=dot(...s.at(p),4.5,'contact');
  body+=circularMark(s,1,'inner-circle');
  for(const mid of [[0,1],[1,0],[0,-1],[-1,0]])body+=dot(...s.at(mid),5.9,'origin');
  body+=pin(s,0,0);put(body,DiskMath.inline('4+'+v+'\\times 2='+(4+2*v)));
 }
 $('#sides').oninput=draw;draw();
}
({10:[tenMotion,probe,budget,markers,budget],11:[gap,directions,shared,contacts,stability],12:[cross,measures,probe,equality,rigid]})[n][step-1]();
}
