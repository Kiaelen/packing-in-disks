'use strict';
/* Edits live in this tab. A change of language or count preserves each experiment. */
function PlayPage(ui,{n,hex}){
const geometry=hex?Hex:Pack;
const {$,all,main,icon,glyphBtn,t,url,counts,range,fmt,num,clean,on}=ui;
const {PI,TAU,radii,original,copy,clamp,point,corners,inspect,overlapRegion}=geometry;
const {space,defs,frame,poly,line,dot,txt,svg,screenPoint,project}=Ink;
const ref=radii[n],selected=hex?0:n===10?4:n===11?6:4;
const memory=PlayPage.memory??={};
const experiment=memory[n]??={tiles:original(n),i:selected,wall:ref,history:[]};
const state=experiment,s=space(1,90,265,265);
const desc=hex?t('Drag any hexagon. Turn it with the round handle. Red stripes show overlaps.','拖动任一正六边形，用圆形手柄旋转。红色斜线表示重叠部分。'):t('Drag any square. Use its round handle to rotate it. Overlaps turn red.','拖动任一方块，用圆形手柄旋转。重叠部分会标红。');
const lab=t('Playground','自由实验');
const field=(id,name,lo,hi,v)=>`<div class="range-row"><label for="${id}">${name}</label>${range(id,name,lo,hi,'any',v)}<output id="${id}-value" for="${id}"></output></div>`;
main.innerHTML=`<section class="lab wrap">
 <div class="topline"><div class="kicker">${lab}</div>${counts('play',n)}</div>
 <div class="play-grid"><div class="play-head"><div><h1>${t('Try your own packing','试试你的摆法')}</h1><p>${desc}</p></div></div>
 <figure class="board">
  <div class="diagram-paper"><svg viewBox="0 0 530 530" id="sandbox" tabindex="0" role="group" aria-label="${desc}" aria-describedby="keyboard-help"></svg></div>
  <figcaption class="status-line" aria-live="polite" id="status"></figcaption>
 </figure>
 <div class="panel">
  <div class="panel-header">
    <label for="chosen">${hex?t('Selected tile','选中六边形'):t('Selected square','选中方块')}</label>
    <select id="chosen">${state.tiles.map((q,i)=>`<option value="${i}">${t(hex?'Hexagon ':'Square ','第 ')}${i+1}${t('',' 块')}</option>`).join('')}</select>
    <div class="toolstrip">${glyphBtn('undo','undo',t('Undo last edit','撤销上一步'))}${glyphBtn('reset','reset',t('Reset packing and radius','还原构型与半径'))}</div>
  </div>
  <div class="play-tools">${field('tx',t('Center x','横坐标'),hex?-1.9:-2.4,hex?1.9:2.4,0)}${field('ty',t('Center y','纵坐标'),hex?-1.9:-2.4,hex?1.9:2.4,0)}${field('rot',t('Angle','旋转角度'),-180,180,0)}</div>
  <div class="wall-tools">${field('circle-size',t('Disk radius','圆盘半径'),1.85,2.65,ref)}
   <div class="wall-buttons">
     <button id="fit" class="pill">${t('Fit to corners','贴合最远顶点')}</button>
     <button id="opt" class="pill">${t('Optimal radius','最优半径')}</button>
     <button id="labels" class="pill" aria-pressed="true">${t('Tile numbers','编号')}</button>
   </div>
  </div>
  <div class="scoreboard">
    <div class="score-row"><span>${t('Farthest corner','最远顶点距离')}</span><strong id="required"></strong></div>
    <div class="score-row"><span>${t('Proven minimum','已证最小半径')}</span><strong>${num(n)}</strong></div>
    <div class="score-row"><span>${t('Overlapping pairs','内部重叠对数')}</span><strong id="pairs"></strong></div>
    <div class="score-row"><span>${t(hex?'Hexagons outside':'Squares outside','越界块数')}</span><strong id="outside"></strong></div>
  </div>
  <a href="${url('proof')}" class="article-link">${t('Why is this the minimum?','为什么这是最小半径？')}</a>
 </div></div>
 <div class="lab-notes"><details id="keyboard-help"><summary>${t('Controls and numerical limits','操作说明和数值精度')}</summary>
  <p>${t('Select a tile on the board or from the menu. With the board focused, use the arrow keys for steps of 0.01 and [ or ] for steps of 1°. Hold Shift for finer movement. Reset returns to the published example. Edits last until you reload this tab.','在画板上或菜单中选一块。画板获得焦点后，方向键每次移动 0.01，[ 和 ] 键每次旋转 1°。按住 Shift 可微调。还原键恢复公开示例。实验状态保留到当前标签页刷新为止。')}</p>
  <p>${t('The center of the disk stays fixed. “Fit to corners” sets its radius to the distance of the farthest vertex, even if two tiles overlap. If that distance is outside the display range, move the tiles closer to the center.','圆心保持不动。“贴合最远顶点”按最远的顶点距离调整半径，即使各块之间有重叠。若超出显示范围，可以先把最外面的一块移向圆心。')}</p>
  <p>${t('The overlap check projects each pair onto the edge normals of both tiles. Touching is allowed. A tolerance of 10⁻⁹ is used for separation and containment. This floating-point experiment cannot certify a new bound.','检查重叠时，取两块多边形，分别投影到两者各边的法线方向上。允许边界相接。分离和包含判断均使用 10⁻⁹ 容差。浮点实验不能认证新界。')}</p>
 </details></div>
</section>`;
const board=$('#sandbox'),sel=$('#chosen');
const f=(x,d)=>fmt(Math.abs(x)<1e-11?0:x,d);
const chosen=()=>state.tiles[state.i];
let gesture=null,showNumbers=experiment.showNumbers??true;
function remember(){
 state.history.push({tiles:copy(state.tiles),wall:state.wall,i:state.i});
 if(state.history.length>120)state.history.shift();
}
function keepInside(){
 const q=chosen(),m=hex?1.9:2.9-(Math.abs(Math.cos(q[2]))+Math.abs(Math.sin(q[2])))/2;
 for(let k=0;k<2;k++)q[k]=clamp(q[k],-m,m);
}
function update(){
 const {tiles,i,wall}=state,q=chosen(),result=inspect(tiles,wall);
 const g=space(wall,wall*s.k,s.x,s.y),infeasible=result.hits.length>0||result.outside.length>0;
 let drawing=defs+frame(g,true);
 const order=tiles.map((_,k)=>k).filter(k=>k!==i).concat([i]);
 for(const k of order){
   const p=tiles[k],moving=i===k,c=moving?'gold':result.bad.has(k)?'rose':['p','a','b'][k%3];
   drawing+=poly(corners(p).map(s.at),'tile free-tile fill-'+c+(result.outside.includes(k)?' out-of-bounds':'')+(moving?' picked':''),`data-move="${k}"`);
 }
 for(const [a,b] of result.hits)drawing+=poly(overlapRegion(tiles[a],tiles[b]).map(s.at),'no-hit',`fill="url(#clash)"`);
 drawing+=dot(s.x,s.y,g.rad,'rim-top');
 for(const k of result.outside){
   for(const c of corners(tiles[k]))if(Math.hypot(...c)>wall+Pack.EPS)drawing+=dot(...s.at(c),4.5,'warn-pin no-hit');
 }
 for(const k of order){
   const p=tiles[k],[x,y]=s.at(p);
   if(showNumbers||k===i)drawing+=txt(x,y+6,k+1,'piece-num');
 }
 const choices=hex?[1,2,0,3,4,5].map(i=>Hex.polar(i*Hex.L,1.14)):[[0,.76],[.76,0],[0,-.76],[-.76,0]];
 let tip=gesture?.kind==='turn'?gesture.tip:choices.find(v=>{
   const [x,y]=s.at(point(q,...v));return x>20&&x<510&&y>20&&y<510;
 })||[0,.76];
 const [x,y]=s.at(point(q,...tip)),tail=s.at(point(q,tip[0]*(hex?.76:.66),tip[1]*(hex?.76:.66)));
 drawing+=line(...tail,x,y,'rotation-bar no-hit')+dot(x,y,19,'handle-zone','data-turn="'+tip.join(',')+'"')+dot(x,y,9.5,'handle no-hit')+dot(x,y,3.2,'no-hit','fill="#fff"');
 board.innerHTML=drawing;
 const set=(id,v,d,suffix='')=>{const el=$('#'+id);el.value=v;$('#'+id+'-value').textContent=f(v,d)+suffix};
 set('tx',q[0],5);set('ty',q[1],5);set('rot',q[2]*180/PI,2,'°');set('circle-size',wall,8);
 sel.value=i;
 $('#pairs').textContent=result.hits.length;$('#outside').textContent=result.outside.length;
 $('#required').textContent=f(result.r,8);
 $('#pairs').classList.toggle('alert',result.hits.length>0);
 $('#outside').classList.toggle('alert',result.outside.length>0);
 const fit=$('#fit');fit.disabled=result.r<1.85||result.r>2.65;
 fit.title=fit.disabled?t('Corner distance is outside the radius range.','最远顶点超出半径调节范围。'):'';
 $('#labels').setAttribute('aria-pressed',showNumbers);
 $('#undo').disabled=!state.history.length;
 const st=$('#status'),reason=[];
 if(result.hits.length)reason.push(t(hex?'Hexagons overlap':'Squares overlap',hex?'六边形重叠':'方块重叠'));
 if(result.outside.length)reason.push(t('Outside the disk',hex?'有六边形越界':'有方块越界'));
 st.className='status-line '+(infeasible?'alert':'accepted');
 const message=infeasible?reason.join(' · '):t('Fits within numerical tolerance','在数值容差内可行');
 if(st.dataset.message!==message){st.innerHTML=icon(infeasible?'warn':'check')+message;st.dataset.message=message}
}
const asPoint=e=>project(s,screenPoint(board,e));
board.addEventListener('touchstart',e=>{if(e.cancelable&&e.touches.length===1)e.preventDefault()},{passive:false});
board.onpointerdown=e=>{
 if(e.button!==0||gesture)return;
 const from=asPoint(e),m=e.target.dataset.move,h=e.target.dataset.turn;
 if(h===undefined&&m===undefined)return;
 e.preventDefault();board.focus({preventScroll:true});
 if(m!==undefined)state.i=Number(m);
 const [x,y,a]=chosen();
 gesture={kind:h?'turn':'move',tip:h?.split(',').map(Number),id:e.pointerId,from,x,y,a,angle:Math.atan2(from[1]-y,from[0]-x),changed:false};
 board.setPointerCapture(e.pointerId);board.classList.add('grabbed');
 if(+sel.value!==state.i)requestAnimationFrame(()=>{if(board.isConnected)update()});
};
board.onpointermove=e=>{
 if(!gesture||e.pointerId!==gesture.id)return;
 const {kind,from,x,y,a,angle}=gesture,p=asPoint(e);
 if(!gesture.changed){
  if(Math.hypot(p[0]-from[0],p[1]-from[1])<1e-5)return;
  gesture.changed=true;remember();
 }
 if(kind==='turn'){
  const raw=a+Math.atan2(p[1]-y,p[0]-x)-angle;chosen()[2]=Math.atan2(Math.sin(raw),Math.cos(raw));
 }else{
  chosen()[0]=x+p[0]-from[0];chosen()[1]=y+p[1]-from[1];
 }
 keepInside();update();
};
function end(e){if(gesture&&e.pointerId===gesture.id){gesture=null;board.classList.remove('grabbed');update()}}
board.onpointerup=board.onlostpointercapture=board.onpointercancel=end;
board.onkeydown=e=>{
 if(gesture||e.ctrlKey||e.metaKey||e.altKey)return;
 const v=e.shiftKey?.001:.01,d=(e.shiftKey?.1:1)*PI/180;
 const move={ArrowLeft:[0,-v],ArrowRight:[0,v],ArrowUp:[1,v],ArrowDown:[1,-v],'[':[2,-d],']':[2,d]}[e.key];
 if(!move)return;
 e.preventDefault();if(!e.repeat)remember();
 const q=chosen();q[move[0]]+=move[1];
 if(move[0]===2)q[2]=Math.atan2(Math.sin(q[2]),Math.cos(q[2]));
 keepInside();update();
};
sel.onchange=()=>{state.i=+sel.value;update()};
for(const [id,k] of [['tx',0],['ty',1],['rot',2],['circle-size',3]]){
  const control=$('#'+id);
  let saved=false;
  control.oninput=()=>{
    if(!saved){remember();saved=true}
    if(k===3)state.wall=+control.value;
    else{chosen()[k]=+control.value*(k===2?PI/180:1);keepInside()}
    update();
  };
  control.onchange=control.onblur=()=>{saved=false};
}
$('#undo').onclick=()=>{const last=state.history.pop();if(last)Object.assign(state,last);update()};
$('#reset').onclick=()=>{remember();state.i=selected;state.tiles=original(n);state.wall=ref;update()};
$('#fit').onclick=()=>{remember();state.wall=geometry.size(state.tiles);update()};
$('#opt').onclick=()=>{remember();state.wall=ref;update()};
$('#labels').onclick=()=>{showNumbers=!showNumbers;experiment.showNumbers=showNumbers;update()};
update();
}
