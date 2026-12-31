'use strict';
function StoryPage(ui,{n,zh}){
const {$,all,main,glyphBtn,liveIcon,t,icon,link,paperRoot,nine,vlt,num,radius,counts,choices,url,on,clean}=ui;
const {radii,original,limit,slide,motion,movers,clamp}=Pack;
const {mini,space,hero,screenPoint,project}=Ink;
const names={10:t('Ten squares','十块正方形'),11:t('Eleven squares','十一块正方形'),12:t('Twelve squares','十二块正方形')};
const lead={
  10:t('How small can a circle be and still hold ten unit squares? At the minimum, six of them can still slide.', '把十块单位正方形装进一个圆，半径最小是多少？即使把半径缩到极限，仍有六块可以滑动。'),
  11:t('How small can a circle be and still hold eleven unit squares? Even at the limit, one square can still slide.', '把十一块单位正方形装进一个圆，半径最小是多少？即使把半径缩到极限，仍有一块可以滑动。'),
  12:t('How small can a circle be and still hold twelve unit squares? At the minimum, every square is locked in place.', '把十二块单位正方形装进一个圆，半径最小是多少？半径缩到极限时，每一块都被牢牢固定。')
};
const free=movers(n);
const instructions=n===12?t('Every square is fixed. Toggle the boundary contacts below.','每块都已固定。可用下方按钮切换触壁点。'):t('Drag any gold square or use the arrow keys. Press Tab on the diagram to select another sliding square.','拖动金色正方形或按方向键移动，按 Tab 切换可滑动的方块。');
const descriptors={
  10:[t('Six sliders','六块可滑'),t('Four corner squares stay put. The middle row shares a little extra room.','四个角固定不动，中间一排的四块分用一段余量。')],
  11:[t('One slider','一块可滑'),t('Four tilted squares help pin down a frame. A single square can move by 0.0782 units.','四块斜放的正方形帮助锁定骨架，只留下一块能滑动约 0.0782 个单位。')],
  12:[t('A rigid cross','刚性十字'),t('Two different ways of measuring coverage force a single arrangement.','用两种测度分别计算覆盖量，等号条件只允许一种摆法。')]
};
const sub=t('Read the story','读构型故事');
const underline=`<svg class="underline" viewBox="0 0 250 15" preserveAspectRatio="none" aria-hidden="true"><path d="M3 12 Q96 -1 240 8 Q254 11 241 12 Q110 5 4 15Z"/></svg>`;
const heading=t(`Squares in<br><em>a Circle${underline}</em>`,`圆内装下<br><em>正方形${underline}</em>`);
const opt=t('Smallest possible radius','最小半径');
const initS=space(radii[n],228,330,278);
main.innerHTML=`
 <section class="hero wrap">
  <div class="intro">
    <div class="kicker">${t('Interactive geometry','交互几何图解')}</div>
    <h1>${heading}</h1>
    <p class="lead" aria-live="polite">${lead[n]}</p>
    ${counts('story',n)}
    <div class="start"><a href="${ui.article(n,'discovery')}" class="button primary">${icon('book',20)}${sub}</a>
      <a href="${url('play')}" class="button quiet">${icon('drag',19)}${t('Playground','自由实验')}</a></div>
  </div>
  <figure class="drawing" aria-label="${names[n]}">
   <div class="sheet">
    <svg id="packing" viewBox="0 0 660 558" role="group" aria-label="${names[n]}. ${instructions}"></svg>
   </div>
   <figcaption class="metrics">
    <div title="${opt}" aria-label="${opt} ${num(n)}">${radius(n)} <span class="approx">${DiskMath.inline('\\approx')}</span> <span id="value">${num(n)}</span></div>
    <div class="metric-actions">${free.length?glyphBtn('animate','play',t('Play motion','播放滑动')):glyphBtn('contacts','eye',t('Show or hide contact points','切换触壁点'))}
      ${glyphBtn('restore','reset',t('Reset figure','还原图形'))}
      ${glyphBtn('enlarge','expand',t('Expand diagram','放大图形'))}</div>
   </figcaption>
   <p id="motion-alt" class="motion-value" aria-live="polite"></p>
  </figure>
 </section>
 <section class="compare ruled"><div class="wrap">
   <div class="section-title"><h2>${t('What can still move?','哪些方块还能动？')}</h2>
     <div class="legend"><span><i class="sw blue"></i>${t('Fixed','固定')}</span><span><i class="sw honey"></i>${t('Movable','可滑动')}</span></div></div>
   <p class="measure">${t('Each square has side length one. Squares may turn and touch, but their interiors cannot overlap. Keep the whole figure in the same orientation and look for motion at the smallest radius.','每个正方形边长为一。允许旋转和边界接触，内部不能重叠。把整个图形的朝向固定下来，看看哪些方块在最小半径下仍有活动余地。')}</p>
   <div class="compare-list">${choices.map(j=>`<a class="case" href="${url('proof',j)}"><div class="case-plot">${mini(j)}</div><div><span class="case-label">${names[j]}</span><h3>${descriptors[j][0]}</h3></div><p>${descriptors[j][1]}</p></a>`).join('')}</div>
   <p class="aside">${t('The diagrams let you move within a proven family of solutions. To try a different arrangement, open the','上图只演示已证明的最优解族。想尝试其他摆法，可以进入')} <a href="${url('play')}">${t('free playground','自由实验')}</a>${t('.','。')}</p>
 </div></section>
 <section class="history wrap"><div class="section-title"><h2>${t('Before ten squares','从一块到九块')}</h2></div>
  <p class="measure">${t('Choose a smaller packing to see its radius and the idea behind the proof. Each circle is drawn at the same size, so the unit squares appear to shrink.','点选下方构型，查看相应半径和证明思路。每个圆都单独缩放到同一大小，因此单位正方形看起来会越来越小。')}</p>
  <div class="past" role="group" aria-label="${t('Earlier results','早期结果')}">${Array.from({length:9},(_,i)=>`<button data-earlier="${i+1}" aria-pressed="${i===8}">${mini(i+1,'earlier',false)}<span>${i+1}</span></button>`).join('')}</div>
  <div class="exhibit" id="earlier-panel" aria-live="polite"></div>
  <details class="dates"><summary>${t('Who found the arrangements?','这些构型是谁找到的？')}</summary>
    <p>${t('Erich Friedman recorded the arrangements for ten and twelve in 1997. Milan Kovacic found the eleven-square layout in 2006. Finding the coordinates gives a radius that works. Proving that no smaller disk works takes a separate argument.','Erich Friedman 在 1997 年记录了十块和十二块的构型，Milan Kovacic 在 2006 年找到了十一块的摆法。找到坐标说明某个半径够用，排除所有更小的半径还要另作证明。')}</p>
    <p>${t('In 2026, The-Anh Vu-Le published Lean proofs through eight squares. Roy Sadaka and Astra published the nine-square proof in December. The Kiaelen project then released proofs for ten, eleven and twelve.','2026 年，The-Anh Vu-Le 发表了从一到八块的 Lean 证明。12 月 Roy Sadaka 与 Astra 发表了九块的证明。随后 Kiaelen 项目公开了十、十一和十二块的证明。')} ${link(paperRoot+'guide/'+t('README','zh')+'.md',t('History and sources','历史与来源'))}</p>
  </details>
 </section>`;
const fact=[
 ["\\frac{1}{\\sqrt2}",'one',t('Opposite vertices are $\\sqrt{2}$ apart. A circle that holds them needs a diameter at least that long.','一对对角顶点相距 $\\sqrt{2}$，圆的直径至少要这么长。')],
 ["\\frac{\\sqrt5}2",'two',t('The two centers must be at least a unit apart. At equality the squares make a two-by-one rectangle.','两块的中心至少相距一个单位。取到最优值时，两块拼成长二宽一的矩形。')],
 ["\\frac{5\\sqrt{17}}{16}",'three',t('The contacts force a $T$. The proof separately handles a square that contains the disk center.','接触关系迫使三块拼成 $T$ 字。证明单独处理了某块含有圆心的情形。')],
 ["\\sqrt{2}",'four',t('Each square must cover at least a quarter of a smaller circle. Four quarters leave no slack.','在一条更小的测试圆上，每块至少占四分之一圈。四个四分之一用尽了全部角度。')],
 ["\\frac{\\sqrt{10}}2",'five',t('Five off-center squares would need too much angle. A central square leaves room for four neighbors.','五块若全偏离中心，会用去过多的角度。一块居中，给四个邻居留出了位置。')],
 ['1.688543…','six',t('A $45^\\circ$ tilt saves space. A weighted sum of contact constraints explains why that tilt is forced.','斜放一块可以节约空间。对接触约束加权求和，就能解释为什么倾角必须为 $45^\\circ$。')],
 ["\\frac{\\sqrt{13}}2",'seven',t('Six directions fix the outer order. Three heights may still change, subject to spacing.','六个方向确定外围的次序。满足间距条件时，中间三块的高度仍可变化。')],
 ['1.978771…','eight',t('Five squares fix a frame. A stationary system gives the critical radius, and a global argument rules out other layouts.','五块锁定骨架。驻点方程给出临界半径，全局论证排除更小的摆法。')],
 ["\\frac{\\sqrt{1105}}{16}",'nine',t('Any smaller disk would force one of a short list of cyclic orders. Each order runs out of angular space.','更小的圆盘只允许少数几种环绕次序。逐一检查时，每种次序需要的角度都超过一圈。')]
];
function earlier(j){
  const [r,name,desc]=fact[j-1],other=[6,8].includes(j);
  const result=j===9?nine:vlt+'proof/'+String(j+3).padStart(2,'0')+'-'+name+'.md';
  all('[data-earlier]').forEach(b=>b.setAttribute('aria-pressed',+b.dataset.earlier===j));
  $('#earlier-panel').innerHTML=`<div class="history-r">${DiskMath.block('R_{'+j+'}'+(other?'\\approx '+Pack.radii[j].toFixed(6):'='+r))}</div><p>${desc}</p><div>${link(result,j===9?t('The nine-square site','九块的互动网站'):t('Read the proof','阅读证明'))}</div>`;
  DiskMath.update($('#earlier-panel'));
}
earlier(9);
all('[data-earlier]').forEach(b=>b.onclick=()=>earlier(+b.dataset.earlier));
const canvas=$('#packing'),drawing=$('.drawing'),s=initS;
let active=null,tiles=original(n),manual=null,running=false,frameId,last=0,phase=0,shown=true,first=0;
const keyName=i=>t('Square '+(i+1)+'. Use arrow keys to slide.','第 '+(i+1)+' 块，方向键滑动。');
function build(){
  canvas.innerHTML=hero(tiles,s,zh);
  for(const i of free){
    const g=$('[data-id="'+i+'"]',canvas);
    g.setAttribute('tabindex','0');g.setAttribute('role','slider');g.setAttribute('aria-label',keyName(i));
    const [axis]=limit(tiles,i);
    g.setAttribute('aria-orientation',axis===0?'horizontal':'vertical');
    g.addEventListener('touchstart',e=>{if(e.cancelable&&e.touches.length===1)e.preventDefault()},{passive:false});
    g.onpointerdown=e=>{
      if(e.button!==0||manual!==null)return;
      e.preventDefault();stop();
      const pos=project(s,screenPoint(canvas,e));
      active=i;manual={id:e.pointerId,i,axis,offset:pos[axis]-tiles[i][axis]};showPosition();
      canvas.setPointerCapture(e.pointerId);g.classList.add('dragging');g.focus({preventScroll:true});
    };
    g.onkeydown=e=>{
      const [a,l,h]=limit(tiles,i);
      let delta=({ArrowDown:-1,ArrowLeft:-1,ArrowUp:1,ArrowRight:1})[e.key];
      if(!delta&&!['Home','End'].includes(e.key))return;
      e.preventDefault();stop();active=i;slide(tiles,i,e.key==='Home'?l:e.key==='End'?h:tiles[i][a]+delta*(e.shiftKey?.001:.01));draw();
    };
  }
  draw();
}
function showPosition(){
 const label=$('#motion-alt');
 if(active===null){label.textContent='';return}
 const [axis,lo,hi]=limit(tiles,active),v=tiles[active][axis];
 const stopAt=v<=lo+1e-9||v>=hi-1e-9;
 const caption=(axis?'y':'x')+' = '+ui.fmt(v,5)+'　'+t('Travel','行程')+' '+ui.fmt(hi-lo,5)+(stopAt?' · '+t('at limit','已到端点'):'');
 if(label.textContent!==caption)label.textContent=caption;
}
function draw(){
  showPosition();
  for(const i of free){
    const g=$('[data-id="'+i+'"]',canvas),[a,l,h]=limit(tiles,i);
    g.innerHTML=Ink.heroTile(n,s,tiles[i],i);
    g.setAttribute('aria-valuemin',l.toFixed(5));g.setAttribute('aria-valuemax',h.toFixed(5));g.setAttribute('aria-valuenow',tiles[i][a].toFixed(5));
  }
  if(free.length){
    $('#callout').innerHTML=Ink.callout(s,tiles[n===11?6:5],n===11?93:99,n===11?460:481,zh);
    if(n===10){
      const points=all('.contact',canvas);
      const wall=Pack.inspect(tiles).wall;
      if(wall.length!==points.length){
        points.forEach(p=>p.remove());
        canvas.insertAdjacentHTML('beforeend',wall.map(([,p])=>Ink.dot(...s.at(p),4.4,'contact')).join(''));
      }else wall.forEach(([,p],i)=>{const [x,y]=s.at(p);points[i].setAttribute('cx',x);points[i].setAttribute('cy',y)});
    }
  }
}
canvas.onpointermove=e=>{
  if(!manual||e.pointerId!==manual.id)return;
  const p=project(s,screenPoint(canvas,e));
  slide(tiles,manual.i,p[manual.axis]-manual.offset);draw();
};
function end(e){if(e.pointerId===manual?.id){manual=null;$('.dragging',canvas)?.classList.remove('dragging')}}
canvas.onpointerup=canvas.onlostpointercapture=canvas.onpointercancel=end;
function stop(){
  running=false;cancelAnimationFrame(frameId);
  if(free.length)liveIcon($('#animate'),'play',t('Play motion','播放滑动'));
}
function tick(time){
  if(!running)return;
  if(!first)first=last=time;
  phase+=Math.min(60,time-last)*.00165;last=time;
  const ease=clamp((time-first)/420,0,1),target=motion(n,phase);
  for(let i of free){const a=limit(tiles,i)[0];tiles[i][a]+=(target[i][a]-tiles[i][a])*ease}
  draw();frameId=requestAnimationFrame(tick);
}
if(free.length)$('#animate').onclick=()=>{
  if(running)return stop();
  active=null;running=true;first=0;liveIcon($('#animate'),'pause',t('Pause motion','暂停滑动'));frameId=requestAnimationFrame(tick);
};
else $('#contacts').onclick=()=>{
  shown=!shown;canvas.classList.toggle('hidden-points',!shown);$('#contacts').setAttribute('aria-pressed',shown);
};
$('#restore').onclick=()=>{
  stop();phase=0;active=null;manual=null;tiles=original(n);shown=true;canvas.classList.remove('hidden-points');$('#contacts')?.setAttribute('aria-pressed','true');build();
};
function expand(v){
  drawing.classList.toggle('expanded',v);
  document.body.classList.toggle('expanded-view',v);
  for(const el of [$('#mast'),$('.intro'),$('.compare'),$('.history'),$('#foot'),$('#essay'),$('.more-shapes')])if(el)el.inert=v;
  liveIcon($('#enlarge'),v?'shrink':'expand',v?t('Close enlarged diagram','关闭大图'):t('Expand diagram','放大图形'));
  $('#enlarge').setAttribute('aria-expanded',v);
}
$('#enlarge').onclick=()=>expand(!drawing.classList.contains('expanded'));
on(document,'keydown',e=>{if(e.key==='Escape'&&drawing.classList.contains('expanded')){expand(false);$('#enlarge').focus()}});
on(document,'visibilitychange',()=>{if(document.hidden)stop()});
clean(()=>{stop();if(drawing.classList.contains('expanded'))expand(false)});
build();
}
