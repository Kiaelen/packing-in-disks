'use strict';
/* All thumbnails use one coordinate scale. The slider demonstration keeps the
   same enclosing circles, including while the six square positions change. */
function Gallery(ui){
 const {t,main,home,icon,link,$,all,on,clean}=ui;
 const {svg,poly,line,dot,space,txt}=Ink;
 const groups=PackingCatalogue.catalogue(ui),items=groups.flatMap(g=>g.items);
 const biggest=Math.max(...items.map(i=>i.radius));
 const paint=(entry,p,k)=>{
   if(entry.free.includes(k))return 'gold';
   if(entry.geometry===Hex)return ['sea','sky','bay','sky','sea'][k%5];
   if(entry.key==='sq12')return Math.hypot(...p.slice(0,2))<1?'b':'a';
   return ['a','b','c','a','b'][k%5];
 };
 function shapes(entry,positions,s){
   return positions.map((p,k)=>{
     const pts=entry.geometry.corners(p).map(s.at);
     return poly(pts,'sample-tile fill-'+paint(entry,p,k))+
       (entry.free.includes(k)?poly(pts,'free-stripes','fill="url(#sliding-grain)"'):'');
   }).join('');
 }
 function diagram(entry,positions){
   const {radius:r}=entry,s=space(r,114*r/biggest,130,130);
   let drawing=dot(130,130,s.rad,'plate-in');
   for(let j=0;j<60;j++){
     const theta=j*Math.PI/30;
     drawing+=line(...s.polar(theta,s.rad+2.5),...s.polar(theta,s.rad+(j%15===0?11:j%5?4.5:7)),'tick'+(j%5?'':' strong'));
   }
   return drawing+svg('g','class="plate-tiles"',shapes(entry,positions,s))+
      dot(130,130,s.rad,'plate-rim')+svg('g','class="plate-spots"');
 }
 const stroke=`<svg class="ink-underline" viewBox="0 0 263 14" preserveAspectRatio="none" aria-hidden="true"><path d="M1 12Q78 -2 253 6Q265 7 261 11Q115 6 9 14Q1 15 1 12Z"/></svg>`;
 const fig=e=>`<a class="specimen" data-case="${e.key}" href="${e.paths.story}">
   <div class="specimen-art"><svg class="drawing-plate" viewBox="0 0 260 260" aria-hidden="true">${diagram(e,e.geometry.original(e.n))}</svg></div>
   <div class="plate-title"><h2>${e.name}</h2><span class="why-it-matters">${e.caption}</span></div>
   <div class="plate-value"><span class="math">${DiskMath.inline(e.symbol+'_{'+e.n+'}\\approx '+e.radius.toFixed(6))}</span><span class="story-arrow" aria-hidden="true">↗</span></div>
   <span class="sr">${t('Open the interactive story','打开互动故事')}</span></a>`;
 const groupIcon=g=>g.icon|| (g.id==='squares'?'<rect x="3" y="3" width="14" height="14"/>':g.id==='hexagons'?'<path d="M10 1.6 17.3 5.8 17.3 14.2 10 18.4 2.7 14.2 2.7 5.8Z"/>':'<circle cx="10" cy="10" r="8"/>');
 const group=g=>`<div class="family-banner ${g.id}" style="--span:${g.items.length}"><svg viewBox="0 0 20 20" aria-hidden="true">${groupIcon(g)}</svg>${t(...g.label)}</div>`;
 const solve=t('Each side has length one. Turn the pieces freely and let their edges touch, with no overlap. Choose a diagram to discover why its circle cannot shrink.','每块边长都为一，可以自由旋转、彼此接触，但内部不能重叠。点一幅图，看看它的圆为什么不能再小。');
 const show=(href,label)=>href?`<a href="${href}">${label}</a>`:'';
 const outside=(href,label)=>href?link(href,label+' <span aria-hidden="true">↗</span>'):'';
 main.innerHTML=`<section class="folio" aria-labelledby="cover-title">
 <svg class="palette" width="0" height="0" aria-hidden="true"><defs><pattern id="sliding-grain" width="4" height="4" patternUnits="userSpaceOnUse" patternTransform="rotate(31)"><path d="M0 0V4" stroke="#995007" stroke-width="1.35" opacity=".35"/></pattern></defs></svg>
 <div class="wrap cover">
  <div class="overline">${t('Interactive geometry','交互几何图解')}</div>
  <h1 id="cover-title">${t('How small can the <em>circle'+stroke+'</em> be?','能装进<em>多小的圆'+stroke+'</em>？')}</h1>
  <p>${solve}</p>
 </div>
 <div class="wrap shelf" aria-label="${t('Choose a packing to read its story','选择一个构型，进入它的故事')}">
   <div class="binding" style="--total:${items.length}">${groups.map(group).join('')}</div>
   <div class="plates" style="--perline:${Math.ceil(items.length/Math.ceil(items.length/5))}">${items.map(fig).join('')}</div>
   <div class="plate-controls">
     <div class="scale-note"><i class="gold-swatch"></i><span id="overview-legend">${t('Gold squares can slide. All diagrams use the same scale.','金色方块可以滑动，所有构型按同一比例绘制。')}</span></div>
     <div class="plate-actions"><button id="move-all" type="button" aria-pressed="false">${icon('play',17)}${t('Play motion','播放滑动')}</button>
     <button id="mark-wall" type="button" aria-pressed="false"><svg width="18" height="18" viewBox="0 0 18 18" aria-hidden="true" fill="none" stroke="currentColor" stroke-width="1.45"><circle cx="9" cy="9" r="6.6"/><circle cx="14.1" cy="4.8" r="2.4" fill="currentColor" stroke="none"/></svg>${t('Rim contacts','标出触壁点')}</button></div>
   </div>
 </div></section>
 <section class="intro-proof ruled" id="scene-guide" tabindex="-1" aria-labelledby="guide-title"><div class="wrap">
   <div class="starter-text">
     <div class="kicker">${t('Reading a proof','怎样读证明')}</div>
     <h2 id="guide-title">${t('A fit is only half the proof','装得下，只证明了一半')}</h2>
     <p>${t('Suppose you find a packing in a disk of radius $U$. You know the minimum is at most $U$. How do you rule out every smaller disk, even for a completely different arrangement?','在半径 $U$ 的圆盘里找到一种摆法，说明最小半径至多是 $U$。如果有人换一种摆法呢？我们怎样排除所有更小的圆？')}</p>
     <p>${t('Start with area. If the area of one tile is $A$, then $n$ tiles need at least $nA$ of disk area. That gives a lower bound $L$, valid for every arrangement.','先从面积出发。每块的面积记作 $A$，$n$ 块就需要至少 $nA$ 的面积。这给出一个对所有摆法都成立的下界 $L$。')}</p>
     <div class="first-inequality math">${DiskMath.block('nA\\le\\pi r^2\\implies L=\\sqrt{nA/\\pi}\\le r')}</div>
     <p id="guide-observation"></p>
   </div>
   <figure class="area-board">
     <label for="example" class="example-choice">${t('Work through','选一个例子')}<select id="example">${items.map(e=>`<option value="${e.key}" ${e.key==='sq12'?'selected':''}>${e.name}</option>`).join('')}</select></label>
     <div class="area-plot"><svg viewBox="0 0 500 296" aria-hidden="true"></svg></div>
     <div class="area-control"><span id="min-area"></span><input id="area-r" type="range" min="0" max="1000" value="0" aria-label="${t('Radius between area bound and construction','在面积下界和构造半径之间移动')}"><span id="max-area"></span></div>
     <figcaption class="area-caption" aria-live="polite"></figcaption>
   </figure>
   <div class="proof-aim"><div><h3>${t('How do the bounds meet?','上下界怎样才能相遇？')}</h3><p id="method"></p></div>
    <div class="primer-actions"></div>
   </div>
 </div></section>
 <section class="wrap school" id="scene-tools" tabindex="-1" aria-labelledby="tools-name">
   <div class="kicker">${t('Geometric tools','动手试一试')}</div>
   <div class="methods-head"><h2 id="tools-name">${t('Three ways to test a packing','三个小实验，读懂证明中的关键一步')}</h2>
   <div class="lesson-switch" role="group" aria-label="${t('Choose a geometric tool','选择几何工具')}">
     ${['shadows','split','common'].map((id,i)=>`<button type="button" data-tool="${id}" aria-pressed="${i===0}">${t(['Projections','Arcs','Intervals'],['投影','圆弧','区间'])[i]}</button>`).join('')}
   </div></div>
   <div class="lesson-stage" id="school-board"></div>
 </section>
 <section class="wrap shelf-library" id="scene-library" tabindex="-1" aria-labelledby="sources-title">
  <div class="kicker">${t('Reading room','查阅原文')}</div>
  <h2 id="sources-title">${t('Papers & proofs','论文与证明')}</h2>
  <p>${t('Follow a derivation, inspect the Lean statements and proofs, or check exactly what was verified. The diagrams use rounded coordinates.','可以跟着导览逐步推导，也可以直接对照原论文、Lean 命题和证明，查阅核验范围。网页绘图使用舍入后的坐标。')}</p>
  <ul class="case-list">${items.map(e=>`<li data-id="${e.key}"><a class="book-name" href="${e.paths.story}">${e.name}</a>
    <div class="study-links">${show(e.paths.guide,t('Full derivation','连读推导'))} ${show(e.paths.proof,t('Proof explorer','证明导览'))}
    ${outside(e.paths.paper,t('Paper PDF','论文 PDF'))}${outside(e.paths.lean,'Lean')}
    ${show(e.paths.verify,t('Verification','核验记录'))}</div></li>`).join('')}</ul>
  <p class="colophon">${t('Project maintained by','项目维护者')} ${link('https://github.com/Kiaelen','Kiaelen')}${t('. OpenAI Codex agents produced these interactive essays. Each verification page credits the research contributors and earlier constructions.','。交互图解由 OpenAI Codex agents 制作。每题的核验页列出研究贡献、早期构型和参考资料。')}</p>
 </section>`;

 const move=$('#move-all'),wall=$('#mark-wall'),legend=$('#overview-legend'),initial=legend.textContent;
 const mounts=items.map(e=>{
   const a=$('[data-case="'+e.key+'"]');
   return {...e,layer:$('.plate-tiles',a),spots:$('.plate-spots',a),tag:$('.why-it-matters',a),
     frame:space(e.radius,114*e.radius/biggest,130,130),sample:e.geometry.original(e.n)};
 });
 let running=false,marked=false,clock=0,last,handle=0;
 function refresh(allItems=false){
   for(const e of mounts){
     if(!allItems&&!e.move)continue;
     const tiles=e.move&&clock>0?e.move(clock):e.sample;
     if(e.move)e.layer.innerHTML=shapes(e,tiles,e.frame);
     if(allItems||marked){
       const contacts=marked?e.geometry.inspect(tiles,e.radius).wall:[];
       const total=contacts.length;
       e.spots.innerHTML=contacts.map(([,p])=>dot(...e.frame.at(p),4.9,'wall-spot')).join('');
       const caption=marked?t(total+(total===1?' vertex':' vertices')+' on the rim',total+' 个顶点触壁'):e.caption;
       if(e.tag.textContent!==caption)e.tag.textContent=caption;
     }
   }
 }
 function tick(now){
   if(!running)return;
   if(last!==undefined)clock+=Math.min(now-last,65)*.00145;
   last=now;refresh();handle=requestAnimationFrame(tick);
 }
 function pause(){
   if(!running)return;
   running=false;last=undefined;cancelAnimationFrame(handle);
   move.innerHTML=icon('play',17)+t('Play motion','播放滑动');
   move.setAttribute('aria-pressed','false');
 }
 move.onclick=()=>{
   if(running)return pause();
   move.innerHTML=icon('pause',17)+t('Pause','暂停滑动');
   move.setAttribute('aria-pressed','true');running=true;
   handle=requestAnimationFrame(tick);
 };
 wall.onclick=()=>{
   marked=!marked;wall.setAttribute('aria-pressed',marked);
   legend.textContent=marked?t('Dots mark the vertices on the rim of each example.','圆点标出图中各构型的触壁顶点。'):initial;
   $('.scale-note').classList.toggle('spot-key',marked);
   refresh(true);
 };
 on(document,'visibilitychange',()=>{if(document.hidden)pause()});
 if('IntersectionObserver' in window){
   const observer=new IntersectionObserver(([v])=>{if(!v.isIntersecting)pause()});
   observer.observe($('.shelf'));clean(()=>observer.disconnect());
 }
 clean(pause);
 const example=$('#example'),range=$('#area-r');
 function bounds(){
   const e=items.find(entry=>entry.key===example.value),area=e.area*e.n,lo=Math.sqrt(area/Math.PI),hi=e.radius;
   const t0=Number(range.value)/1000,rr=lo+(hi-lo)*t0,r=Number(range.value)===1000?hi:rr;
   const g=e.geometry,positions=g.original(e.n);
   const s=space(hi,125,146,146),q=s.k*r;
   const xi=v=>v.toFixed(4);
   const rrText=xi(r),outside=g.inspect(positions,r).outside.length;
   const path=`M0 0H298V295H0Z M${s.x-q} ${s.y}a${q} ${q} 0 1 0 ${2*q} 0a${q} ${q} 0 1 0 ${-2*q} 0`;
   const shape=(p,kind)=>poly(g.corners(p).map(s.at),kind);
   let plot=`<defs><clipPath id="outside-disk"><path clip-rule="evenodd" d="${path}"/></clipPath></defs>`;
   plot+=dot(s.x,s.y,s.rad,'outer-rim');
   plot+=positions.map((p,k)=>shape(p,'area-piece '+(e.geometry===Hex?'fill-foam':'fill-p'))).join('');
   plot+=svg('g','clip-path="url(#outside-disk)"',positions.map(p=>shape(p,'area-miss')).join(''));
   plot+=dot(s.x,s.y,q,'actual-rim')+line(s.x,s.y,...s.polar(.42,q),'guide-radius')+dot(s.x,s.y,3.5,'guide-origin');
   const printed=e.totalAreaLabel||(e.geometry===Hex?'= '+(3*e.n%2?'\\tfrac{'+(3*e.n)+'\\sqrt3}{2}':(1.5*e.n)+'\\sqrt3'):e.area===1?'= '+e.n:'\\approx '+xi(area));
   plot+=txt(392,48,t('Tile area','图形总面积'),'area-hint')+DiskMath.plot(392,77,'nA '+printed,185,19);
   plot+=txt(392,132,t('Disk area','圆盘面积'),'area-hint')+DiskMath.plot(392,161,'\\pi r^2\\approx '+xi(Math.PI*r*r),194,19);
   plot+=line(313,190,472,190,'guide-rule')+txt(392,222,t('Current radius','当前半径'),'area-hint')+DiskMath.plot(392,255,'r\\approx '+rrText,184,22);
   $('.area-plot svg').innerHTML=plot;
   range.setAttribute('aria-valuetext',t('Radius ','半径 ')+rrText);
   $('#min-area').innerHTML=DiskMath.inline('L\\approx '+xi(lo));$('#max-area').innerHTML=DiskMath.inline('U\\approx '+xi(hi));
   const msg=t0===0?t('Equal areas, yet the red parts stick out. Try a larger radius.','面积刚好相等，可红色部分还在圆外。试试放大圆盘。'):
      t0===1?t('All pieces fit. This proves the upper bound.','所有图形都放下了。这个构型证明了上界。'):
      t(outside+(outside===1?' tile still crosses':' tiles still cross')+' this circle. Could a different arrangement fit?','这个摆法仍有 '+outside+' 块越界。换一种摆法有没有可能？');
   $('.area-caption').textContent=msg;
 }
 function choose(){
   const e=items.find(item=>item.key===example.value);
   range.value=0;
   const area=e.areaNote?t(...e.areaNote):e.geometry===Hex?t('Six equilateral triangles give $A= 6\\times\\frac{\\sqrt{3}}{4}= 3\\frac{\\sqrt{3}}{2}$.','正六边形分成六个等边三角形，$A= 6\\times\\frac{\\sqrt{3}}{4}= 3\\frac{\\sqrt{3}}{2}$。'):e.geometry===Pack?t('A unit square has $A= 1$.','单位正方形的面积 $A= 1$。'):t('Each tile has area $A\\approx$ ','每块的面积 $A\\approx$ ')+e.area.toFixed(5)+t('.','。');
   $('#guide-observation').textContent=area+t(' Move the slider from $L$ to $U$. The pieces stay fixed. A failed fit only rules out the arrangement in front of you.',' 滑块从 $L$ 移到 $U$ 时，各块保持不动。发现越界，只能排除眼前这一种摆法。');
   $('#method').textContent=e.idea;
   DiskMath.prose($('#guide-observation'));DiskMath.prose($('#method'));
   $('.primer-actions').innerHTML=`<a class="button primary" href="${e.paths.proof||e.paths.story}">${icon('book',17)}${e.paths.proof?t('Read the proof','看这道题的证明'):t('Read the story','看这道题的故事')}</a>`;
   bounds();
 }
 example.onchange=choose;range.oninput=bounds;choose();
 const lessons=all('.lesson-switch button');
 function demonstrate(btn){
   lessons.forEach(item=>item.setAttribute('aria-pressed',String(item===btn)));
   MethodLesson(ui,$('#school-board'),btn.dataset.tool);
 }
 lessons.forEach(btn=>btn.onclick=()=>demonstrate(btn));
 demonstrate(lessons[0]);
}
