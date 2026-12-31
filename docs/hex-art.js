'use strict';
/* Draw the same regular hexagons in the essay, the proof and the small previews. */
const HexArt=(()=>{
 const {corners,original,radii,inspect,PI,TAU,rotate,h,point}=Hex;
 const {poly,dot,line,txt,space,frame,svg,path}=Ink;
 const colors=['sea','sky','bay','sky','sea'];
 function pack(tiles,s,scheme,grain=false){
   return tiles.map((p,i)=>{
     const c=scheme?scheme(i,p):colors[i%5],ps=corners(p).map(s.at);
     return poly(ps,'tile hex-tile fill-'+c)+(grain?poly(ps,'grain','fill="url(#screen)"'):'');
   }).join('');
 }
 function outline(tiles,s){
   return inspect(tiles,s.r).wall.map(([,v])=>dot(...s.at(v),4.5,'hex-point')).join('');
 }
 function mini(n){
   const s=space(radii[n],46,50,50),tiles=original(n);
   let pic=dot(50,50,46,'mini-wall')+pack(tiles,s);
   if(n===5)pic+=poly(tiles.map(q=>s.at(point(q,-h,-.5))),'tiny-center');
   return svg('svg','viewBox="0 0 100 100" class="mini hex-mini" aria-hidden="true"',pic);
 }
 function scene(n,s,a,details){
   const tiles=original(n).map(p=>rotate(p,a)),centers=tiles.map(s.at);
   const {x,y,rad}=s;
   let pic=frame(s,true)+pack(tiles,s,null,true);
   if(n===5)pic+=poly(tiles.map(q=>s.at(point(q,-h,-.5))),'pentagon-window');
   if(details){
     pic+=poly(centers,'polygon-guide');
     for(const [i,q] of tiles.entries()){
       const face=n===5||i%2===0;
       const dx=q[0],dy=q[1];
       const order=corners(q).sort((p,v)=>dx*(v[0]-p[0])+dy*(v[1]-p[1]));
       if(face)pic+=line(...s.at(order[0]),...s.at(order[1]),'face-highlight');
       else pic+=dot(...s.at(order[0]),7,'vertex-highlight');
       pic+=dot(...centers[i],4.4,'center-pin');
     }
   }
   pic+=dot(x,y,rad,'rim-top')+outline(tiles,s);
   const p=s.at(n===4?point(tiles[0],h,.5):point(tiles[1],h,-.5));
   const theta=Math.atan2(y-p[1],p[0]-x);
   let [u,v]=s.polar(theta,rad*.64);
   pic+=line(x,y,...p,'radius-base')+line(x,y,...p,'radius-dash')+dot(x,y,5,'origin')+dot(...p,4.5,'hex-point');
   pic+=txt(u+13*Math.sin(theta),v-13*Math.cos(theta),`H<tspan baseline-shift="sub" font-size="14">${n}</tspan>`,'varmark');
   return pic;
 }
 const pull=zh=>svg('g','class="no-hit turn-hint"',path('M72 396 Q91 450 144 471 M128 471 L144 471 L139 456','scribble')+txt(92,499,zh?'转一转':'Spin it','hand','transform="rotate(-7 92 499)"'));
 return {pack,outline,mini,scene,pull};
})();
function HexStory(ui,{n,zh}){
  const {main,$,all,icon,link,t,counts,url,article,on,clean,glyphBtn,liveIcon,num,radius}=ui;
  const {TAU,PI,radii}=Hex;
  const lead=n===4?t('Four identical hexagons. Two different distances from the center. Why would a perfectly even ring need a bigger circle?','四块一模一样的正六边形，中心却离圆心一远一近。把距离调成一样，为什么反而需要更大的圆？'):t('Five hexagons leave a perfect pentagon in the middle. Could turning one tile close the gap and shrink the circle?','五块正六边形在中间围出一个正五边形。转动一块，能不能把空隙挤小，让圆也跟着缩小？');
  const title=t('Hexagons in','圆内装下'),italic=t('a Circle','正六边形');
  const underline=`<svg class="underline" viewBox="0 0 250 15" preserveAspectRatio="none" aria-hidden="true"><path d="M3 12 Q96 -1 240 8 Q254 11 241 12 Q110 5 4 15Z"/></svg>`;
  main.innerHTML=`<section class="hero wrap hex-intro">
   <div class="intro">
    <div class="kicker">${t('Interactive geometry','交互几何图解')}</div>
    <h1>${title}<br><em>${italic}${underline}</em></h1>
    <p class="lead">${lead}</p>
    ${counts('story',n)}
    <div class="start"><a class="button primary" href="${article(n,'discovery')}">${icon('book',20)}${t('Read the story','读构型故事')}</a>
      <a class="button quiet" href="${url('play')}">${icon('drag',19)}${t('Playground','自由实验')}</a></div>
   </div>
   <figure class="drawing hex-hero">
    <div class="sheet">
      <svg id="packing" viewBox="0 0 660 558" role="slider" aria-label="${t('Rotate the entire optimal packing','旋转整个最优构型')}" aria-valuemin="0" aria-valuemax="360" tabindex="0">
        ${Ink.defs}<g id="ring-scene"></g>${HexArt.pull(zh)}
      </svg>
    </div>
    <figcaption class="metrics">
     <div title="${t('Minimum radius','最小半径')}">${radius(n)} <span class="approx">≈</span> <span id="value">${num(n)}</span></div>
     <div class="metric-actions">${glyphBtn('animate','play',t('Play rotation','播放旋转'))}${glyphBtn('centers','eye',t('Show or hide the center polygon','切换中心连线'))}${glyphBtn('restore','reset',t('Reset diagram','还原图形'))}${glyphBtn('enlarge','expand',t('Expand diagram','放大图形'))}</div>
    </figcaption>
    <p class="motion-value"></p>
   </figure>
  </section>
  <section class="related-hex ruled"><div class="wrap">
    <div class="section-title"><h2>${t('Two ways to spend a full turn','一整圈，两种分法')}</h2></div>
    <p class="measure">${t('The minimum angle is different, but both proofs end the same way. Every tile takes its full share of 360°.','最小夹角不同，两道题的最后一步却相似。每块都恰好分到整圈里属于自己的角度。')}</p>
    <div class="hex-pair">${[4,5].map(j=>`<a class="hex-teaser" href="${url('proof',j)}">${HexArt.mini(j)}<div><span class="case-label">${j===4?t('Four regular hexagons','四块正六边形'):t('Five regular hexagons','五块正六边形')}</span><h3>${j===4?'4 × 90°':'5 × 72°'}</h3><p>${j===4?t('Flat sides and sharp tips alternate.','平边、尖角交替朝外。'):t('Every outer side faces the rim.','五块都以一条边朝向圆周。')}</p></div></a>`).join('')}</div>
  </div></section>`;
  const el=$('#packing'),scene=$('#ring-scene'),drawing=$('.drawing'),toggle=$('#centers');
  const s=Ink.space(radii[n],228,330,278);
  let spin=0,go=false,stamp=0,ticket=0,drag=null,details=true;
  const show=info=>{
    const val=((spin/TAU*360)%360+360)%360;
    scene.innerHTML=HexArt.scene(n,s,spin,details);
    el.setAttribute('aria-valuenow',val.toFixed(2));
    toggle.setAttribute('aria-pressed',details);
    $('.motion-value').textContent=info?t('Whole packing ','整体旋转 ')+val.toFixed(1)+'°':'';
  };
  function pause(){go=false;cancelAnimationFrame(ticket);liveIcon($('#animate'),'play',t('Play rotation','播放旋转'))}
  function animate(now){
    if(!go)return;
    if(stamp)spin+=Math.min(now-stamp,60)*.00034;
    show(false);stamp=now;ticket=requestAnimationFrame(animate);
  }
  $('#animate').onclick=()=>{
    if(go)return pause();stamp=0;go=true;
    liveIcon($('#animate'),'pause',t('Pause rotation','暂停旋转'));ticket=requestAnimationFrame(animate);
  };
  toggle.onclick=()=>{details=!details;show(false)};
  $('#restore').onclick=()=>{pause();spin=0;details=true;show(false)};
  const vector=e=>{const [x,y]=Ink.screenPoint(el,e);return [x-s.x,s.y-y]};
  el.addEventListener('touchstart',e=>{if(drag&&e.cancelable&&e.touches.length===1)e.preventDefault()},{passive:false});
  el.onpointerdown=e=>{
    if(drag||e.button!==0)return;
    const [a,b]=vector(e),d=Math.hypot(a,b);
    if(d<9||d>s.rad+12)return;
    pause();el.focus({preventScroll:true});e.preventDefault();
    drag={id:e.pointerId,offset:spin-Math.atan2(b,a)};
    el.setPointerCapture(e.pointerId);el.classList.add('gripping');
  };
  el.onpointermove=e=>{
    if(drag?.id!==e.pointerId)return;
    const [a,b]=vector(e);if(Math.hypot(a,b)<8)return;
    spin=Math.atan2(b,a)+drag.offset;show(true);
  };
  el.onpointercancel=el.onpointerup=el.onlostpointercapture=e=>{if(drag?.id===e.pointerId){drag=null;el.classList.remove('gripping')}};
  el.onkeydown=e=>{
    const delta={ArrowLeft:-1,ArrowDown:-1,ArrowUp:1,ArrowRight:1}[e.key];
    if(!delta&&!['Home','End'].includes(e.key))return;
    e.preventDefault();pause();spin=delta?spin+delta*Hex.deg*(e.shiftKey?1:5):0;show(true);
  };
  function zoom(enlarge){
    drawing.classList.toggle('expanded',enlarge);
    document.body.classList.toggle('expanded-view',enlarge);
    for(const el of all('#mast,.intro,#essay,.related-hex,.more-shapes,#foot'))el.inert=enlarge;
    liveIcon($('#enlarge'),enlarge?'shrink':'expand',enlarge?t('Close enlarged diagram','关闭大图'):t('Expand diagram','放大图形'));
    $('#enlarge').setAttribute('aria-expanded',enlarge);
  }
  $('#enlarge').onclick=()=>zoom(!drawing.classList.contains('expanded'));
  on(document,'keydown',e=>{if(e.key==='Escape'&&drawing.classList.contains('expanded')){zoom(false);$('#enlarge').focus()}});
  on(document,'visibilitychange',()=>{if(document.hidden)pause()});
  clean(()=>{pause();if(drawing.classList.contains('expanded'))zoom(false)});
  show(false);
}
