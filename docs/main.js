/* Standalone, hash-based navigation. Each deep link names its language and example. */
(function(){
'use strict';
const $=(selector,root=document)=>root.querySelector(selector);
const all=(selector,root=document)=>Array.from(root.querySelectorAll(selector));
const glyphs={
  book:'<path d="M12 6c-3-2-6-2-10-1v14c4-1 7-1 10 1 3-2 6-2 10-1V5c-4-1-7-1-10 1Zm0 0v14"/>',
  drag:'<path d="M3 12h18M12 3v18M6 9l-3 3 3 3m12-6 3 3-3 3M9 6l3-3 3 3M9 18l3 3 3-3"/>',
  play:'<path d="M7 4.5 19 12 7 19.5Z" fill="currentColor" stroke-linejoin="round"/>',
  pause:'<path d="M8 5v14m8-14v14" stroke-width="3.4"/>',
  reset:'<path d="M4 5v6h6M4 11a8.2 8.2 0 1 1 2.1 6.8"/>',
  check:'<path d="m4 12 5 5 11-11"/>',
  close:'<path d="M6 6l12 12M6 18 18 6"/>', menu:'<path d="M3 6h18M3 12h18M3 18h18"/>',
  globe:'<circle cx="12" cy="12" r="9"/><ellipse cx="12" cy="12" rx="4" ry="9"/><path d="M3 12h18"/>',
  git:'<path fill="currentColor" stroke="none" d="M12 .8a11.5 11.5 0 0 0-3.63 22.41c.57.1.78-.25.78-.55v-2.16c-3.19.7-3.87-1.36-3.87-1.36-.52-1.32-1.27-1.67-1.27-1.67-1.04-.71.08-.7.08-.7 1.15.08 1.76 1.18 1.76 1.18 1.03 1.76 2.69 1.25 3.35.95.1-.75.4-1.25.73-1.54-2.55-.29-5.23-1.27-5.23-5.68 0-1.25.45-2.28 1.18-3.08-.12-.29-.51-1.46.11-3.04 0 0 .97-.31 3.16 1.18A11 11 0 0 1 12 6.35c.98 0 1.96.13 2.88.39 2.2-1.49 3.16-1.18 3.16-1.18.63 1.58.23 2.75.11 3.04a4.43 4.43 0 0 1 1.19 3.08c0 4.42-2.69 5.38-5.25 5.67.41.36.77 1.06.77 2.14v3.17c0 .3.21.66.79.55A11.5 11.5 0 0 0 12 .8Z"/>',
  undo:'<path d="M4 10h10a6 6 0 0 1 0 12h-3M10 4l-6 6 6 6"/>',
  rotate:'<path d="M16 7h5V2m0 5a9 9 0 1 0 .1 10M9 9h6v6H9z"/>',
  eye:'<path d="M2 12q10-16 20 0-10 16-20 0Z"/><circle cx="12" cy="12" r="3"/>',
  expand:'<path d="M3 9V3h6m6 0h6v6m0 6v6h-6M3 15v6h6"/>',
  shrink:'<path d="M3 9h6V3m6 0v6h6m0 6h-6v6M3 15h6v6"/>',
  warn:'<path d="M12 3 2 21h20ZM12 9v5m0 3v.2"/>',
  document:'<path d="M5 2h9l5 5v15H5zM14 2v5h5M9 12h6m-6 5h6"/>',
  data:'<path d="m8 7-5 5 5 5m8-10 5 5-5 5m-3-12-2 14"/>'
};
const icon=(name,d=20)=>`<svg class="icon" width="${d}" height="${d}" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">${glyphs[name]}</svg>`;
const glyphBtn=(id,name,label)=>`<button id="${id}" type="button" class="icon-button" aria-label="${label}" title="${label}">${icon(name)}</button>`;
const liveIcon=(button,name,label)=>{button.innerHTML=icon(name);button.setAttribute('aria-label',button.title=label)};
const link=(url,l,attr='')=>`<a href="${url}" target="_blank" rel="noopener noreferrer" ${attr}>${l}</a>`;
const repo='https://github.com/Kiaelen/packing-in-disks';
const paperRoot=repo+'/blob/1b915bc08328ed0ff1106bc31af9f50c3482be6f/';
const leanRoot=repo+'-lean/blob/';
const papers={4:'four-hexagons/paper',5:'five-hexagons/paper',10:'ten-squares/paper',11:'eleven-squares/papers/eleven',12:'twelve-squares/paper'};
const leans={10:'023ff11e537d44df9e47e0c500cb7f7f792ffcdf/ten/',11:'c7582e67144fba5b44701ab2a544cbd68bf09f8c/eleven/',12:'fe2d078675de09ffbb34d5d1882f7af195ad4f2e/'};
leans[4]=leans[5]=leans[12]+'hexagons/';
const paper=n=>paperRoot+papers[n]+'/main.pdf', lean=n=>leanRoot+leans[n];
const nine='https://roysadaka.github.io/nine-squares-in-a-circle/';
const vlt='https://github.com/vltanh/lean4-squares-in-circles/blob/d330fa3256eaf0dd6149917b71b9d5561d7ca9c0/docs/';
const radius=(n,hex=n<10)=>DiskMath.inline((hex?'H':'R')+'_{'+n+'}');
const num=(n,d=8)=>(hexes.includes(n)?Hex:Pack).radii[n].toFixed(d);
const fmt=(v,d=4)=>v.toFixed(d).replace('-','−');
const choices=[10,11,12],hexes=[4,5],chapters=['discovery','experiment','surprise','mechanism','equality','checking','puzzles'];
const recent={hex:4,square:11};
const length=n=>n<10?6:5;
const main=$('#main'), cleanup=[];
let current,retainFocus='',samePlace=false;
function parse(){
  const args=location.hash.slice(1).split('/');
  const zh=args[0]==='zh'; if(zh)args.shift();
  if(!args[0]||args[0]==='home'){
    return {pane:'home',zh,chapter:['guide','tools','library'].includes(args[1])?args[1]:''};
  }
  const hex=args[0]==='hexagons';
  if(hex){args.shift();if(hexes.includes(+args[0]))args.unshift('story')}
  const pane=['story','proof','play','verify'].includes(args[0])?args[0]:'story';
  const n=(hex?hexes:choices).includes(+args[1])?+args[1]:hex?4:11;
  if(pane==='proof'&&args[2]==='guide'){
    const part=Number(args[3]);
    const line=/^[1-9]\d?$/.test(args[4])?'-'+args[4]:'';
    return {pane,n,step:'guide',zh,hex,chapter:Number.isInteger(part)&&part>=1&&part<=length(n)?'part-'+part+line:''};
  }
  const step=+args[2]>=1&&+args[2]<=length(n)&&Number.isInteger(+args[2])?+args[2]:1;
  const chapter=pane==='story'&&chapters.includes(args[2])?args[2]:pane==='proof'&&args[3]==='derive'?'derive'+(/^[1-9]\d?$/.test(args[4])?'-'+args[4]:''):'';
  return {pane,n,step,zh,hex,chapter};
}
const url=(pane,n=current.n,step=1,zh=current.zh)=>'#'+(zh?'zh/':'')+(n<10?'hexagons/'+(pane==='story'?'':pane+'/'):pane+'/')+n+(pane==='proof'?'/'+step:'');
const article=(n,chapter,zh=current.zh)=>url('story',n,1,zh)+'/'+chapter;
const home=(section='',zh=current.zh)=>'#'+(zh?'zh/':'')+'home'+(section?'/'+section:'');
const t=(en,cn)=>current.zh?cn:en;
function counts(pane,n,step=1){
  return `<div class="counts" aria-label="${t(n<10?'Number of hexagons':'Number of squares',n<10?'六边形数量':'正方形数量')}" role="group">${(n<10?hexes:choices).map(j=>
    `<a id="count-${j}" data-same href="${url(pane,j,step)}" ${n===j?'aria-current="true"':''}>${j}${t(n<10?' hexagons':' squares',' 块')}</a>`).join('')}</div>`;
}
const range=(id,label,lo,hi,step,v)=>`<input type="range" aria-label="${label}" id="${id}" min="${lo}" max="${hi}" step="${step}" value="${v}">`;
const on=(el,name,f,opt)=>{el.addEventListener(name,f,opt);cleanup.push(()=>el.removeEventListener(name,f,opt))};
const clean=f=>cleanup.push(f);
const ui={$,all,main,icon,glyphBtn,liveIcon,t,link,repo,paperRoot,paper,lean,nine,vlt,num,radius,fmt,counts,choices,url,range,on,clean,article,chapters,home};
const proofSuffix=chapter=>chapter?'/'+chapter.replace(/^part-/,'').replace('-','/'):'';
function jumpTo(section){
 const target=document.getElementById('scene-'+section)
    ||document.getElementById('scene-'+section.replace(/^(part-\d+|derive)-\d+$/,'$1'));
 if(target){target.focus({preventScroll:true});target.scrollIntoView({block:'start'})}
 else{window.scrollTo(0,0);main.focus({preventScroll:true})}
}
function render(initial=false){
  const next=parse();
  if(current?.pane==='home'&&next.pane==='home'&&next.zh===current.zh){
    current=next;
    $('#language').href=home(next.chapter,!next.zh);
    all('#menu a').forEach(el=>{
      if(el.hash===home(next.chapter))el.setAttribute('aria-current','page');
      else el.removeAttribute('aria-current');
    });
    samePlace=false;retainFocus='';jumpTo(next.chapter);return;
  }
  if(current?.pane==='proof'&&next.pane==='proof'&&next.n===current.n&&next.step===current.step&&next.zh===current.zh){
    current=next;$('#language').href=url('proof',next.n,next.step,!next.zh)+proofSuffix(next.chapter);
    samePlace=false;retainFocus='';jumpTo(next.chapter);return;
  }
  if(current&&current.pane==='story'&&next.pane==='story'&&next.zh===current.zh&&next.n===current.n){
    current=next;$('#language').href=next.chapter?article(next.n,next.chapter,!next.zh):url('story',next.n,1,!next.zh);
    samePlace=false;retainFocus='';jumpTo(next.chapter);return;
  }
  cleanup.splice(0).forEach(f=>f());
  let prior=current;current=next;
  const {pane,n,step,zh,hex,chapter}=current;
  const gallery=pane==='home';
  if(!gallery)recent[hex?'hex':'square']=n;
  document.body.dataset.shape=gallery?'all':hex?'hex':'square';
  document.documentElement.lang=zh?'zh-Hans':'en';
  const nav=gallery?{'':t('All packings','全部构型'),guide:t('Reading a proof','怎样读证明'),tools:t('Three tools','几何工具'),library:t('Papers & proofs','论文与证明')}:{story:t('The story','构型故事'),proof:t('Proof explorer','证明导览'),play:t('Playground','自由实验'),verify:t('Verification','核验记录')};
  const countName=t(({4:'Four',5:'Five',10:'Ten',11:'Eleven',12:'Twelve'})[n],({4:'四',5:'五',10:'十',11:'十一',12:'十二'})[n]+'块');
  const name=countName+(hex?t(' Hexagons in a Circle','正六边形的圆内装填'):t(' Squares in a Circle','正方形的圆内装填'));
  document.title=gallery?t('Packing in Disks · Interactive geometry','圆内装填 · 交互几何图解 · Packing in Disks'):(pane==='story'?name:(step==='guide'?t('Full derivation','连读推导'):nav[pane])+' · '+name)+' · Packing in Disks';
  document.body.dataset.page=pane;
  const languageRoute=gallery?home(chapter,!zh):pane==='proof'?url(pane,n,step,!zh)+proofSuffix(chapter):chapter?article(n,chapter,!zh):url(pane,n,step,!zh);
  const brand=`<a class="brand" href="${home()}" title="${t('All packings','全部构型')}"><img src="mark.svg" alt="" width="36" height="36">Packing in Disks</a>`;
  $('#mast').innerHTML=`<a class="skip" href="#main">${t('Skip to content','跳到正文')}</a><div class="wrap bar">${brand}
    ${gallery?'':`<div class="families" role="group" aria-label="${t('Tile shape','形状')}">${[false,true].map(isHex=>{
      const go=isHex?recent.hex:recent.square;
      return `<a class="shape-link" href="${url(pane,go)}" data-family="${isHex?'hex':'square'}" ${isHex===hex?'aria-current="true"':''}><svg width="20" height="20" viewBox="0 0 20 20" aria-hidden="true"><path d="${isHex?'M10 1.6 17.3 5.8 17.3 14.2 10 18.4 2.7 14.2 2.7 5.8Z':'M3 3H17V17H3Z'}"/></svg>${isHex?t('Hexagons','正六边形'):t('Squares','正方形')}</a>`;
    }).join('')}</div>`}
    <nav aria-label="${t('Main menu','主菜单')}" id="menu">${Object.entries(nav).map(([k,l])=>`<a href="${gallery?home(k):url(k)}" ${(gallery?chapter:pane)===k?'aria-current="page"':''}>${l}</a>`).join('')}</nav>
    <div class="right-bar"><a id="language" data-same lang="${zh?'en':'zh-Hans'}" href="${languageRoute}">${icon('globe',18)}${t('中文','English')}</a><span class="divider"></span>${link(repo,icon('git',22),'aria-label="GitHub" class="git" title="GitHub"')}
      <button id="menu-toggle" aria-expanded="false" aria-controls="menu" aria-label="${t('Menu','菜单')}">${icon('menu',23)}</button>
    </div></div>`;
  $('#foot').innerHTML=`<div class="wrap footer-bar"><div>${brand}<p>${t('A visual essay from the Kiaelen packing project.','Kiaelen 圆内装填项目的交互图解。')}</p></div>
    <div class="foot-links"><a href="${gallery?home('library'):url('verify')}">${t('Sources & credits','来源与致谢')}</a>${link(paperRoot+'guide/'+t('README','zh')+'.md',t('Illustrated guide','图文导读'))}${link(repo+'-lean',t('Lean proofs','Lean 证明'))}</div></div>`;
  $('.skip').onclick=e=>{e.preventDefault();main.focus()};
  const bar=$('.bar'),toggle=$('#menu-toggle');
  function menu(v){bar.classList.toggle('open',v);toggle.setAttribute('aria-expanded',v);toggle.innerHTML=icon(v?'close':'menu',23)}
  toggle.onclick=()=>menu(!bar.classList.contains('open'));
  on(document,'keydown',e=>{if(e.key==='Escape'&&bar.classList.contains('open')){menu(false);toggle.focus()}});
  on(document,'click',e=>{if(bar.classList.contains('open')&&!e.composedPath().includes(toggle))menu(false)});
  ({home:Gallery,story:hex?HexStory:StoryPage,proof:step==='guide'?WalkThrough:ProofPage,play:PlayPage,verify:hex?HexVerify:VerifyPage})[pane](ui,current);
  if(pane==='story')BuildChapters(ui,current);
  if(pane==='story'){
    const use=$('.intro .kicker',main);
    if(use)use.insertAdjacentHTML('beforebegin',`<a class="shelf-link" href="${home()}" aria-label="${t('Back to all packings','回到全部构型')}"><svg width="16" height="16" viewBox="0 0 16 16" aria-hidden="true" fill="none" stroke="currentColor" stroke-width="1.4"><path d="M1.5 1.5h5v5h-5zM9.5 1.5h5v5h-5zM1.5 9.5h5v5h-5zM9.5 9.5h5v5h-5z"/></svg>${t('All packings','全部构型')}</a>`);
  }
  DiskMath.update(main);
  if(!initial){
    if(samePlace&&prior?.pane===pane){
      if(retainFocus)document.getElementById(retainFocus)?.focus({preventScroll:true});
    }else{
      window.scrollTo(0,0);main.focus({preventScroll:true});
    }
  }
  if(chapter){jumpTo(chapter);if(initial)document.fonts.ready.then(()=>{if(parse().chapter===chapter)jumpTo(chapter)})}
  samePlace=false;retainFocus='';
}
document.addEventListener('click',e=>{
  const a=e.target.closest('a[href^="#"]');
  if(!a||a.classList.contains('skip')||e.metaKey||e.ctrlKey||e.shiftKey||e.altKey)return;
  if(location.hash===a.hash){
    if(!a.hasAttribute('data-same'))jumpTo(current.chapter);
    return;
  }
  const scene=a.closest('#essay .scene');
  if(scene&&current.pane==='story'&&!a.closest('.puzzle')){
    // Retain the reading position when a proof is opened after scrolling.
    const from=article(current.n,scene.id.slice(6));
    if(location.hash!==from)history.replaceState(history.state,'',from);
  }
  samePlace=a.hasAttribute('data-same');retainFocus=a.id;
});
window.addEventListener('hashchange',()=>render());
if('scrollRestoration' in history)history.scrollRestoration='manual';
render(true);
})();
