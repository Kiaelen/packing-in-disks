'use strict';
/* Reader experiments. None of these floating-point illustrations supply
   premises for the proofs. Exact weights appear in the linked source. */
function EvidenceLab(ui,box){
 const {t,$,all}=ui,{inline}=DiskMath;
 const k=box.dataset.extra;
 const choose=(title,choices,selected,paint)=>{
   box.innerHTML=`<h4>${title}</h4><div class="lab-tabs" role="group" aria-label="${title}">${choices.map(label=>`<button type="button">${label}</button>`).join('')}</div><div class="evidence-result" aria-live="polite" aria-atomic="true"></div>`;
   const controls=all('button',box),area=$('.evidence-result',box);
   const select=i=>{
     controls.forEach((b,j)=>b.setAttribute('aria-pressed',i===j));
     area.innerHTML=paint(i);DiskMath.update(area);
   };
   controls.forEach((b,i)=>b.onclick=()=>select(i));
   select(selected);
 };
 const diagram=(body,label,w=392,h=177)=>`<svg viewBox="0 0 ${w} ${h}" role="img" aria-label="${label}">${body}</svg>`;
 const short=(x,p=5)=>x.toFixed(p);
 if(k==='row'){
   const radii=[20,44,54,56,123,128,136,140,144,149,154,160,166].map(a=>a/100);
   const weights=[2955235135,622377870,11086314513,542913401,11727426578,21615044889,7723453843,13129167069,7285467437,4865329067,16952833841,2769430190,3204398918].map(a=>a/1e10);
   const e=14668361034/1e10, cut=(weights.reduce((v,b)=>v+b,0)+e)/12;
   const sites=[[.5,.5],[1.5,.5],[.8,.6],[1.2,.3]];
   choose(t('Try a row with the final weights','代入最终权重，试算一行'),['P','T','(0.8, 0.6)','(1.2, 0.3)'],0,i=>{
     const [x,y]=sites[i],chi=Math.hypot(x,y)<=1?1:0;
     const terms=radii.map((r,j)=>{
       const a=weights[j],p=Pack.arcInfo([[x,y,0]],r).spans[0]/360;
       return {r,p,a,c:p*a};
     });
     const score=terms.reduce((v,b)=>v+b.c,0),bonus=chi*e/3;
     return `<div class="numbers"><div>${inline('\\sum_r a_r p_r')}<b>${short(score)}</b></div>
     <div>${inline('e\\chi/3')}<b>${short(bonus)}</b></div>
     <div>${t('Total','合计')}<b>${short(score+bonus)}</b></div></div>
     <p>${t('The total exceeds the threshold','总分超过门槛')} ${inline('B/12\\approx '+short(cut))}${t(' by about ','，约多出 ')}${short(score+bonus-cut)}${t('. Values are rounded for display.','。这里显示的是近似值。')}</p>
     <details><summary>${t('See all thirteen terms','展开十三条圆的贡献')}</summary>
     <table><thead><tr>${['r','p_r','a_r','a_r p_r'].map(label=>`<th scope="col">${inline(label)}</th>`).join('')}</tr></thead>
     <tbody>${terms.map(({r,p,a,c})=>`<tr><th scope="row">${short(r,2)}</th><td>${short(p)}</td><td>${short(a)}</td><td>${short(c)}</td></tr>`).join('')}</tbody></table></details>`;
   });
 }else if(k==='ring'){
   const title=t('Grow a disk from the origin','让圆盘从圆心向外长大');
   box.innerHTML=`<h4>${title}</h4><div class="ring-demo"><div class="ring-fig"></div>
   <div class="ring-numbers"><label>${t('Radius','半径')} ${inline('r')} <output></output><input type="range" min="0" max="100" value="72" step="1" aria-label="${t('Disk radius','圆盘半径')}"></label>
   <div>${t('Arc length','弧长')} ${inline('\\pi r/2')}<b></b></div>
   <div>${t('Area','面积')} ${inline('\\pi r^2/4')}<b></b></div></div></div>
   <p>${t('The square is fixed. Blue shows the area already counted. The dark arc is the next layer’s length.','方块固定不动。蓝色区域是已经积出的面积，深色圆弧的长度决定下一薄层增加多少。')}</p>`;
   const input=$('input',box),out=$('output',box),vals=all('.ring-numbers b',box);
   const draw=()=>{
     const r=+input.value/100,d=88*r;
     out.value=short(r,2);
     input.setAttribute('aria-valuetext',out.value);
     vals[0].textContent=short(Math.PI*r/2,4);vals[1].textContent=short(Math.PI*r*r/4,4);
     $('.ring-fig',box).innerHTML=diagram(`<rect x="106" y="18" width="88" height="88" fill="#eef7fa" stroke="#177d72" stroke-width="1.8"/>
       <circle cx="106" cy="106" r="${d}" fill="none" stroke="#7690b8" stroke-dasharray="4 4"/>
       <path d="M106 106 h${d} A${d} ${d} 0 0 0 106 ${106-d}Z" fill="#aacbff"/>
       <path d="M${106+d} 106 A${d} ${d} 0 0 0 106 ${106-d}" fill="none" stroke="#1548ba" stroke-width="3.6"/>
       <path d="M106 106l${d/Math.SQRT2} ${-d/Math.SQRT2}" fill="none" stroke="#1548ba" stroke-width="1.7"/>
       <circle cx="106" cy="106" r="3" fill="#142c50"/><text x="86" y="121">O</text>
       <text x="174" y="38">Q</text>`,t('The disk meets the square in a quarter disk.','圆盘与方块相交得到四分之一圆盘。'),212,212);
   };
   input.oninput=draw;draw();
 }else if(k==='ledger'){
   // Section 3 of the paper. The two starred coefficients are rounded
   // only here in the reader's calculator. The proof solves for them exactly.
   const arcs=[[.57,.13719540332163492,true],[.58,.036143628],[.70,.0163219433],[1.24,.1244173606],[1.25,.006609988],[1.27,.27428219519216874,true],[1.28,.0269370551],[1.32,.0349325112]];
   const areas=[[.18,.3738938098],[.95,.0076935855],[.97,.0191269751],[.98,-.0239953142],[.99,.0032624977],[1.05,-.0265679889],[1.10,.0300520443],[1.12,-.0144343689],[1.13,-.8279523065],[1.14,1.3368422375]];
   choose(t('Rebuild each score','逐项算出两个分数'),[inline('Q(P)'),inline('Q(T)')],0,i=>{
     const make=(items,disk)=>items.map(([r,w,star])=>{
       const h=Math.sqrt(Math.max(r*r-1,0)),theta=r>1?Math.acos(1/r):0;
       const outer=disk?(r*r*theta-h)/2:theta;
       const inner=(disk?Math.PI*r*r/4:Math.PI/2)-2*outer;
       const v=i?outer:inner;
       return {r,w,star,v,points:v*w};
     });
     const circle=make(arcs,false),area=make(areas,true),sum=rows=>rows.reduce((s,p)=>s+p.points,0);
     const table=(title,rows,key)=>`<details><summary>${title}</summary><table><thead><tr>${['r',key[0],key[1],key[0]+key[1]].map(l=>`<th scope="col">${inline(l)}</th>`).join('')}</tr></thead><tbody>
     ${rows.map(({r,w,star,v,points})=>`<tr><th scope="row">${short(r,2)}${star?'*':''}</th><td>${short(w)}</td><td>${short(v)}</td><td>${short(points)}</td></tr>`).join('')}
     </tbody></table></details>`;
     return `<div class="numbers"><div>${t('Arc terms','圆周项')}<b>${short(sum(circle))}</b></div><div>${t('Area terms','面积项')}<b>${short(sum(area))}</b></div><div>${inline(i?'\\beta':'\\alpha')}<b>${short(sum(circle)+sum(area))}</b></div></div>
     ${table(t('Eight circles','八条圆周'),circle,['b_r','A_r'])}${table(t('Ten disks','十个圆盘'),area,['c_r','D_r'])}
     <p>${t('An asterisk marks a weight set by a derivative. The calculator rounds after adding, so the displayed rows may not add up exactly.','星号标出由导数确定的权重。这里先相加再四舍五入，显示的各项之和可能有末位误差。')}</p>`;
   });
 }else if(k==='both'){
   choose(t('Try to move the count away from four','试着让内块数量偏离四'),[3,4,5].map(v=>inline('k='+v)),1,i=>{
     const f=['0','E/3','2E/3'][i],g=['-(\\alpha-\\beta)','0','\\alpha-\\beta'][i];
     return `<div class="budget-lines"><div>${inline('kE/3-E='+f)}<b>${[t('Fails strictness','未能严格大于零'),t('Positive','严格为正'),t('Positive','严格为正')][i]}</b></div>
      <div>${inline('(k-4)(\\alpha-\\beta)='+g)}<b>${[t('Negative','小于零'),t('Equality','恰好为零'),t('Too large','大于零，超出总量')][i]}</b></div></div>
     <p>${[t('The first line must be positive. Three bonuses merely use up the extra allowance.','第一行必须严格为正。三份补分刚好用尽额度，无法严格超过它。'),t('Only four pass both tests. The second line is zero, so there is no room for any excess.','只有四块通过两道检验。第二行等于零，哪一块都不能多得分。'),t('The second line must be nonpositive. The fifth inner square costs more than the remaining budget.','第二行必须非正。换来第五块内块就要多付一笔，已经没有那么多可用分数。')][i]}</p>`;
   });
 }else if(k==='inset'){
   const r=.54*176;
   const arc=(a,b)=>{
     const point=t=>[112+r*Math.cos(t*Math.PI/180),112-r*Math.sin(t*Math.PI/180)].join(' ');
     return `<path d="M${point(a)} A${r} ${r} 0 0 0 ${point(b)}" fill="none" stroke="#1052bf" stroke-width="4.2" stroke-linecap="round"/>`;
   };
   const control=axis=>`<label>${inline(axis)}<output></output><input type="range" min="-30" max="30" step="1" value="${axis==='x'?30:-30}" aria-label="${t('Center coordinate ','中心坐标 ')+axis}"></label>`;
   box.innerHTML=`<h4>${t('Which arcs stay covered?','挪动方块，哪些弧始终留在里面？')}</h4>
     <div class="ring-demo"><div class="ring-fig">
     ${diagram(`<rect class="moving-square" width="176" height="176" fill="#fff4da" stroke="#a45e07" stroke-width="1.65"/>
       <rect x="29.28" y="29.28" width="165.44" height="165.44" fill="#d8eeeb" stroke="#087469" stroke-width="1.7" stroke-dasharray="5 2"/>
       <circle cx="112" cy="112" r="35.2" fill="none" stroke="#087469" stroke-width="1.35"/>
       <circle cx="112" cy="112" r="77.44" fill="none" stroke="#087469" stroke-width="1.35"/>
       <circle cx="112" cy="112" r="${r}" fill="none" stroke="#869bb7" stroke-width="1.15" stroke-dasharray="2 2"/>
       ${[0,90,180,270].map(b=>arc(b+30,b+60)).join('')}
       <rect x="106.72" y="106.72" width="10.56" height="10.56" fill="none" stroke="#38546b" stroke-width="1"/>
       <circle class="moving-center" r="3.2" fill="#9e5106"/>`,t('The common square contains two circles and four blue arcs.','公共正方形包含两条完整的圆和四段蓝色弧。'),224,224)}
     </div><div class="ring-numbers">${control('x')}${control('y')}
     <div>${t('Guaranteed share of the third circle','第三条圆保证占到')}<b>${inline('1/3')}</b></div></div></div>
     <p>${t('The gold square moves. The dashed green square is covered for every allowed center. The blue arcs are inside it even when the piece is pushed all the way to a corner.','金色方块可以移动。绿色虚线框是所有位置都能盖到的公共部分。即使把方块推到极端位置，四段蓝弧仍在其中。')}</p>`;
   const sliders=all('input',box),outputs=all('output',box);
   function shift(){
     const [x,y]=sliders.map((s,i)=>{
       const v=+s.value/1000;
       outputs[i].value=v.toFixed(3);
       s.setAttribute('aria-valuetext',outputs[i].value);return 176*v;
     });
     $('.moving-square',box).setAttribute('x',24+x);
     $('.moving-square',box).setAttribute('y',24-y);
     $('.moving-center',box).setAttribute('cx',112+x);
     $('.moving-center',box).setAttribute('cy',112-y);
   }
   sliders.forEach(s=>s.oninput=shift);shift();
 }else if(k==='missed'){
   const steps=[4,8,16];
   choose(t('Can the samples see below zero?','格点能看见负值吗？'),steps.map(m=>inline('h=1/'+m)),0,i=>{
     const m=steps[i],f=x=>(x-3/8)**2-1/256;
     const X=x=>22+348*(x-.25)*4,Y=x=>94-256*17*f(x);
     const points=Array.from({length:m/4+1},(_,i)=>.25+i/m),min=Math.min(...points.map(f));
     const scene=`<path d="M10 94H382" stroke="#8195b6" stroke-width="1.6" stroke-dasharray="4 4"/>
     <path d="M22 ${Y(.25)} Q196 ${2*Y(.375)-Y(.25)} 370 ${Y(.5)}" stroke="#144fbd" stroke-width="2.8" fill="none"/>
     ${points.map(x=>`<circle cx="${X(x)}" cy="${Y(x)}" r="5.8" stroke="white" stroke-width="1.4" fill="${f(x)<0?'#a13b0f':'#066652'}"/>`).join('')}
     <text x="9" y="80">0</text>${[1/4,3/8,1/2].map(x=>`<text x="${X(x)}" y="147" text-anchor="middle">${x}</text>`).join('')}`;
     return diagram(scene,t('The parabola crosses below zero between the first two grid points.','抛物线在最初的两个格点之间落到了零线以下。'),392,159)+
      `<p>${t('Smallest sampled value','样本最小值为 ')} ${inline(min>0?'3/256':'-1/256')}${min>0?t('. The blue curve dips below the dashed line unseen by the samples.','。蓝线已经低于虚线，但格点都没发现。'):t('. This mesh catches the dip. It happens to include the vertex.','。这个网格恰好包含顶点，发现了负值。')}</p>`;
   });
 }
}
