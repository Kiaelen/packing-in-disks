'use strict';
/* Each reading is paired with one diagram and with specific lines of the
   archived source. Readers may follow either level without losing the figure. */
function ProofReadings(ui,page){
 const {n,step}=page;
 const {t,link,paperRoot,lean,icon,url}=ui;
 const src={4:'four-hexagons/paper/',5:'five-hexagons/paper/',10:'ten-squares/paper/',11:'eleven-squares/papers/eleven/',12:'twelve-squares/paper/'}[n];
 const sources={
  4:[['67-80'],['91-104','166-185'],['106-134'],['135-165','186-276'],['166-185','279-309'],['279-324']],
  5:[['69-102'],['157-180'],['110-156','201-230'],['181-199','232-261'],['284-339','464-527'],['232-283']],
  10:[['51-100','705-710'],['141-203','204-241'],['243-286','287-336'],['393-440','569-621'],['624-659','660-717']],
  11:[['local11:23-33','local11:92-132'],['radial:1-55','angles:183-217'],['case224:1-38','formal:105-115'],['local11:23-92','formal:47-104'],['formal:1-23','formal:117-155','stability:1-87']],
  12:[['44-78','96-121'],['111-153','206-219'],['153-161','220-247'],['122-163','351-409'],['165-181']]
 }[n][step-1];
 const archive=sources.map(s=>{
    const [id,part]=s.includes(':')?s.split(':'):['main',s];
    return link(paperRoot+src+id+'.tex#L'+part.replace('-','-L'),id+'.tex · '+part.replace('-','–'));
 }).join(' ');
 const extra=n===10&&(step===3||step===5)?link(lean(n)+'README.md#L31-L38',t('The Lean count','Lean 计数不等式')):n===10&&step===4?link(lean(n)+'THREE.md',t('Lean case split','Lean 的分支划分')):n===5&&step===5?link(paperRoot+'five-hexagons/checks/check_five.py','check_five.py'):'';
 const pageData=(n<10?ReadHexagons:ReadSquares)(t,n,step);
 const [heading,sections,question,solution]=pageData;
 const technique=({'5/2':'shadows','10/2':'split','12/4':'common'})[n+'/'+step];
 const widget=(n===11&&step===3)?'boxes':(n===12&&step===3)?'density':(n===5&&step===5)?'weights':(n===10&&step===4)?'cyclic':(n===4&&step===6)?'offsets':'';
 const render=([title,paragraph,math,then],i)=>`<li>
   <span class="line-id" aria-hidden="true">${i+1}</span>
   <div><h3>${title}</h3><p>${paragraph}</p>
   ${math?`<div class="walk-math">${(Array.isArray(math)?math:[math]).map(v=>`<div>${v}</div>`).join('')}</div>`:''}
   ${then?`<p>${then}</p>`:''}</div></li>`;
 const html=`<div class="walk-brow"><span class="kicker">${t('Derivation','逐步推导')}</span>
 <span class="route-label">${t(n+(n<10?' hexagons':' squares'),n+(n<10?' 块正六边形':' 块正方形'))}　 /　${t('Step ','第 ')}${step}${t('',' 步')}</span></div>
 <h2 id="walk-heading">${heading}</h2>
 <div class="walk-layout"><ol class="walk-lines">${sections.map(render).join('')}</ol>
 <div class="walk-rail">${technique?'<div class="inline-stage lesson-stage"></div>':''}${widget?`<div id="mini-lab" data-topic="${widget}"></div>`:''}
 <aside class="checkpoint"><h3>${t('Try it on paper','自己算一步')}</h3><p>${question}</p>
  <details><summary>${t('Compare your reasoning','核对思路')}</summary><p>${solution}</p></details></aside>
 <div class="source-slip"><span>${icon('document',17)} ${t('Follow the argument in the source','对照原文')}</span>${archive} ${extra}</div></div></div>`;
 return {html,bind(){if(widget)WorkExample(ui,widget);if(technique)MethodLesson(ui,ui.$(".inline-stage"),technique,true)}};
}
/* A small exercise per case. Only the stated elementary example is computed in
   the browser. In particular, the interval demo is a one-variable analogy. */
function WorkExample(ui,kind){
 const {t,$,all}=ui,panel=$('#mini-lab');
 const draw=(title,label,opts,i,fn)=>{
   panel.innerHTML=`<h3>${title}</h3><p>${label}</p>
   <div class="mini-inputs" role="group" aria-label="${title}">${opts.map((q,j)=>`<button aria-pressed="${j===i}" type="button">${q}</button>`).join('')}</div>
   <div class="mini-report" aria-live="polite"></div>`;
   const bs=all('button',panel);
   function select(k){
     bs.forEach((b,j)=>b.setAttribute('aria-pressed',j===k));
     $('.mini-report',panel).innerHTML=fn(k);
   }
   bs.forEach((b,j)=>b.onclick=()=>select(j));select(i);
 };
 const line=(eq,body)=>`<div class="side-math">${eq}</div><p>${body}</p>`;
 if(kind==='boxes'){
   const widths=[1,2,4,8,16];
   draw(t('An interval test','把区间切细一点'),t('Can x(1 − x) reach ⅓ on [0, 1]? Choose the number of intervals.','当 x 在 [0,1] 中，x(1 − x) 能达到 ⅓ 吗？试试切成不同的份数。'),widths,1,i=>{
     const m=widths[i],top=Array.from({length:m},(_,j)=>(j+1)*(m-j)/(m*m));
     const unresolved=top.filter(x=>3*x>=1).length;
     const plot=top.map((u,j)=>`<rect x="${14+j*288/m}" width="${288/m}" y="${132-u*120}" height="${u*120}" fill="${u>=1/3?'#f8ca7b':'#8bd7c9'}" stroke="white" stroke-width="1.4"/>`).join('');
     return `<svg class="interval-graph" viewBox="0 0 346 158" aria-hidden="true">${plot}
     <path d="M14 132 Q158 72 302 132" fill="none" stroke="#1b4dbc" stroke-width="2.8"/>
     <path d="M12 92H307" fill="none" stroke="#82410b" stroke-width="1.8" stroke-dasharray="4 3"/>
     <text x="312" y="97">⅓</text><text x="10" y="151">0</text><text x="296" y="151">1</text></svg>`+
     line(t('Largest bound ','最大上界 ')+Math.max(...top),unresolved?t(unresolved+' intervals still need checking. Each bar is b(1 − a) on [a,b].','还有 '+unresolved+' 段不能排除。每根柱子表示这段 [a,b] 上的上界 b(1 − a)。'):t('Every upper bound is below ⅓. The intervals cover all x, including endpoints.','全部上界都小于 ⅓。每个 x 都在某一段里，包括端点。'));
   });
 }else if(kind==='density'){
   const radii=[18,95,97,98,99,105,110,112,113,114],c=[3738938098,76935855,191269751,-239953142,32624977,-265679889,300520443,-144343689,-8279523065,13368422375];
   draw(t('Add the disk weights','把圆盘权重加起来'),t('Select a radius s. Which disks with weights cᵣ cover the point?','任选半径 s。带有权重 cᵣ 的圆盘里，哪些能盖住这一点？'),['0.98','1.12','1.13','1.14','1.15'],2,i=>{
     const start=[98,112,113,114,115][i],active=c.filter((_,j)=>radii[j]>=start),sum=active.reduce((a,b)=>a+b,0);
     return line('10¹⁰ × '+t('density','密度')+' = '+sum.toLocaleString('en-US'),t('Include r ≥ s. There are ','取 r ≥ s 的项。这里包括 ')+active.length+t(' terms. A negative coefficient is allowed if the sum stays nonnegative.',' 项。单项可以为负，只要合计的密度非负。'));
   });
 }else if(kind==='weights'){
   const u=[0,.25,.5,.75,1];
   draw(t('A smaller Bernstein example','先算一个二次例子'),t('Take coefficients 1, 0, 2. How does the value change with u?','取系数 1、0、2。改变 u，看看加权平均如何变化。'),['0','¼','½','¾','1'],2,i=>{
     const x=u[i],w=[(1-x)**2,2*x*(1-x),x**2];
     return line('p('+x+') = '+(w[0]+2*w[2]),t('Weights ','三个权重为 ')+w.join(' + ')+' = 1'+t('. Only the first and last contribute.','。中间一项系数为零，只有首尾对函数值有贡献。'));
   });
 }else if(kind==='cyclic'){
   draw(t('Which counts are equivalent?','哪些分组算同一种？'),t('Split seven outer positions between three cuts.','七个外圈位置分给三道间隙。'),t(['Ordered','Rotate','Also reflect'],['保留顺序','允许轮换','再允许翻转']),1,i=>{
     const sets=new Set();
     for(let a=0;a<=7;a++)for(let b=0;b<=7-a;b++){
       const z=[a,b,7-a-b],rots=z.map((_,k)=>z.slice(k).concat(z.slice(0,k)).join(''));
       sets.add(i===0?rots[0]:i===1?rots.sort()[0]:z.sort().join(''));
     }
     return line(sets.size+t(' patterns',' 种分组'),[t('Two dividers in a row of seven dots give C(9,2).','在七个点中插入两根隔板，有 C(9,2) 种。'),t('The Lean reduction uses cyclic symmetry. Seven is not divisible by three, so each orbit has three members.','Lean 这一步只用循环对称。七不能被三整除，每一组循环等价类都有三个成员。'),t('For triples, rotations and reflections generate all permutations. The paper lists these eight.','三项的轮换和翻转生成全部排列，论文列出这八类。')][i]);
   });
 }else if(kind==='offsets'){
   draw(t('Find a neighbor','给它找一个邻居'),t('A flat side uses 60°. A tip uses 30°. Which pair gives equality?','平边用去 60°，尖角用去 30°。哪一对能取等？'),t(['Two sides','Mixed','Two tips'],['平边配平边','一边一角','尖角配尖角']),1,i=>{
     return line(['60° + 60° = 120°','60° + 30° = 90°','30° + 30° = 60°'][i],[t('Too large for the projection inequality.','超过投影不等式允许的上限。'),t('Exactly 90°. This forces the next type too.','恰好 90°。下一块的类型也就被确定了。'),t('The ray gap would be at least 120°. Four gaps could no longer fit.','指针至少要隔 120°，四段加起来就超出一周。')][i]);
   });
 }
}
