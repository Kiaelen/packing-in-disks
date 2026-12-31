'use strict';
/* Each reading is paired with one diagram and with specific lines of the
   archived source. Readers may follow either level without losing the figure. */
// The same symbol can have different meanings in different cases and steps.
const notationByProblem={
 4:[
  ["12345","h","Distance from a hexagon’s center to an edge, $\\sqrt3/2$.","六边形中心到边的距离 $\\sqrt3/2$。"],
  ["1356","R","Candidate radius $H_4=(21-\\sqrt{145})/4$.","候选半径 $H_4=(21-\\sqrt{145})/4$。"],
  ["1","x,y","Distances to the two example centers $(x,0)$ and $(0,y)$.","构造中两个中心 $(x,0)$ 与 $(0,y)$ 离圆心的距离。"],
  ["2","a","Horizontal displacement of both centers in the example.","两块中心一起向右平移的距离。"],
  ["2","\\theta","Angle between the two center rays.","从圆心指向两块中心的射线夹角。"],
  ["3456","D","Radius to a side-facing center, $2h(3-R)$.","平边朝外的那一块的中心距 $2h(3-R)$。"],
  ["345","q","Offset $h-D/2$ governing the contact projection.","接触投影中出现的差 $h-D/2$。"],
  ["34","A","Largest allowed horizontal coordinate at a given height $y$.","中心高度为 $y$ 时允许的最大横坐标。"],
  ["346","f","Pointer angle from a side normal in the local frame.","选定的指针与局部横轴所成的角。横轴沿边的法线。"],
  ["345","K","Positive slope magnitude $12q/\\pi$ for angles in radians.","以弧度计角时，线性上界的斜率绝对值 $12q/\\pi$。"],
  ["456","b_i","Smallest signed projection of tile $i$ on its own normal.","第 $i$ 块沿自己那根法线的最小有向投影。"],
  ["456","s_i","Angle between the pointer and that normal.","这根法线与相应指针的夹角。"],
  ["56","\\delta","Smaller angle between two pointers.","两根指针之间的较小角。"]
 ],
 5:[
  ["124","A","Circumradius of the central pentagon.","中央正五边形的外接圆半径。"],
  ["1234","h","Center-to-edge distance $\\sqrt3/2$ for a hexagon.","正六边形的中心到边的距离 $\\sqrt3/2$。"],
  ["1246","D","Distance to a hexagon center in the fivefold construction.","五重对称构型中六边形中心到圆心的距离。"],
  ["16","R","Radius of the enclosing disk in this construction.","这个构型的外接圆半径。"],
  ["24","s","Angle between a pointer and a separating normal.","一根指针与对应分离法线的夹角。"],
  ["2","b(s)","Minimum signed projection of the model tile on that normal.","模型中的单块沿该法线的最小有向投影。"],
  ["35","y","Center height in the tile’s local coordinate frame.","单块局部坐标系中，中心的纵坐标。"],
  ["3456","f","Corrected pointer angle in that local frame.","局部坐标系中的指针修正角。"],
  ["35","\\rho","Half-angle variable $\\tan(f/2)$.","半角变量 $\\tan(f/2)$。"],
  ["2456","B","An upper bound on a tile’s minimum projection.","单块最小投影的一个上界。"],
  ["46","\\delta","The angular gap between neighboring pointers.","相邻两根指针的角隙。"],
  ["5","u","Local coordinate rescaled to $[0,1]$ on one interval.","把当前小区间缩放到 $[0,1]$ 得到的坐标。"],
  ["5","b_i","Bernstein coefficients for the polynomial being checked.","当前待检多项式的伯恩斯坦系数。"]
 ],
 10:[
  ["15","R","The candidate disk radius $3/\\sqrt2$.","待证最优的半径 $3/\\sqrt2$。"],
  ["125","L","The coordinate limit $(\\sqrt{17}-1)/2$.","中心沿轴移动的坐标上限 $(\\sqrt{17}-1)/2$。"],
  ["1","b","Absolute height of a top or bottom slider.","上方或下方滑块的纵坐标绝对值。"],
  ["1","t_i","The four middle centers’ horizontal coordinates, in order.","中排四个中心从左到右的横坐标。"],
  ["235","d","Distance from the tile center to the disk center.","方块中心到圆心的距离。"],
  ["234","r","Test circle radius $\\sqrt{1+1/\\sqrt2}$.","测试圆的半径 $\\sqrt{1+1/\\sqrt2}$。"],
  ["235","x,y","Folded center coordinates, $x\\ge y\\ge0$.","沿方块的边取轴，折叠后使中心满足 $x\\ge y\\ge0$。"],
  ["345","I","Number of inner tiles, those with $d\\lt1$.","内块数，条件是 $d\\lt1$。"],
  ["345","K","Number of inner tiles with $x\\lt0.80657$.","内块中另满足 $x\\lt0.80657$ 的窄类块数。"],
  ["4","a,b,c","Numbers of outer markers in the three gaps.","三个角隙里分别有几枚外块标记。"],
  ["4","m","Number of markers in one gap.","当前角隙的标记数。"]
 ],
 11:[
  ["145","R","Radius fixed by the model’s contact equations.","模型接触方程确定的半径。"],
  ["15","y_7","Vertical position of the sliding square’s center.","第七块可滑动方块中心的纵坐标。"],
  ["15","L_7,U_7","Lowest and highest positions of that center in the model.","模型中这个中心的最低与最高位置。"],
  ["1","p,q","Components of the separating unit normal for tiles 7 and 8.","第七与第八块之间分离线的单位法向量分量。"],
  ["23","k","Number of tiles whose centers are at distance strictly less than one from the disk center.","中心到圆心距离严格小于一的方块数。"],
  ["2","W_1,W_2,W_3","Three sets of weights. Each has a separate budget.","三套权重，每套单独限制总分。"],
  ["23","a,b,c","Counts between successive cuts when there are three inner tiles.","有三块内块时，三道角隙内各自的外块数。"],
  ["3","224,\\;233","Shorthand for the counts $(2,2,4)$ and $(2,3,3)$.","分别是 $(2,2,4)$ 与 $(2,3,3)$ 两种计数的简写。"],
  ["4","u","Tangent of half the rotation angle.","旋转角一半的正切值。"],
  ["4","c,s","Cosine and sine of the full angle.","原角的余弦与正弦。"],
  ["4","T","An iteration map. A solution is a fixed point of this map.","迭代映射。要找的解是它的不动点。"],
  ["5","r","Actual radius available to a competitor.","竞争构型实际可用的半径。"],
  ["5","\\Delta","Change in squared radius divided by $2R$.","半径平方的增量除以 $2R$。"],
  ["5","m","Maximum tracked deviation, excluding the sliding height.","受控偏差的最大值，滑块高度不计入。"]
 ],
 12:[
  ["12345","O","The disk center, the point $(0,0)$.","圆心，即点 $(0,0)$。"],
  ["13","0","The number zero. Radii start here.","数字零，也是半径的起点。"],
  ["1234","Q","One closed unit square.","一块闭的单位正方形。"],
  ["1235","k","Number of centers with $d\\le1$. Here $d$ is distance to $O$.","中心距 $d\\le1$ 的块数。$d$ 是中心到圆心的距离。"],
  ["12","\\chi","One if $d\\le1$, zero otherwise.","若 $d\\le1$ 则为一，否则为零。"],
  ["14","\\Omega","Allowed centers after aligning the axes with the square and folding by symmetry.","坐标轴沿着方块的边，再作对称折叠后，允许的中心位置。"],
  ["24","F","The first score, a weighted sum of angles.","第一组得分，由多条圆上的角度加权而成。"],
  ["2","p_r","Fraction of the circle inside $Q$, equal to $A_r/(2\\pi)$.","在 $Q$ 内的圆周比例，等于 $A_r/(2\\pi)$。"],
  ["2","M,E","Total angular score available and the budget for the three bonuses, in radians.","圆周得分上限与三块补分之和，都按弧度计。"],
  ["3","A_s","Angle covered on the circle of radius $s$, in radians.","半径为 $s$ 的圆周被占去的角度，单位是弧度。"],
  ["3","D_r","Area inside both the disk of radius $r$ and $Q$.","半径 $r$ 的圆盘与 $Q$ 的公共面积。"],
  ["34","G","Second score, combining arcs and areas.","第二组得分，由圆周项与面积项合成。"],
  ["345","P,T","Folded centers $(1/2,1/2)$ and $(3/2,1/2)$ in the cross.","十字中两类方块折叠后的中心 $(1/2,1/2)$ 与 $(3/2,1/2)$。"],
  ["34","\\alpha,\\beta","The scores $G(P)$ and $G(T)$, respectively.","依次为 $G(P)$ 和 $G(T)$。"],
  ["4","\\delta","Margin to maximize in the sampled linear program.","在样本线性规划中想尽量增大的余量系数。"],
  ["4","X(y)","Rightmost legal center coordinate at height $y$.","高度 $y$ 确定时，中心横坐标的最大值。"],
  ["4","O(h^2)","A remainder bounded in magnitude by $Ch^2$ near zero for some constant $C$.","零附近绝对值不超过某个常数乘 $h^2$ 的余项。"],
  ["5","C","The union of the twelve squares forming the cross.","十字构型中十二块方块的并集。"],
  ["5","s","The shortest square side in the unit disk variant.","换成单位圆盘时，最小方块的边长。"]
 ]
};
function ProofReadings(ui,page){
 const {n,step,full}=page;
 const {t,link,paperRoot,lean,icon,url}=ui;
 const src={4:'four-hexagons/paper/',5:'five-hexagons/paper/',10:'ten-squares/paper/',11:'eleven-squares/papers/eleven/',12:'twelve-squares/paper/'}[n];
 const sources={
  4:[['67-80'],['91-104','166-185'],['106-134','145-164'],['135-165','186-276'],['166-185','279-309'],['279-324']],
  5:[['69-102'],['157-180'],['110-156','181-230'],['181-199','232-261'],['284-339','342-404','406-462','464-527'],['232-283']],
  10:[['51-100','705-710'],['141-203','204-241'],['243-286','287-336'],['393-440','442-498','569-621'],['624-659','660-717']],
  11:[['local11:23-33','local11:92-132'],['radial:1-80','angles:16-36','angles:183-217'],['case224:1-38','angles:55-76','graph:662-710','formal:105-115'],['local11:23-92','formal:47-104'],['formal:1-23','formal:117-155','stability:1-87']],
  12:[['44-78','96-121'],['111-153','206-219','448-457'],['111-163','220-269'],['239-269','351-409','410-446','487-526','529-566'],['165-181','184-199']]
 }[n][step-1];
 const archive=sources.map(s=>{
    const [id,part]=s.includes(':')?s.split(':'):['main',s];
    return link(paperRoot+src+id+'.tex#L'+part.replace('-','-L'),id+'.tex · '+part.replace('-','–'));
 }).join(' ');
 const extra=n===12&&(step===2||step===3||step===4)?[link(paperRoot+'twelve-squares/checks/weights.py','weights.py'),link(paperRoot+'twelve-squares/checks/replay.py','replay.py')].join(' '):n===10&&(step===3||step===5)?link(lean(n)+'README.md#L31-L38',t('The Lean count','Lean 计数不等式')):n===10&&step===4?link(lean(n)+'THREE.md',t('Lean case split','Lean 的分支划分')):n===5&&step===5?link(paperRoot+'five-hexagons/checks/check_five.py','check_five.py'):'';
 const pageData=(n<10?ReadHexagons:ReadSquares)(t,n,step);
 const [heading,sections,question,solution]=pageData;
 extendReasoning(t,n,step,sections);
 const technique=({'5/2':'shadows','10/2':'split','12/4':'common'})[n+'/'+step];
 const widget=(n===11&&step===3)?'boxes':(n===12&&step===3)?'density':(n===5&&step===5)?'weights':(n===10&&step===4)?'cyclic':(n===4&&step===6)?'offsets':'';
 const part=full?'part-'+step:'derive';
 const sectionURL=(full?url('proof',n,'guide')+'/'+step:url('proof',n,step)+'/derive')+'/';
 const index=`<details class="step-map"><summary>${t('Jump to a section','跳到本步的某一段')} <span>${sections.length}</span></summary>
   <div>${sections.map(([title],i)=>`<a href="${sectionURL}${i+1}"><span>${i+1}</span> ${title}</a>`).join('')}</div></details>`;
 const render=([title,paragraph,math,then,example],i)=>`<li>
   <span class="line-id" aria-hidden="true">${i+1}</span>
   <div><h3 id="scene-${part}-${i+1}" tabindex="-1">${title}</h3><p>${paragraph}</p>
   ${math?`<div class="walk-math">${DiskMath.block(math)}</div>`:''}
   ${then?`<p>${then}</p>`:''}${example?`<div class="lesson-extra" data-extra="${example}"></div>`:''}</div></li>`;
 const terms=notationByProblem[n].filter(([steps])=>steps.includes(String(step)));
 const key=`<details class="notation"${window.matchMedia('(min-width:801px)').matches?' open':''}>
 <summary>${t('Notation for this step','本步符号表')}</summary><dl>
 ${terms.map(([,expr,en,zh])=>`<div><dt>${DiskMath.inline(expr)}</dt><dd>${t(en,zh)}</dd></div>`).join('')}
 </dl><a class="key-back" href="${sectionURL.slice(0,-1)}">↑ ${t('Section list','本步目录')}</a></details>`;
 const html=`<div class="walk-brow"><span class="kicker">${t('Derivation','逐步推导')}</span>
 <span class="route-label">${t(n+(n<10?' hexagons':' squares'),n+(n<10?' 块正六边形':' 块正方形'))}　 /　${t('Step ','第 ')}${step}${t('',' 步')}</span></div>
 <h2 id="walk-heading${full?'-'+step:''}">${heading}</h2>
 ${index}
 <div class="walk-layout"><ol class="walk-lines">${sections.map(render).join('')}</ol>
 <div class="walk-rail">${technique?'<div class="inline-stage lesson-stage"></div>':''}${widget?`<div id="mini-lab" data-topic="${widget}"></div>`:''}
 <aside class="checkpoint"><h3>${t('Try it on paper','自己算一步')}</h3><p>${question}</p>
  <details><summary>${t('Compare your reasoning','核对思路')}</summary><p>${solution}</p></details></aside>
 <div class="source-slip"><span>${icon('document',17)} ${t('Follow the argument in the source','对照原文')}</span>${archive} ${extra}</div>${key}</div></div>`;
 return {html,bind(){
   const section=ui.$(full?'#scene-part-'+step:'#scene-derive');
   const map=ui.$('.step-map',section);
   map.addEventListener('click',e=>{if(e.target.closest('a')&&!(e.ctrlKey||e.metaKey||e.shiftKey))map.open=false});
   if(widget)WorkExample(ui,widget);
   if(technique)MethodLesson(ui,ui.$('.inline-stage',section),technique,true);
   ui.all('[data-extra]',section).forEach(node=>EvidenceLab(ui,node));
 }};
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
     const area=$('.mini-report',panel);area.innerHTML=fn(k);DiskMath.update(area);
   }
   bs.forEach((b,j)=>b.onclick=()=>select(j));select(i);
 };
 const line=(eq,body)=>`<div class="side-math">${eq}</div><p>${body}</p>`;
 if(kind==='boxes'){
   const widths=[1,2,4,8,16];
   draw(t('An interval test','把区间切细一点'),t('Can $x(1- x)$ reach $\\tfrac{1}{3}$ on $[0, 1]$? Choose the number of intervals.','当 $x$ 在 $[0,1]$ 中，$x(1- x)$ 能达到 $\\tfrac{1}{3}$ 吗？试试切成不同的份数。'),widths,1,i=>{
     const m=widths[i],top=Array.from({length:m},(_,j)=>(j+1)*(m-j)/(m*m));
     const unresolved=top.filter(x=>3*x>=1).length;
     const plot=top.map((u,j)=>`<rect x="${14+j*288/m}" width="${288/m}" y="${132-u*120}" height="${u*120}" fill="${u>=1/3?'#f8ca7b':'#8bd7c9'}" stroke="white" stroke-width="1.4"/>`).join('');
     return `<svg class="interval-graph" viewBox="0 0 346 158" aria-hidden="true">${plot}
     <path d="M14 132 Q158 72 302 132" fill="none" stroke="#1b4dbc" stroke-width="2.8"/>
     <path d="M12 92H307" fill="none" stroke="#82410b" stroke-width="1.8" stroke-dasharray="4 3"/>
     ${DiskMath.plot(323,97,'\\tfrac13',44,19)}<text x="10" y="151">0</text><text x="296" y="151">1</text></svg>`+
     line(t('Largest bound ','最大上界 ')+Math.max(...top),unresolved?t(unresolved+' intervals still need checking. Each bar is $b(1- a)$ on $[a,b]$.','还有 '+unresolved+' 段不能排除。每根柱子表示这段 $[a,b]$ 上的上界 $b(1- a)$。'):t('Every upper bound is below $\\tfrac{1}{3}$. The intervals cover all $x$, including endpoints.','全部上界都小于 $\\tfrac{1}{3}$。每个 $x$ 都在某一段里，包括端点。'));
   });
 }else if(kind==='density'){
   const radii=[18,95,97,98,99,105,110,112,113,114],c=[3738938098,76935855,191269751,-239953142,32624977,-265679889,300520443,-144343689,-8279523065,13368422375];
   draw(t('Add the disk weights','把圆盘权重加起来'),t('Select a radius $s$. Which disks with weights $c_{r}$ cover the point?','任选半径 $s$。带有权重 $c_{r}$ 的圆盘里，哪些能盖住这一点？'),['0.98','1.12','1.13','1.14','1.15'],2,i=>{
     const start=[98,112,113,114,115][i],active=c.filter((_,j)=>radii[j]>=start),sum=active.reduce((a,b)=>a+b,0);
     return line(DiskMath.inline('10^{10}w('+(start/100).toFixed(2)+')='+sum.toLocaleString('en-US')),t('Include $r\\ge s$. There are ','取 $r\\ge s$ 的项。这里包括 ')+active.length+t(' terms. A negative coefficient is allowed if the sum stays nonnegative.',' 项。单项可以为负，只要合计的密度非负。'));
   });
 }else if(kind==='weights'){
   const u=[0,.25,.5,.75,1];
   draw(t('A smaller Bernstein example','先算一个二次例子'),t('Take coefficients $1, 0, 2$. How does the value change with $u$?','取系数 1、0、2。改变 $u$，看看加权平均如何变化。'),['0','$\\tfrac{1}{4}$','$\\tfrac{1}{2}$','$\\tfrac{3}{4}$','1'],2,i=>{
     const x=u[i],w=[(1-x)**2,2*x*(1-x),x**2];
     return line(DiskMath.inline('p('+x+') = '+(w[0]+2*w[2])),t('Weights ','三个权重为 ')+DiskMath.inline(w.join(' + ')+' = 1')+t('. Only the first and last contribute.','。中间一项系数为零，只有首尾对函数值有贡献。'));
   });
 }else if(kind==='cyclic'){
   draw(t('Which counts are equivalent?','哪些分组算同一种？'),t('Split seven outer positions between three cuts.','七个外圈位置分给三道间隙。'),t(['Ordered','Rotate','Also reflect'],['保留顺序','允许轮换','再允许翻转']),1,i=>{
     const sets=new Set();
     for(let a=0;a<=7;a++)for(let b=0;b<=7-a;b++){
       const z=[a,b,7-a-b],rots=z.map((_,k)=>z.slice(k).concat(z.slice(0,k)).join(''));
       sets.add(i===0?rots[0]:i===1?rots.sort()[0]:z.sort().join(''));
     }
     return line(sets.size+t(' patterns',' 种分组'),[t('Two dividers in a row of seven dots give $\\binom{9}{2}$.','在七个点中插入两根隔板，有 $\\binom{9}{2}$ 种。'),t('The Lean reduction uses cyclic symmetry. Seven is not divisible by three, so each orbit has three members.','Lean 这一步只用循环对称。七不能被三整除，每一组循环等价类都有三个成员。'),t('For triples, rotations and reflections generate all permutations. The paper lists these eight.','三项的轮换和翻转生成全部排列，论文列出这八类。')][i]);
   });
 }else if(kind==='offsets'){
   draw(t('Find a neighbor','给它找一个邻居'),t('A flat side uses $60^\\circ$. A tip uses $30^\\circ$. Which pair gives equality?','平边用去 $60^\\circ$，尖角用去 $30^\\circ$。哪一对能取等？'),t(['Two sides','Mixed','Two tips'],['平边配平边','一边一角','尖角配尖角']),1,i=>{
     return line(['$60^\\circ+ 60^\\circ= 120^\\circ$','$60^\\circ+ 30^\\circ= 90^\\circ$','$30^\\circ+ 30^\\circ= 60^\\circ$'][i],[t('Too large for the projection inequality.','超过投影不等式允许的上限。'),t('Exactly $90^\\circ$. This forces the next type too.','恰好 $90^\\circ$。下一块的类型也就被确定了。'),t('The ray gap would be at least $120^\\circ$. Four gaps could no longer fit.','指针至少要隔 $120^\\circ$，四段加起来就超出一周。')][i]);
   });
 }
}
