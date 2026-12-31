'use strict';
/* A single printable chapter sequence. The figures and compact derivations
   read from the same lesson records as the explorer. */
function WalkThrough(ui,page){
 const {main,t,url,counts,icon}=ui,{n}=page;
 const route=url('proof',n,'guide'),total=n<10?6:5;
 const entry=PackingCatalogue.catalogue(ui).flatMap(g=>g.items).find(e=>e.n===n&&e.geometry===(n<10?Hex:Pack));
 const {geometry:g,radius:r,free,name}=entry;
 const data={
  4:[
   t('Why must a side meet a tip?','为什么平边与尖角必须交替？'),
   t('Let four regular hexagons of side one turn freely. A square of four centers almost works as a proof, until we ask whether tilting can buy more space. To answer that we track one vertex of each piece and account for the angle between neighbors.','四块边长为一的正六边形可以自由旋转。把四个中心放在正方形的顶点，很容易画出候选图。真正的问题是稍微倾斜几块，能不能把圆再缩小？为此每块要选一个顶点，跟踪相邻两块在圆心处占去的角度。'),
   t(['A candidate','Mark a vertex','Project a pair','Pay for tilt','Add the gaps','Read equality'],['候选图','标记顶点','两块投影','倾斜代价','角隙求和','读出等号'])],
  5:[
   t('Why not space all five evenly?','为什么不能只看五等分？'),
   t('Five regular hexagons of side one suggest five gaps of $72^\\circ$. A competitor need not respect this symmetry. We will find an inequality for each neighboring pair whose error terms cancel around the circle, then show how its curved part can be checked with rational arithmetic.','五块边长为一的正六边形，让人自然想到五个 $72^\\circ$ 的间隙。别的摆法未必遵守这种对称性。先找一条能沿圈消去误差的相邻不等式，再看怎样把其中的曲线估计化成有理数运算。'),
   t(['A candidate','Find neighbors','Control tilt','Cancel errors','Certify signs','Read equality'],['候选图','找到邻居','限制倾斜','误差相消','核对符号','读出等号'])],
  10:[
   t('How can the best packing still move?','最优摆法为什么还能动？'),
   t('Ten unit squares can turn independently. A ring of test points will let us count how many pieces must be near the center. Only after narrowing down those counts will we ask which positions are forced and which can slide.','十块单位正方形都能独立旋转。先用圆周上的点，限制能靠近圆心的方块数量。等到只剩少数几种内外分配，再追究哪些位置一定固定，哪些仍可滑动。'),
   t(['A candidate','Find the circle','Count pieces','Order the gaps','Recover motion'],['候选图','寻找测试圆','限制块数','排除次序','找回滑动'])],
  11:[
   t('How do we exclude a better, unseen packing?','怎样排除从未见过的更优摆法？'),
   t('For eleven unit squares the seventh square can slide vertically within a fixed interval. To prove that nothing else moves, we need two different arguments. One controls competitors throughout the disk. The other prevents tiny improvements near the candidate, where rounding could hide a real motion.','十一块单位正方形的图里，第七块的高度能在一个区间内调节。要证明其余部分都被锁住，需要两段不同的论证。先追踪整个圆盘上可能的竞争者，再进入候选图的近邻，排除小到会被舍入误差掩盖的改进。'),
   t(['A candidate','Count by radius','Cover competitors','Certify contact','Control motion'],['候选图','按半径计数','覆盖竞争者','确认接触','限制移动'])],
  12:[
   t('Why must the cross have exactly four inner squares?','为什么任何最优摆法都恰有四块在内圈？'),
   t('Start with twelve unit squares in a disk. We want a test that counts the squares whose centers are at distance at most one. One choice of weights forces at least four. A second forces at most four and determines the equality cases. The middle steps explain how to find these weights and prove they work even between sample points.','在圆盘里摆十二块单位正方形。先数中心距离不超过一的方块，记为 $k$。第一组权重迫使 $k\\ge4$。第二组迫使 $k\\le4$，还要锁定取等位置。中间会从一行线性约束开始，说明怎样找到权重，怎样证明它们在格点之间也管用。'),
   t(['Choose a count','At least four','At most four','Prove the minima','Recover the cross'],['先选计数目标','至少四块','至多四块','证明两个最小值','拼回十字'])]
 }[n];
 const chapters=Array.from({length:total},(_,i)=>ProofReadings(ui,{...page,step:i+1,full:true}));
 const s=Ink.space(r,114,130,130);
 const picture=g.original(n).map((p,j)=>Ink.poly(g.corners(p).map(s.at),'sample-tile fill-'+(free.includes(j)?'gold':n<10?['sea','sky','bay','sky','sea'][j]:n===12?(Math.hypot(...p.slice(0,2))<1?'b':'a'):['a','b','c','a','b'][j%5]))).join('');
 main.innerHTML=`<article class="wrap book">
 <div class="topline"><div class="kicker">${t('Full derivation','连读推导')} · ${name}</div>${counts('proof',n,'guide')}</div>
 <div class="book-lead"><div>
 <h1>${data[0]}</h1><p>${data[1]}</p>
 <div class="book-links"><a href="${url('story')}">${t('Start with the story','先看构型故事')}</a>
 <a href="${url('proof')}">${t('Explore step by step','按步看图解')} →</a></div></div>
 <a class="book-figure" href="${url('proof')}" aria-label="${name} · ${t('Interactive figure','交互图解')}">
 <svg viewBox="0 0 260 260" aria-hidden="true"><circle cx="130" cy="130" r="114" fill="white" stroke="currentColor" stroke-width="2"/>${picture}</svg>
 </a></div>
 <nav aria-label="${t('Contents','推导目录')}" class="book-contents">${data[2].map((label,i)=>`<a href="${route}/${i+1}"><b>${i+1}</b>${label}</a>`).join('')}</nav>
 ${chapters.map((part,i)=>`<section class="walk" id="scene-part-${i+1}" tabindex="-1" aria-labelledby="walk-heading-${i+1}">
 ${part.html}
 <div class="book-end"><a href="${route}">↑ ${t('Contents','回到目录')}</a><a href="${url('proof',n,i+1)}">${t('See this diagram','查看本步图解')} →</a></div>
 </section>`).join('')}
 <div class="after-walk"><a href="${url('story')}">${t('Back to the story','返回构型故事')}</a>
 <a class="button primary" href="${url('verify')}">${icon('document',17)} ${t('Verification record','查看核验记录')}</a></div>
 </article>`;
 chapters.forEach(part=>part.bind());
}
