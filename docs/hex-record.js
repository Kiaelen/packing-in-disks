'use strict';
function HexVerify(ui,{n}){
 const {main,icon,t,url,counts,link,lean,paper,paperRoot,num,radius,nine,vlt,repo}=ui;
 const src=lean(n),dir=paperRoot+(n===4?'four':'five')+'-hexagons/';
 const original=dir+'lean/'+(n===4?'Four':'Five')+'Hexagons.lean';
 const target=src+'Solution.lean#L'+(n===4?'130':'157');
 const arena=paperRoot+'arena/certificates/hexincir-'+n+'-optimal.certificate.json';
 const workflow=repo+'/actions/runs/'+(n===4?'52079128452':'52079133578');
 const combined='https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/52087392804';
 const entry='https://packingarena.pages.dev/hexincir/#'+n;
 const action=(href,label,i)=>link(href,icon(i,18)+label,'class="button quiet"');
 const radiusText=n===4?'\\frac{21-\\sqrt{145}}4':'\\sqrt{\\frac72+\\frac{\\sqrt5}{10}+\\sqrt{3+\\frac6{\\sqrt5}}}';
 const text=n===4?t('Four unit regular hexagons fit. A fifth cannot fit at this radius. Every minimizer has the same alternating side and tip pattern, up to a common symmetry and a relabeling.','在这个半径下能装四块边长为一的正六边形，装不下第五块。除整体对称和重新编号外，所有最优解都是同一幅平边、尖角交替的构型。'):t('Five unit regular hexagons fit. A sixth cannot fit at this radius. Every minimizer surrounds a regular pentagon of side one, up to a common symmetry and a relabeling.','在这个半径下能装五块边长为一的正六边形，装不下第六块。除整体对称和重新编号外，最优解只有这一种，它在中间围出一个边长为一的正五边形。');
 main.innerHTML=`<div class="wrap records">
 <div class="topline"><div class="kicker">${t('Verification','核验记录')}</div>${counts('verify',n)}</div>
 <section class="record-panel">
 <div class="record-copy">
  <h1>${t('What was checked?','哪些结论经过了核验？')}</h1>
  <div class="math result-r">${DiskMath.block(['H_'+n+'='+radiusText,'\\phantom{H_'+n+'}\\approx '+num(n,10)])}</div>
  <p class="evidence-desc">${text}</p>
  <div class="proof-links">${action(paper(n),t('Paper · PDF','论文 · PDF'),'document')}${action(src+'Challenge.lean',t('Lean statements','Lean 命题'),'data')}${action(target,t('Lean proof','Lean 证明'),'data')}</div>
 </div>
 <a class="record-figure" href="${url('proof')}" aria-label="${t('Explore this proof','进入证明导览')}">${HexArt.mini(n)}<span>${t('Explore this proof','进入证明导览')}</span></a></section>
 <div class="date-note">${t('Evidence snapshot · 31 December 2026','核验记录快照 · 2026 年 12 月 31 日')} · ${link(src+'Solution.lean','Lean fe2d0786')}</div>
 <dl class="facts">
  <div><dt>${t('Formal statements','形式化命题')}</dt><dd>${t('The joint submission has three targets for each count. These cover the least radius, exact capacity at that radius and uniqueness of the optimal packing. Compare the definitions of containment and disjoint interiors with the statements.','四块和五块一起提交，每题三个目标，分别是最小半径、该半径下的精确容量和最优构型唯一性。可对照圆盘包含、内部不相交的定义和相应命题。')}
   ${link(src+'comparator.json',t('Comparison settings','比较器配置'))}</dd></div>
  <div><dt>Palomar</dt><dd>${t('The joint machine check passed all six targets at this revision.','该版本的联合机器核验已通过全部六个目标。')} ${link(combined,t('View the joint run','查看联合运行'))}</dd></div>
  <div><dt>Packing Arena</dt><dd>${t('The signed certificate here covers the optimal radius. The capacity and uniqueness statements are in the Lean submission.','这里的签名证书覆盖最优半径。精确容量与唯一性命题可在 Lean 提交中查看。')} ${link(arena,t('Certificate','证书'))} · ${link(workflow,t('Run','运行记录'))} · ${link(entry,t('Table','题表'))}</dd></div>
  <div><dt>${t('Reproduction','复现')}</dt><dd>${link(original,t('Original Lean proof','原始 Lean 证明'))} · ${link(dir+'verification.txt',t('Kernel replay log','内核重放日志'))} · ${link(paperRoot+'VERIFICATION.md',t('Verification guide','核验指南'))}
  ${n===5?`<p>${t('The 17 rows in the interactive check use the rational coefficients from the','互动图里的 17 行有理系数来自')} ${link(dir+'checks/check_five.py',t('polynomial checker','多项式检查程序'))}${t('. Move the parameter in the','。可在')} <a href="${url('proof',5,5)}">${t('Bernstein diagram','Bernstein 图')}</a>${t(' to see the weights change.','中拖动参数查看权重。')}</p>`:''}</dd></div>
 </dl>
 <div class="method-note"><h2>${t('Reading the evidence','怎样解读这些记录')}</h2>
 <p>${t('The diagrams compute with floating-point coordinates. A near contact in the playground is an illustration. The proofs concern exact real numbers. A successful machine check does not establish historical priority or peer review.','网页用浮点坐标绘图。自由实验中看似接触的两块只是数值示意。证明中的命题使用精确实数。机器核验通过也不能据此认定首创或已通过同行评审。')}</p></div>
 <section class="credit-block"><h2>${t('Sources & credits','来源与致谢')}</h2>
 <p>${link('https://erich-friedman.github.io/packing/hexincir/',t('Erich Friedman’s catalogue','Erich Friedman 的题表'))} ${t('credits Maurizio Morandi with both arrangements in March 2026. The proofs develop the angular separation idea used in','将 2026 年 3 月的这两种构型归于 Maurizio Morandi。这两篇证明发展了方向分离的想法，参见')} ${link(vlt+'prior-work.md',t('The-Anh Vu-Le’s square-packing work','The-Anh Vu-Le 关于正方形装填的工作'))}${t('.','。')}</p>
 <p>${t('The visual format was inspired by','交互叙事形式受到')} ${link(nine,t('Nine Squares in a Circle','《圆内放九块正方形》'))} ${t('by Roy Sadaka and Astra. The diagrams here use the coordinates in the two hexagon papers.','（Roy Sadaka 与 Astra）的启发。本站图形由两篇正六边形论文的坐标绘制。')}</p>
 <p>${link('https://github.com/Kiaelen','Kiaelen')} ${t('directs and maintains the project. OpenAI Codex agents developed the arguments, formal proofs, manuscripts and this interactive essay.','负责项目方向与维护。OpenAI Codex agents 完成论证、形式化证明、论文与本互动讲解。')}</p>
 <details class="font-note"><summary>${t('Typefaces and licenses','字体与许可')}</summary><p>${[['Source Serif 4','sourceserif4'],['DM Sans','dmsans'],['Caveat','caveat']].map(([name,id])=>link('fonts/'+id+'-OFL.txt',name+' · OFL')).join(' · ')}</p></details>
 </section></div>`;
}
