'use strict';
function VerifyPage(ui,{n}){
const {main,icon,t,url,counts,link,lean,paper,paperRoot,num,radius,nine,vlt,repo}=ui;
const src=lean(n),root=paperRoot+'VERIFICATION.md',g=t('README','zh');
const arena='https://minmaxarena.com/en/problems/tilted-squares-in-circle/p05-n'+n+'-v2';
const certificate=paperRoot+'arena/certificates/squincir-'+n+'-optimal.certificate.json';
const run='https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/'+({10:'52442244499',11:'52759012078',12:'52090664229'})[n];
const code=src.split('/blob/')[1].slice(0,8);
const total={10:5,11:10,12:6}[n];
const facts={
 10:t('Four corner squares anchor the packing. Two independent heights and four ordered horizontal positions describe all remaining freedom. The disk holds ten squares at this radius.','四块角方块固定骨架。两项独立的高度和四个有序的横坐标给出所有剩余的自由度。在这个半径下，容量恰为十。'),
 11:t('A root isolated in a rational box determines the radius. After a common symmetry and relabeling, one height ranges over a closed interval. Capacity is eleven until the radius reaches $\\sqrt{5}$.','一个在有理区间盒内隔离出的根确定半径。经过整体对称变换和重新编号之后，一个高度可在闭区间内变化。从这一半径起到 $\\sqrt{5}$ 之前，容量恰为十一。'),
 12:t('All optimal packings are the same cross up to rotation and relabeling. At this radius no thirteenth square fits.','忽略整体旋转和重新编号，所有最优构型都是同一个十字。在这个半径下无法加入第十三块。')
};
const action=(href,label,i)=>link(href,icon(i,18)+label,'class="button quiet"');
const history='https://erich-friedman.github.io/packing/squincir/';
const baseNote='https://github.com/vltanh/lean4-squares-in-circles/blob/';
const coordinates='https://github.com/Darkstorme697/PackingArena-Verify/blob/5b9f3a58bb93c87f344bbee1ffcfce59f6cd5ced/data/records/squincir/11.json';
const reproduction=link(root+'#replaying-the-eleven-square-lean-proof',t('Local logs and replay steps','本地日志和重放步骤'));
const math=n===10?'=\\frac{3}{\\sqrt2}':n===12?'=\\sqrt5':'';
main.innerHTML=`<div class="wrap records">
 <div class="topline"><div class="kicker">${t('Verification','核验记录')}</div>${counts('verify',n)}</div>
 <section class="record-panel">
  <div class="record-copy">
    <h1>${t('What was checked?','哪些结论经过了核验？')}</h1>
    <div class="math result-r">${DiskMath.block('R_{'+n+'}'+math+'\\allowbreak \\approx '+num(n,10))}</div>
    <p class="evidence-desc">${facts[n]}</p>
    ${n===11?`<details class="isolated"><summary>${t('See the rigorous 60-decimal interval','查看严格的六十位小数区间')}</summary>
     <p>${DiskMath.block('d\\lt R_{11}\\lt d+10^{-60}')}</p>
     <code>d = 2.213866846133286448840042886874505350034675067281832371153615</code>
     ${link(paperRoot+'eleven-squares/papers/eleven/formal.tex',t('Paper, formal result','论文中的形式化结果'))}
    </details>`:''}
    <div class="proof-links">${action(paper(n),t('Paper · PDF','论文 · PDF'),'document')}${action(src+'Challenge.lean',t('Lean statements','Lean 命题'),'data')}${action(src+'Solution.lean',t('Lean proof','Lean 证明'),'data')}</div>
  </div>
  <a class="record-figure" href="${url('proof')}" aria-label="${t('Explore this proof','进入证明导览')}">${Ink.mini(n)}<span>${t('Explore this proof','进入证明导览')}</span></a>
 </section>
 <div class="date-note">${t('Evidence snapshot · 31 December 2026','核验记录快照 · 2026 年 12 月 31 日')} · ${link(src+'Solution.lean','Lean '+code)}</div>
 <dl class="facts">
  <div><dt>${t('Formal statements','形式化命题')}</dt><dd>
    ${t('The selected revision has '+total+' target theorems. Compare the statements and their definitions with the solution at the same commit.','这个版本有 '+total+' 个目标定理。可对照同一提交下的命题、依赖定义与解答。')}
    ${link(src+'comparator.json',t('Comparison settings','比较器配置'))}
    ${n===11?`<p>${t('Locally, Lean’s default kernel and con-ron both accepted the same export of 163,384 declarations including dependencies. The statement comparison also rejected nine intentionally changed inputs.','在本地，Lean 默认内核与 con-ron 接受了同一份含依赖共 163,384 条声明的导出文件。命题比较也拒绝了九份故意修改的对照输入。')} ${reproduction}</p>`:''}
  </dd></div>
  <div><dt>${t('Palomar machine run','Palomar 机器核验')}</dt><dd>
   <strong class="${n===11?'attention':'accepted'}">${n===11?t('Inconclusive.','尚无结论。'):t('Passed.','通过。')}</strong>
   ${n===11?t('The comparison and the default kernel succeeded. The second kernel ran out of time on Palomar. Its external run remains inconclusive even though both local checks finished.','命题比较和默认内核通过。Palomar 的第二内核超时。虽然两项本地检查均已完成，这次外部运行仍然没有通过结论。'):t('The linked run checked the '+total+' selected Lean theorems.','该次运行核验了选定的 '+total+' 个 Lean 定理。')}
   ${link(run,t('Run report','运行记录'))}
  </dd></div>
  <div><dt>Packing Arena</dt><dd>${n===11?t('The linked record has no signed certificate for eleven squares.','所引记录没有十一块的签名证书。'):link(certificate,t('Signed radius certificate','半径签名证书'))+' '+t('covers the least radius in the Arena model. Classification and capacity have separate proofs.','覆盖 Arena 模型中的最小半径。分类和容量分别有独立证明。')} ${link(root+'#certificates-and-records',t('Evidence index','核验索引'))}</dd></div>
  <div><dt>MinMax Arena</dt><dd>${link(arena,t('Problem P05, ','P05 题，')+DiskMath.inline('n='+n))} ${t('fixes the disk radius at one and maximizes the shortest side. Its optimum is the reciprocal of the radius here. At equality every side has this length.','固定圆盘半径为一，最大化最短边长。它的最优值是这里最小半径的倒数。达到最优时，每块的边长都等于这个值。')}</dd></div>
 </dl>
 <div class="method-note"><h2>${t('Reading the evidence','怎样解读这些记录')}</h2>
  <p>${t('The animations use rounded coordinates. A valid drawing gives an upper bound once its coordinates are checked rigorously. The global lower bound requires an argument for all possible centers and rotations. Machine checks address the specified statements. No human peer review or priority claim is implied.','动画使用舍入坐标。严格核对坐标后，可行摆法能给出上界。全局下界需要覆盖所有可能的中心和朝向。机器核验只针对指定命题。这里没有主张已经过人工同行评议或拥有首创权。')}</p>
  <p>${link(repo+'/blob/main/VERIFICATION.md',t('Latest repository record','仓库最新核验记录'))} · ${link(paperRoot+'guide/'+g+'.md',t('Illustrated guide','图文导读'))} · ${link(root+'#reproducing-the-papers',t('Reproduce the computations','复现计算'))}</p>
 </div>
 <section class="credit-block">
  <h2>${t('Sources and credits','来源与致谢')}</h2>
  <p>${link(history,t('Erich Friedman’s catalogue','Erich Friedman 的题表'))} ${t('records the arrangements by Friedman for ten and twelve $(1997)$ and Milan Kovacic for eleven $(2006)$.','记录了 Friedman 的十块和十二块构型（1997 年）以及 Milan Kovacic 的十一块构型（2006 年）。')}</p>
  <p>${t('For one through eight we link to','一至八块的证明参见')} ${link(vlt+'prior-work.md',t('The-Anh Vu-Le’s work','The-Anh Vu-Le 的工作'))}${t(', including the historical references. His notes on','及其历史文献。他对')} ${link(baseNote+'9885fcbfa8b006a29f27f4af3bc70c8cb4d23a60/research/ten/CENTER_RADIUS_REDUCTION.md',t('ten','十块'))} ${t('and','和')} ${link(baseNote+'e418e326b5c14bc17d913d120d3cb4bb80acd449/research/eleven/HANDOFF.md',t('eleven','十一块'))} ${t('describe earlier reductions and a local model.','的札记给出了较早的约化与局部模型。')}</p>
  <p>${t('The interactive format was inspired by','交互讲解形式受到')} ${link(nine,t('Nine Squares in a Circle','《圆内放九块正方形》'))} ${t('by Roy Sadaka and Astra. We drew new diagrams from the packing coordinates for this site.','（Roy Sadaka 与 Astra）的启发。本网站依据装填坐标重新绘制了图形。')}</p>
  <p>${t('The eleven-square model credits','十一块模型的起始坐标来自')} ${link(coordinates,t('Yanis Gomes’s starting coordinates','Yanis Gomes 的记录'))} (${link('https://creativecommons.org/licenses/by/4.0/','CC BY 4.0')})${t('. The figures use the normalized coordinate frame, refined root and sliding interval in the','。图中采用归一化的坐标系、细化的根和滑动区间，见')} ${link(lean(11)+'ElevenModel.lean',t('exact model','精确模型'))}${t('.','。')}</p>
  <p>${link('https://github.com/Kiaelen','Kiaelen')} ${t('directs and maintains the project. OpenAI Codex agents developed the arguments, implementations, manuscripts and this visual essay. Gemini agents contributed research, manuscript sections, verification and proof engineering. See each paper for details.','负责项目方向与维护。OpenAI Codex agents 完成论证、实现、论文和本互动讲解。Gemini agents 参与了研究、部分论文撰写、核验与证明工程。具体分工见各篇论文。')}</p>
  <details class="font-note"><summary>${t('Typefaces and licenses','字体与许可')}</summary><p>${[['Source Serif 4','sourceserif4'],['DM Sans','dmsans'],['Caveat','caveat']].map(([name,id])=>link('fonts/'+id+'-OFL.txt',name+' · OFL')).join(' · ')}</p></details>
 </section>
</div>`;
}
