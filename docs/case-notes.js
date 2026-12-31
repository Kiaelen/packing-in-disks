'use strict';
/* Insert worked intermediate steps next to the claims that use them. */
function extendReasoning(t,n,step,sections){
 switch(n+'/'+step){
  case '10/1':
   sections.splice(0,0,
    [t("What must an optimality proof control?", "什么样的下界才算证明最优？"),
     t("Our goal is a unit-side packing with no restriction on orientations. The area test alone leaves plenty of room. Even a proof that one drawing cannot be improved by moving a single square would say little about a completely different drawing.", "正方形边长都是一，方向任意。光用面积，允许的范围还很宽。即使证明图里每块单独动都不能缩小圆，也很难排除十块重新排出一个更好的构型。"),
     ["\\pi R^2\\ge10\\allowbreak \\quad\\Longrightarrow\\quad R\\ge\\sqrt{10/\\pi}\\approx1.7841"],
     t("The candidate has radius about $2.1213$. To obtain the matching lower bound we will start over with an arbitrary packing at or below that radius. The first useful clue in the drawing is the eight pieces away from the center.", "图中的候选半径约为 $2.1213$。要把下界推到这里，后面会重新从半径不超过这个值的任意摆法出发。图中的第一条线索，是离圆心较远的那八块。")]
   );
   break;
  case '10/2':
   sections.splice(4,0,
    [t("Check the missing branches", "另外两种情形怎样补齐？"),
     t("For the near pair with $x+y\\lt1$, the left side $A+uB$ is below $1/2$, while $u\\sqrt{r^2-B^2}>1/2$. For the two far edges put $w=x+y$. Here $a\\lt r$ forces $d\\ge1$ and $w\\ge1$. We need the reverse quadratic inequality since it is now the far edges that cut the arc short.", "在两条近边且 $x+y\\lt1$ 时，左边 $A+uB$ 小于 $1/2$，而 $u\\sqrt{r^2-B^2}>1/2$。到了两条远边，记 $w=x+y$。由 $a\\lt r$ 可知 $d\\ge1$，从而 $w\\ge1$。现在截短弧的是远边，需要一个反向的二次估计。"),
     ["\\arcsin(b/r)-\\arccos(a/r)\\ge\\pi/4","\\iff b-ua\\ge u\\sqrt{r^2-a^2}","a^2+b^2-2uab=\\tfrac{1-u}{2}(w+1)^2\\allowbreak +\\tfrac{1+u}{2}(x-y)^2","(x-y)^2=2d^2-w^2\\allowbreak \\ge\\max(0,2-w^2)"],
     t("Since $b>ru>ua$, squaring is safe. Substituting the last bound gives a function decreasing up to $w=\\sqrt2$ and increasing thereafter. Its minimum is $r^2/2$, precisely the needed value. Equality requires $x=y=1/\\sqrt2$. Opposite edges give equality only for a centered unit chord.", "由于 $b>ru>ua$，平方不会混入假解。代入最后的下界，得到的函数在 $w=\\sqrt2$ 之前递减，之后递增。最低值正是所需的 $r^2/2$，取等必须 $x=y=1/\\sqrt2$。对边的情形则只在单位弦关于中心射线对称时取等。")]
   );
   sections.splice(2,0,
    [t("Where did the five decimal places come from?", "五位小数的阈值从哪来？"),
     t("The inscribed disk of a square has radius $1/2$. Its center ray therefore crosses the square at testing radius $r$ if $|d-r|\\lt1/2$. The wall gives $d\\le L$. At the lower end we need $d>r-1/2$. The rational cutoff $\\eta$ lies just above it.", "单位方块包含以自己中心为圆心、半径为 $1/2$ 的圆盘。因此只要 $|d-r|\\lt1/2$，沿中心射线走到测试半径就还在方块内部。上端有外壁给出的 $d\\le L$，下端需要 $d>r-1/2$。有理阈值 $\\eta$ 就选在这个数的稍上方。"),
     ["r-\\tfrac12\\approx0.806562965\\lt\\eta=0.80657","\\{d\\ge x\\ge\\eta\\}\\ \\cup\\ \\{d\\ge1\\}","\\eta\\le d\\le L\\lt r+\\tfrac12"],
     t("The two possibilities are exactly what remains after excluding the narrow class. A hit at one point is insufficient. Next we need the size of the entire arc.", "不是窄类就必有 $x\\ge\\eta$ 或 $d\\ge1$。这一步只找到了一个交点，下面还要量出整段弧的长度。")],
    [t("Why can we read the arc from just two endpoints?", "为什么只用找两个端点？"),
     t("Put $A=x-1/2$, $B=y-1/2$, $a=x+1/2$, $b=y+1/2$. On the right semicircle write the point as $(r\\cos t,r\\sin t)$. The two near edges require $t\\ge\\arcsin(B/r)$ and $t\\le\\arccos(A/r)$. If $B$ is negative, the negative-angle portion down to that first endpoint already satisfies the left edge by the wall bound.", "记 $A=x-1/2$、$B=y-1/2$、$a=x+1/2$、$b=y+1/2$。在右半圆把点写成 $(r\\cos t,r\\sin t)$。靠近圆心的两条边要求 $t\\ge\\arcsin(B/r)$ 和 $t\\le\\arccos(A/r)$。若 $B$ 为负，由外壁上界可知从第一个端点走到零的负角部分已经满足左边限制。"),
     ["t_{\\min}=\\arcsin(B/r),\\allowbreak \\qquad t_{\\max}=\\arccos(A/r)","a\\lt r\\ \\Longrightarrow\\ \\allowbreak t_{\\min}\\gets\\max(t_{\\min},\\arccos(a/r))","b\\lt r\\ \\Longrightarrow\\ \\allowbreak t_{\\max}\\gets\\min(t_{\\max},\\arcsin(b/r))"],
     t("When $a\\lt r$ we have $x\\lt\\eta$ and hence $d\\ge1$, forcing $y>1/2$. Only positive angles remain in that case. Each far edge merely shortens one end. The resulting single interval contains the center ray. The active edges can be opposite, both near, or both far.", "当 $a\\lt r$ 时，$x\\lt\\eta$，于是 $d\\ge1$，从而 $y>1/2$。此时只需看正角，所以远边也只会截短区间的一端。最后留下包含中心射线的一整段区间。决定两端的可能是一对对边、两条近边或两条远边。")]
   );
   break;
  case '10/3':
   sections.splice(2,0,
    [t("Design the score backwards", "怎样从要排除的计数倒推得分？"),
     t("Suppose there are at least three narrow pieces and at least four inner pieces. Count three narrow, one additional inner, and six pieces at the weakest rate. Let their guaranteed scores be $C,B,A$ respectively, with $C\\ge B\\ge A$. To defeat this pattern we want the first line below. For any fixed center $q$, let $p_j(q)$ be the fraction of circle $j$ it covers.", "假设窄类至少三块、内块至少四块。按最低要求算，取三块窄类，再取一块内块，剩下六块全部按最便宜的档次算。三档保底分依次记作 $C,B,A$，其中 $C\\ge B\\ge A$。只要满足第一行就能排除这种分配。固定一个位置 $q$，记它占第 $j$ 条圆的比例为 $p_j(q)$。"),
     ["3C+B+6A>\\sum_j w_j","S(q)=\\sum_j w_j p_j(q),\\qquad w_j\\ge0","S(q)\\ge A+(B-A)\\mathbf 1_{\\{d<1\\}}\\allowbreak +(C-B)\\mathbf 1_{\\{d<1,\\,x<\\eta\\}}"],
     t("One can search on a sample by fixing $\\sum w_j$ and maximizing $3C+B+6A$. Every row is linear in the weights and the three guarantees. This explains the choice of objective. The final argument needs just the given weights and valid guarantees everywhere, irrespective of how the weights were found.", "可以在样本上固定 $\\sum w_j$，再最大化 $3C+B+6A$。每一行对权重和三档保底分都是线性的。这样就解释了目标函数该怎么选。最后的证明只需要给出的权重和处处成立的保底分，不依赖搜索的成功率。")],
    [t("A row must hold between samples too", "一行怎样管住一整片位置？"),
     t("The paper starts with a center box $[a,b]\\times[c,d']$. Every square in these local coordinates contains the common rectangle on the first line, possibly empty. In each quadrant reflect into the first one. A point $(s\\cos t,s\\sin t)$ must meet one interval in $x$ and another in $y$.", "论文把中心限制在小盒 $[a,b]\\times[c,d']$ 内。盒中所有位置的方块都包含第一行的公共矩形，它也可能为空。按象限分开，再反射到第一象限。圆上一点 $(s\\cos t,s\\sin t)$ 的横、纵坐标要同时落在各自区间中。"),
     ["[b-\\tfrac12,a+\\tfrac12]\\times[d'-\\tfrac12,c+\\tfrac12]","x\\in[l,h],\\quad y\\in[p,q],\\allowbreak \\quad F_s(v)\\allowbreak =\\arcsin\\!\\big(\\min(1,\\max(0,v/s))\\big)","I_x=[\\pi/2-F_s(h),\\,\\pi/2-F_s(l)]","I_y=[F_s(p),\\,F_s(q)]"],
     t("Cosine decreases and sine increases here. The length of $I_x\\cap I_y$ lower-bounds the angle for every center in that box. Add the four quadrant bounds and weight the circles. If the resulting lower bound is inconclusive, subdivide the center box. This procedure proves a statement about real positions.", "这里余弦递减、正弦递增。取 $I_x\\cap I_y$ 的长度，就给出了对盒中每个中心都有效的角度下界。合计四个象限，再按圆周权重相加。如果下界还不够强，就把中心盒细分。这才能证明关于所有实数位置的命题。")]
   );
   break;
  case '10/4':
   sections.splice(3,0,
    [t("How can a program reject an entire pattern?", "程序凭什么一次丢掉一种分组？"),
     t("A candidate must satisfy every necessary separation inequality. For example, two inner center boxes with upper radial bounds $d_i^+$ and $d_j^+$ can be rejected when their sum is below one. The inscribed disks have diameter one. No choice of directions can repair that distance.", "候选必须满足每一条必要的分离条件。举个最简单的例子，两个内块中心盒到原点的距离上界分别为 $d_i^+$ 和 $d_j^+$。若它们之和小于一，两块中各有一个直径为一的内切圆，无论方向怎么选都会相交。"),
     ["\\|c_i-c_j\\|\\le d_i^++d_j^+\\lt1","\\sum_{\\rm cycle}(\\theta_{j}-\\theta_i)=2\\pi"],
     t("Similarly, a sum of lower bounds for successive gaps above $2\\pi$ rejects a whole pattern. Split unresolved boxes, retaining every pattern still possible in the parent. The paper's integer replay had only $(2,2,3)$ left at level six, 398 surviving inner boxes at level seven, and none at level eight. A real packing would have survived every level, even on a cut.", "同理，如果一圈间隙的下界合计已经超过 $2\\pi$，整个分组就不可能。未决的盒子继续细分，继承父盒尚未排除的所有分组。论文的整数复验到第六层只剩 $(2,2,3)$，第七层剩下 398 个内块盒组，第八层一个也没有。真实摆法即使压在分割线上，也必须在每一层都留下来。")]
   );
   break;
  case '10/5':
   sections.splice(2,0,
    [t("How does tilting push a center inward?", "为什么倾斜就被挤回圆心？"),
     t("Take a narrow piece making an acute angle $0\\lt\\gamma\\le\\pi/4$ with the nearest axis. Set $c=\\cos\\gamma$, $s=\\sin\\gamma$, $e=(c+s-1)/2$. In any candidate edge-normal direction the sum of its half-width and the corner square's half-width is $1+e$. After reflection write its center as $(|u|,|v|)$ and the nearest corner center as $(1,1)$.", "设一块窄类与最近的坐标轴成角 $0\\lt\\gamma\\le\\pi/4$，记 $c=\\cos\\gamma$、$s=\\sin\\gamma$、$e=(c+s-1)/2$。沿任一候选边法线，它与角块的投影半宽之和都是 $1+e$。反射后把它的中心记为 $(|u|,|v|)$，最近角块的中心为 $(1,1)$。"),
     ["s d\\le s(|u|+|v|)\\allowbreak \\le c+s-(1+e)=e\\lt s/2"],
     t("The coordinate projections are at most one. A normal with opposite signs also gives at most one. Hence the separating normal must have both components positive, either $(c,s)$ or $(s,c)$. Rearranging its projection inequality gives the displayed bound and $d\\lt1/2$.", "沿坐标轴的投影距离至多为一，两个分量异号的法线也只能给出至多一。只好用分量都为正的法线 $(c,s)$ 或 $(s,c)$ 来分开。把投影距离至少为 $1+e$ 的不等式移项，就得到上式和 $d\\lt1/2$。")],
    [t("Two forbidden vertices sharpen the estimate", "两个不能吞进去的顶点给出更强的界"),
     t("Use the tilted axes and a quarter turn to put the center at $(a,b)$ with $a,b\\ge0$. Two corner vertices in this frame have the coordinates below. Write $p=(c-s)/2$. Neither may lie in the open square about $(a,b)$.", "换到斜方块的轴，再用四分之一转把中心取为 $(a,b)$，其中 $a,b\\ge0$。记 $p=(c-s)/2$。两个角块顶点在新坐标下的位置如下。它们都不能落进以 $(a,b)$ 为中心的开方块里。"),
     ["(\\tfrac12+e,p),\\qquad (-p,\\tfrac12+e)","a\\le e,\\allowbreak \\qquad p+a\\le c-\\tfrac12\\lt\\tfrac12,\\qquad b\\le e","d\\le\\sqrt2\\,e\\le1-\\frac1{\\sqrt2}"],
     t("Since $b,p\\in[0,1/2)$, the first vertex must stay out in the horizontal direction, giving $a\\le e$. Now the second is less than $1/2$ away horizontally, so it must stay out vertically, giving $b\\le e$. This is the estimate needed for the final two-piece comparison.", "因为 $b,p\\in[0,1/2)$，第一个顶点只能靠横坐标避开内部，于是 $a\\le e$。现在第二个点的横坐标相差不到 $1/2$，只能靠纵坐标避开内部，于是 $b\\le e$。这就得到了最后比较两块间距所需的估计。")]
   );
   break;
  case '11/1':
   sections.splice(0,0,
    [t("Two logically different uses of the picture", "同一张图有两种用法"),
     t("All eleven squares have side one. Fix a common labeling and freeze everything except the height of square 7. Its neighbors give a proposed interval of heights. This produces upper bounds once we have checked every corner and every pair, including contacts that persist throughout the motion.", "十一块正方形的边长都是一。先把图中的编号固定下来，只让 7 号的高度变化。相邻方块会给出一个候选高度区间。把所有顶点和所有方块对都检查过，包括运动全程一直保持的接触，才得到半径上界。"),
     ["\\binom{11}{2}=55,\\qquad 11\\cdot4=44"],
     t("A lower bound has to work with no such labels or contacts given. Steps 2 and 3 therefore begin afresh with an arbitrary competitor. Step 4 identifies the exact model behind the drawing. Step 5 links the two.", "一开始看不见对手的编号和接触关系，半径下界却必须照样成立。所以第二、三步要从任意摆法重新开始，第四步把图中的模型精确确定下来，到第五步再把两端接在一起。")]
   );
   break;
  case '11/2':
   sections.splice(2,0,
    [t("Turn separation into a lower bound on a gap", "怎样从分离推出角度下界？"),
     t("The inscribed disks imply that the distance between centers is at least one. Suppose two nonzero inner centers have lengths $p,q\\le1$ and the angle between their rays is $\\theta$. The cosine rule gives the first line.", "两个内切圆不重叠，要求两中心至少相距一。设两个非零内块中心到圆心的距离为 $p,q\\le1$，两条射线夹角为 $\\theta$。余弦定理先给出第一行。"),
     ["p^2+q^2-2pq\\cos\\theta\\ge1","p^2+q^2-pq\\le1","\\cos\\theta\\le\\frac{p^2+q^2-1}{2pq}\\le\\tfrac12"],
     t("For the middle line take $p\\ge q$ and use $p^2+q(q-p)\\le p^2$. Thus two inner rays are at least $60^\\circ$ apart. A center at the origin cannot coexist with another inner center. The actual search also uses edges to strengthen the angular bounds.", "第二行可以设 $p\\ge q$，于是 $p^2+q(q-p)\\le p^2$。这就说明两条内块射线至少相隔 $60^\\circ$。如果一块中心在原点，就不能再有另一块内块。真正计算时还会用方块的边来加强角度下界。")]
   );
   sections.splice(1,0,
    [t("Check one two-circle certificate", "拆开只用两条圆的那一组"),
     t("The third measurement gives weight $46$ to radius $1.23$ and $954$ to radius $1.34$. Its role is narrow. Eight outer squares already use at least $883\\,200$ millionths. Just one inner piece whose larger local coordinate is at least $0.84$ would cost at least another $117\\,000$.", "第三组只给两条圆权重。半径 $1.23$ 的权重是 $46$，半径 $1.34$ 的权重是 $954$。它只负责一件事。八块外块已经用掉至少 $883\\,200$ 个百万分点。如果再有一块内块的较大局部坐标至少为 $0.84$，就还得付出至少 $117\\,000$ 个百万分点。"),
     ["m_{W_3}=0.046\\,p_{1.23}+0.954\\,p_{1.34}","10^6-8\\cdot110\\,400=116\\,800\\allowbreak \\lt117\\,000"],
     t("For the guarantees, intersect all squares whose centers lie in a small box in their own edge frames. A common rectangle gives a lower bound on both arc fractions. Ambiguous boxes are split. The radial calculation even uses the larger radius $2.214$, so it covers the smaller range needed later.", "为了证明这两档保底分，在随方块转动的坐标系中，对中心落在一个小盒里的所有方块取交集。得到的公共矩形给出两条圆上占比的下界。不够精确的盒子继续分割。这段径向估计甚至允许半径到 $2.214$，因此覆盖后面更小的范围。")]
   );
   sections.splice(0,0,
    [t("Why choose three different measurements?", "为什么选择三套权重？"),
     t("The picture suggests three inner squares. A useful first goal is easier to state in reverse. Exclude nine outer squares, then five inner ones, then a poorly placed inner square when exactly three are inner. A circle well placed to catch outer squares can miss the center entirely. There is no need for one set of weights to do all three jobs.", "图里似乎有三块在内圈。先反过来列出要排除的情形，外块达到九块，内块达到五块，或者恰有三块内块但其中一块伸得过远。适合检测外块的圆可能完全碰不到中央。既然是三个不同的反证目标，就可以分别选择权重。"),
     ["m_W(Q)=\\frac{\\sum_j w_j\\,p_j(Q)}{\\sum_j w_j},\\allowbreak \\qquad \\sum_i m_W(Q_i)\\le1"],
     t("Here $p_j$ is the fraction of the $j$th circumference in a square. The weights $w_j$ are nonnegative with positive sum. For each position these are known fractions. After normalizing the weights to sum to one, requiring a minimum score for each class is linear in the weights. The next three rows use millionths.", "$p_j$ 是方块在第 $j$ 条圆周上占的比例。权重 $w_j$ 非负，总和为正。固定位置后，各个比例都是常数。把权重归一到和为一，对每一类规定最低分，就成了关于权重的线性约束。下面三行以百万分之一为单位。")]
   );
   break;
  case '11/3':
   sections.splice(3,0,
    [t("Why “31 windows” does not mean 31 samples", "三十一个窗口究竟是什么？"),
     t("A window is a set of hypotheses under which another theorem already applies. Think of a closed box of possible centers and directions. Meeting one window at a single point says nothing about the rest. To stop splitting we need to know where every possible configuration inside it goes, allowing for global rotation, reflection and relabeling.", "一个窗口代表一组已经有定理处理的条件。想象一个装着中心与朝向范围的闭盒。盒中某一点落进窗口，不能说明其他点也落进去。要停止细分，必须对里面每个可能的摆法都有去处，允许先整体旋转、反射、重编号。"),
     ["12+19=31"],
     t("The paper groups twelve tests, including local rigidity and exclusions, with nineteen offset tests. Some windows eliminate all their configurations, others pass them to a local estimate. A final empty queue means there is no unhandled box. For the $(2,3,3)$ pattern this is compatible with the existence of an optimizer. Lean establishes the reduction by its own interval arguments.", "论文这条路线有十二个涵盖局部刚性和排除等情形的检验，另有十九个偏移窗口。有的窗口排除全部可能，有的把幸存者交给局部估计。最后队列为空，意思是没有尚待处理的盒子。对于 $(2,3,3)$，这完全容得下真正的最优解。Lean 另用自己的区间论证完成归约。")]
   );
   sections.splice(1,0,
    [t("What are the inequalities used on the actual squares?", "真实方块用的是哪些不等式？"),
     t("Project a unit square with center $c_i$ and orthogonal unit edge directions $a_i,b_i$ onto a unit normal $u$. Each half-edge contributes its absolute projected length to the half-width $h_i$. If the two projected intervals separate in the indicated order, their centers must satisfy the second line.", "把中心为 $c_i$、两条单位边方向为 $a_i,b_i$ 的方块投影到单位法线 $u$ 上。两条半边投影长度的绝对值相加，便得到投影半宽 $h_i$。若两个投影区间按指定顺序分开，中心必须满足第二行。"),
     ["h_i(u)=\\tfrac12(|u\\cdot a_i|+|u\\cdot b_i|)","u\\cdot(c_j-c_i)\\ge h_i(u)+h_j(u)"],
     t("For disjoint polygon interiors one of the edge normals of either piece works, in one of the two orders. We must retain all possible choices until an inequality rules them out. With several necessary inequalities established on a branch we may add them with nonnegative weights. A shared displacement with opposite coefficients can cancel. This is the point of the weighted sums called stresses in the paper.", "两个凸多边形内部不交时，取其中某一条边的法线，选对正反方向，总能把它们分开。检验时必须保留所有尚未排除的选择。在某个分支上确定几条必要不等式后，就能用非负权重相加，让系数相反的公共位移相消。这正是论文里称作应力的加权和的用途。")]
   );
   break;
  case '11/4':
   sections.splice(3,0,
    [t("A contraction must also stay in its box", "还得证明迭代不会跑出盒子"),
     t("A map may shrink distances yet send the whole starting box elsewhere. Write $\\epsilon$ for the box radius in the maximum norm, and take any $x$ in it. The triangle inequality separates the motion of the center from the effect of moving away from it.", "一个映射即使会缩短距离，也可能把整个起始盒送到别处。设盒子以 $x_0$ 为中心，在最大范数下半径为 $\\epsilon$。任取其中的 $x$，三角不等式把偏离中心的损失和中心本身的位移分开了。"),
     ["\\|T(x)-x_0\\|_\\infty\\le\\|T(x)-T(x_0)\\|_\\infty\\allowbreak +\\|T(x_0)-x_0\\|_\\infty","\\phantom{\\|T(x)-x_0\\|_\\infty}\\le L\\epsilon+\\|CF(x_0)\\|_\\infty\\lt\\epsilon"],
     t("The last strict inequality and $L\\lt10^{-8}$ are interval checks. Since $DT=I-C\\,DF$, a bound on its largest absolute row sum throughout the box supplies $L$. The paper repeats the argument in a nested box of radius $10^{-60}$. This isolates the model root. Other packings were never assumed to solve these same contact equations.", "最后的严格小于和 $L\\lt10^{-8}$ 都要用区间运算核实。因为 $DT=I-C\\,DF$，在全盒上界住导数矩阵的最大绝对行和，就得到了 $L$。论文又在半径 $10^{-60}$ 的内层盒中重复检验。这能隔离模型的根，仍不能事先要求其他摆法也满足同一组接触方程。")]
   );
   sections.splice(2,0,
    [t("Where do the two angle coordinates come from?", "半角变量是怎样想到的？"),
     t("Think of $(c,s)$ as a point on the unit circle. Draw the line of slope $u$ through $(-1,0)$ and $(c,s)$. Substitute its equation into the circle and factor out the intersection we already know.", "把 $(c,s)$ 看作单位圆上的一点。连结 $(-1,0)$ 和 $(c,s)$，记斜率为 $u$。将直线方程代入圆方程，先把已知交点对应的因子提出来。"),
     ["s=u(1+c),\\qquad c^2+u^2(1+c)^2=1","(c+1)\\big((1+u^2)c+u^2-1\\big)=0"],
     t("On the model box $c>0$. Solving the second factor gives the formulas above. This parametrization lets the paper use rational functions of one variable for a direction. Lean keeps both coordinates and checks the circle equation.", "模型的小盒里 $c>0$。令第二个因子为零，就解出了上面的有理式。这样论文可以用一个变量的有理函数记录方向。Lean 则保留两个坐标，另外核对圆方程。")]
   );
   break;
  case '11/5':
   sections.splice(3,0,
    [t("Why does this produce an exact lower bound?", "怎样由误差估计得到精确下界？"),
     t("Assume a rival fits at a radius strictly below the model value $R$. Keep its centers and directions and view it in the larger disk of radius exactly $R$. The estimate at $r=R$ forces all measured deviations to vanish. Only the height of 7 can differ from the chosen reference.", "假设一个竞争者能装进比模型半径 $R$ 严格小的圆盘。保持圆心不动，把圆盘放大到恰好 $R$，方块一块也不挪。此时取 $r=R$，误差估计就迫使所有受控制的偏差消失。只有 7 号的高度还能与选定的参考图不同。"),
     ["r=R\\implies\\Delta=0\\implies m=0,\\allowbreak \\quad y_7\\in[L_7,U_7]"],
     t("Ten wall contacts belong to the rigid part, so some vertex is still at distance $R$ from the center. That contradicts the smaller disk. This step turns the local control of a whole family into global optimality.", "十个贴壁顶点都属于固定部分，因而一定还有顶点到圆心的距离为 $R$，这与原先更小的圆盘矛盾。这样就把对一族构型的局部控制变成了全局最优性。")]
   );
   sections.splice(2,0,
    [t("Where a global and a local argument meet", "全局排除和局部估计怎样合上？"),
     t("An isolated root says what happens when all the model contacts hold with equality. A rival is allowed to open some contacts. The reduction in Step 3 brings possible rivals into the range where inequalities control those motions. To see why the error has a linear and a quadratic part, move one wall vertex $p$ by $v$.", "隔离出一个根，只说明指定的接触全部取等时会怎样。竞争者却可以让某些接触松开。第三步要把一切可能的竞争者压进局部不等式管得到的范围。要看误差为什么有一次和二次两部分，先把一个贴壁顶点 $p$ 移动 $v$。"),
     ["\\|p+v\\|^2=\\|p\\|^2+2p\\cdot v+\\|v\\|^2","\\|p\\|=R,\\quad\\|p+v\\|\\le r\\allowbreak \\implies \\frac{p\\cdot v}{R}\\le\\Delta-\\frac{\\|v\\|^2}{2R}"],
     t("The dot product controls the outward part. Several constraints with different normals can control the other components once rigid motion and the free height are taken out. The constants in the next estimate require all the inequalities, including the effects of rotations.", "点积管住了朝外的分量。拿掉整体运动和自由高度之后，多条不同法线方向的约束才有机会一起控制其他分量。要得到下一段的常数，还得用全部不等式，并把旋转带来的误差算进去。")]
   );
   break;
  case '4/1':
   sections.splice(3,0,
    [t("Eliminate the two center distances", "把两种中心距消掉"),
     t("Here $H_4$ denotes the smallest possible disk radius for four unit-side regular hexagons. Temporarily call the radius at this balance point $R$. Since $y+1=R$ and $x=2h(2-y)$, the horizontal piece's farthest vertex gives an equation in $R$ alone.", "记四块单位边长正六边形所需的最小圆盘半径为 $H_4$。眼下先把这幅图的平衡半径记作 $R$。由 $y+1=R$ 和 $x=2h(2-y)$，左右两块的最远顶点条件就只剩一个未知数。"),
     ["x+h=h(7-2R)","4R^2=3(7-2R)^2+1","4R^2=148-84R+12R^2"],
     t("This quadratic comes from the assumed arrangement. A lower bound for all arrangements must still allow differently oriented hexagons.", "这个二次方程来自选定的构型。要证明普遍下界，仍得允许每一块朝不同方向旋转。")]
   );
   break;
  case '4/2':
   sections.splice(3,0,
    [t("What should replace the center ray?", "中心射线失灵后，该找什么？"),
     t("The center angle in this example is too small. What we need is some direction attached to each piece, computable without seeing its neighbors. If the assigned directions of any pair are at least a quarter turn apart, the circle holds at most four. With exactly four, every gap must be tight.", "例子里两条中心射线的夹角不够大。需要给每一块单独分配一根指针，算它时还不用看邻居。若任意两根指针都至少相差四分之一圈，整圈就至多容纳四块。刚好四块时，每道间隙都必须取等。"),
     ["4\\cdot\\frac{\\pi}{2}=2\\pi"],
     t("A pair of disjoint pieces gives us one useful geometric fact. The two opposite normals of a separating line are exactly $\\pi$ apart. We can get the desired $\\pi/2$ if the two deviations from those normals add to at most $\\pi/2$.", "不相交的一对六边形给了一条有用信息，分离直线的两根反向法线恰好相差 $\\pi$。只要能把两根指针偏离各自法线的角度之和限制在 $\\pi/2$ 以内，就能保住所需的 $\\pi/2$。")]
   );
   break;
  case '4/3':
   sections.splice(4,0,
    [t("Why does the pointer stay inside its sector?", "指针怎么保证不超出扇区？"),
     t("Compare the equations at height $y$ and at zero. Their difference factors. The sector condition gives $A+h\\ge2h(y+1/2)$ and hence $y\\le(R-1)/2$. In particular $A\\ge h(R-1)$.", "把高度为 $y$ 和高度为零的两条贴壁方程相减，平方差可以分解。扇区条件给出 $A+h\\ge2h(y+1/2)$，从而 $y\\le(R-1)/2$，进一步有 $A\\ge h(R-1)$。"),
     ["D-A=\\frac{y+y^2}{D+A+2h},\\allowbreak \\qquad y/5\\le D-A\\le y","Kf=hy-(D-A)/2\\allowbreak \\ge(h-1/2)y\\ge0","h(A+h)+\\tfrac12(y+\\tfrac12)\\le R","\\tfrac32 A+hy\\le2h(R-1)\\ \\Longrightarrow\\ Kf\\le2q"],
     t("The third line is a dot product with the unit vector $(h,1/2)$. Multiply it by $2h$ and subtract $A\\ge h(R-1)$ from the resulting bound to get $A/2+hy\\le h(R-1)$. Thus $0\\le f\\le2q/K=\\pi/6$.", "第三行是用单位向量 $(h,1/2)$ 作点积。两边乘以 $2h$ 并整理，再从第四行的第一个不等式扣去 $A\\ge h(R-1)$，就有 $A/2+hy\\le h(R-1)$。于是 $0\\le f\\le2q/K=\\pi/6$。")]
   );
   sections.splice(2,0,
    [t("The limiting cases determine the slope", "让理想构型决定斜率"),
     t("From now on use the candidate radius $R=(21-\\sqrt{145})/4$ and write $D=2h(3-R)$. For the horizontal piece $(D,0)$ we want $f=0$. The normal at $t=\\pi/3$ gives a minimum projection $D/2-h=-q$. We want that contact to give equality.", "从这里开始固定候选半径 $R=(21-\\sqrt{145})/4$，记 $D=2h(3-R)$。对横向那块 $(D,0)$，希望指针角 $f=0$。法线角 $t=\\pi/3$ 时，最小投影为 $D/2-h=-q$。希望构型中的这处接触恰好取等。"),
     ["q=h-D/2=h(R-2)>0","-q=K(\\pi/4-\\pi/3)=-K\\pi/12","K=12q/\\pi"],
     t("This determines $K$ from one reference piece. Keep the same slope for every other piece. We can still vary $f$ to fit a tilted one.", "这样只看一块参考六边形就确定了 $K$。所有块共用这个斜率，面对不同倾角时，仍可调整各自的 $f$。")]
   );
   sections.splice(0,0,
    [t("Work back from the pair inequality", "从一对邻居倒推单块公式"),
     t("Let $b$ be the minimum projection of the piece on a unit normal pointing toward it. It is the near end of its shadow. For a separating line the two minima, taken with opposite normals, satisfy $b_1+b_2\\ge0$. Let $s$ be the deviation of our assigned direction from its normal.", "沿着指向本块的单位法线作投影，取这块影子中最靠后的有向坐标，记作 $b$。沿分离直线两根相反的法线分别投影，可以得到 $b_1+b_2\\ge0$。记指针与对应法线之间的偏角为 $s$。"),
     ["b_i\\le K(\\pi/4-s_i),\\qquad K>0","0\\le b_1+b_2\\le K(\\pi/2-s_1-s_2)"],
     t("That explains the target straight line. Its intercept has to be $K\\pi/4$ because the two copies add to $K\\pi/2$. The local angle $f$ of the new direction and the slope $-K$ remain to be found.", "这就说明了为什么想找这样一条直线。截距取成 $K\\pi/4$，两块相加就会出现 $K\\pi/2$。还有两个量要找，指针在局部坐标下的角度 $f$ 和直线斜率 $-K$。")]
   );
   break;
  case '4/4':
   sections.splice(4,0,
    [t("What changes for a negative normal angle?", "法线角为负时，哪一步会变？"),
     t("Take $t=-u$ with $0\\lt u\\le\\pi/3$. The correction now adds $K(u+f)$. Group the two terms involving $A+h$ and $y+1/2$ into a dot product with a vector $v$. The first vector has length $R$, so the dot product is at most $R\\|v\\|$.", "令 $t=-u$，其中 $0\\lt u\\le\\pi/3$。修正项现在要加上 $K(u+f)$。代入 $Kf$，把带 $A+h$ 和 $y+1/2$ 的两项组成它们与向量 $v$ 的点积。前一向量长为 $R$，所以点积不超过 $R\\|v\\|$。"),
     ["B(u)=(A-h)\\cos u\\allowbreak -(y+\\tfrac12)\\sin u+K(u+f)","v=(\\cos u+\\tfrac12,h-\\sin u)","\\|v\\|^2=2+2\\cos(\\pi/3+u)","B(u)\\le2R\\cos(\\pi/6+u/2)\\allowbreak -2h\\cos u+Ku-h-D/2"],
     t("On $[0,\\pi/4]$ the last expression has second derivative at least $(2h-R/2)\\cos u>0$. Its maximum is at an endpoint. The values are $3q$ at zero and strictly less at $\\pi/4$. This excludes equality in the first range with $u>0$.", "在 $[0,\\pi/4]$ 上，最后一式的二阶导数至少为 $(2h-R/2)\\cos u>0$。凸函数的最大值在某个端点。零处等于 $3q$，另一端严格小于 $3q$。因此这段里只要 $u>0$ 就不能取等。")],
    [t("How do we know no equality was missed?", "还有哪些地方可能取等？"),
     t("On $[\\pi/4,\\pi/3]$ compare $B$ with $B_0$, its value for the flat position $A=D$, $y=0$. The drop $D-A\\ge y/5$ offsets the possible gain. The derivative bound for the first segment shows that $B_0$ increases up to $3q$ at $\\pi/3$.", "在 $[\\pi/4,\\pi/3]$ 上，把 $B$ 与平放位置 $A=D$、$y=0$ 对应的函数 $B_0$ 比较。先前得到的 $D-A\\ge y/5$ 能抵消可能的增长。第一段的导数估计说明 $B_0$ 一直增大，到 $\\pi/3$ 才碰到 $3q$。"),
     ["B(u)-B_0(u)=-(D-A)(\\cos u+\\tfrac12)\\allowbreak +y(h-\\sin u)","\\phantom{B(u)-B_0(u)}\\le-y/5+0.19y\\le0"],
     t("For either sign, once $|t|$ exceeds $\\pi/3$ and is at most $\\pi/2$, the new bound decreases with $|t|$ since $K-Ah\\lt0$. For obtuse angles the required center projection is at least $2h-D$. This excludes negative obtuse angles. In the positive case the paper keeps $x$ in the bound because the cosine is negative, and gets a strict inequality.", "接下来无论正负号，只要 $\\pi/3\\lt|t|\\le\\pi/2$，新的上界都随 $|t|$ 递减，因为 $K-Ah\\lt0$。至于钝角，中心投影至少要有 $2h-D$，负的钝角直接排除。正的钝角处余弦为负，论文保留原来的 $x$ 做估计，得到严格不等式。")]
   );
   sections.splice(1,0,
    [t("All possible end points of the shadow", "影子的端点可能来自哪里？"),
     t("The local hexagon has vertices $(\\pm h,\\pm1/2)$ and $(0,\\pm1)$ relative to its center. For a centrally symmetric set the smaller endpoint of its shadow is the projected center minus the largest projected displacement. The inscribed disk alone gives displacement at least $h$. The vertices give two further bounds.", "相对于中心，六个顶点是 $(\\pm h,\\pm1/2)$ 和 $(0,\\pm1)$。中心对称图形的投影左端，等于中心投影减去沿法线方向能走到的最大距离。只看内切圆就知道这个距离至少是 $h$。用顶点还能得到另外两项。"),
     ["b(t)\\le x\\cos t+y\\sin t","{}-\\max\\{h,\\,h\\cos t+|\\sin t|/2,\\,|\\sin t|\\}"],
     t("This is why the estimate changes formula. For a positive angle in the first quadrant the two vertex expressions switch roles at $\\tan t=2h$, namely $t=\\pi/3$.", "这就是估计需要分段的原因。以第一象限的正角为例，两个顶点给出的式子在 $\\tan t=2h$ 处交换大小，也就是 $t=\\pi/3$。")]
   );
   break;
  case '4/5':
   sections.splice(1,0,
    [t("Use the two pieces from the first picture", "代入开头那一对真实的邻居"),
     t("Let the centers be $(D,0)$ and $(0,R-1)$, with all hexagons in the original orientation. Choose $u=(1/2,-h)$ toward the first. Both projected half-widths are $h$. The closest coordinates measured in the two opposite directions are easy to compute.", "取开头构型中中心为 $(D,0)$ 和 $(0,R-1)$ 的两块。法线 $u=(1/2,-h)$ 指向第一块。因为与公共边垂直，两块沿这条轴的投影半宽都是 $h$。沿着两根相反的法线分别算最小投影。"),
     ["b_1=(D,0)\\cdot u-h=D/2-h=-q","b_2=(0,R-1)\\cdot(-u)-h\\allowbreak =h(R-2)=q","b_1+b_2=0"],
     t("A negative first coordinate simply means that the shadow reaches past the origin. The opposite coordinate of the second piece cancels it exactly. In one common coordinate the two projections meet at $-q$, just as they should for contact.", "第一项为负，只说明影子越过了投影轴的原点。第二块改沿反向法线量，数值恰好把它抵消掉。换回同一根轴，两段投影恰在 $-q$ 处相接，正是预期的接触。")]
   );
   break;
  case '4/6':
   sections.splice(1,0,
    [t("List every equality normal before combining neighbors", "先把每一种能取等的法线列全"),
     t("Set $L=\\pi/3$. Collect the endpoint tests of Step 4. Equality also forces $x=A$ because the cosine at each surviving angle is positive.", "令 $L=\\pi/3$。汇总第四步各段的端点检验。剩下的法线角余弦都为正，所以还必须有 $x=A$，否则把 $x$ 变成 $A$ 的那一步就会产生严格放大。"),
     ["t=L\\quad\\Longrightarrow\\quad 0\\le y\\le(R-1)/2","t=0\\quad\\Longrightarrow\\quad y=(R-1)/2","t=-L\\quad\\Longrightarrow\\quad y=0"],
     t("So a piece at an intermediate height has just the $t=L$ option. To finish, check whether that single option can serve both of its neighbors.", "于是高度居中的一块只能选 $t=L$。下一问自然是，只剩这一种选择，能同时照顾它两边的邻居吗？")]
   );
   break;
  case '5/1':
   sections.splice(0,0,
    [t("What would explain fivefold symmetry?", "什么样的证明能解释五重对称？"),
     t("Five unit-side regular hexagons may rotate independently. Guess that the sides facing the center form a regular pentagon. This is a useful construction. To force it later we will try to associate one direction to each piece so that every pair of directions is at least $72^\\circ$ apart.", "五块正六边形的边长为一，彼此可以独立转动。先猜朝向圆心的五条边会围成正五边形，就能动手画出一个构型。为了反过来迫使这种对称性出现，我们会试着给每块分配一个方向，让任意两个方向都至少隔开 $72^\\circ$。"),
     ["\\frac{360^\\circ}{5}=72^\\circ,\\qquad 180^\\circ-72^\\circ=108^\\circ"],
     t("The second number comes from the opposite normals of a separating line. It is the combined deviation the two directions may spend. We will use the drawing to read off a projection estimate that has exactly this allowance.", "第二个数来自分离线两根反向的法线。两根指针偏离各自法线的角度，合计最多可以用这么多。下一步会回到候选图，找出恰好留出这么多偏角的投影估计。")]
   );
   break;
  case '5/2':
   sections.splice(3,0,
    [t("Why is there a whole interval of equality?", "为什么等号会铺满整段？"),
     t("The candidate neighbors touch at one vertex. At a vertex several lines through that point can separate the two polygons. Within the given range the same vertex supplies the near end of each shadow. With $T=54^\\circ$ and $s'=108^\\circ-s$, reflection about $T$ reverses the sign of the sine.", "候选图中的两块邻居共用一个顶点。经过这个顶点的分离线可以有很多条。在给出的范围内，两个影子的近端始终由同一接触顶点给出。记 $T=54^\\circ$、$s'=108^\\circ-s$，绕 $T$ 对称，正弦的符号正好翻转。"),
     ["T-s'=s-T,\\allowbreak \\quad A\\sin(T-s')=-A\\sin(T-s)"],
     t("Any upper bound used on both pieces with the same cancellation property has to match their actual projections throughout this contact interval. Otherwise the sum of the two bounds would exceed zero there. This explains why a single straight line like the one for four pieces cannot do this job.", "要是两块共用一个能这样相消的上界，它必须在整段接触区间都贴住真实投影。只要一处留有正余量，两块上界的和就会大于零。这也解释了为什么四块题里的直线在这里不够用。")]
   );
   break;
  case '5/3':
   sections.splice(3,0,
    [t("Does the change at a quarter have to be smooth?", "四分之一处必须光滑拼接吗？"),
     t("At $y=1/4$ the two choices for $\\rho$ are slightly different. This is allowed. A tile is assigned its angle separately, by a formula depending only on its own height. We never differentiate across the join.", "在 $y=1/4$，两个 $\\rho$ 公式给出的值略有不同。这并不妨碍证明。每块只按自己的高度独立分配一个方向，整个推导从未跨过接缝对它求导。"),
     ["0.454/4=0.1135,\\allowbreak \\qquad 0.032+0.32/4=0.112"],
     t("The verification uses closed intervals on each side and even checks the second formula at the shared endpoint. Both limits are covered.", "核验把两侧都取成闭区间，在公共端点甚至额外核对了第二条公式，两侧都不会遗漏。")]
   );
   sections.splice(2,0,
    [t("Compute the conflicting slopes", "动手算出两条矛盾的斜率"),
     t("On the limiting arc write $z=D-x$. Subtract the wall equations at heights $y$ and zero, then differentiate at zero. In all derivatives use radians. Write $L=60^\\circ$, $T=54^\\circ$ and $C=A\\cos(L-T)$.", "在贴壁圆弧上令 $z=D-x$。把高度为 $y$ 和零时的方程相减，再在零处求导。求导时全部使用弧度。记 $L=60^\\circ$、$T=54^\\circ$、$C=A\\cos(L-T)$。"),
     ["z(2(D+h)-z)=y+y^2,\\allowbreak \\quad z'(0)=\\frac1{2(D+h)}","x-h\\le A\\sin(T-f)","x/2+hy-h\\le A\\sin(T-L+f)"],
     t("Suppose we use the sine for every offset with $f(0)=0$ and a right derivative at zero. Both inequalities would be equalities at zero, so the left side's right derivative could not exceed the right side's. Use $x'=-z'$ and $A\\cos T=1/2$.", "如果在全部偏角上都沿用正弦公式，且 $f(0)=0$，在零处有右导数，上面两个不等式在零处都取等。因此左边的右导数不能大于右边的右导数。代入 $x'=-z'$ 和 $A\\cos T=1/2$。")],
    [t("Open up some room at the smaller angles", "在小偏角处留出余量"),
     t("At the first normal we get the upper bound below, and at the second normal a conflicting lower bound. Changing the formula outside $[48^\\circ,60^\\circ]$ frees the first normal from equality without changing the reference contact.", "第一根法线给出下列上界，第二根却给出与它矛盾的下界。在 $[48^\\circ,60^\\circ]$ 外改动上界，就可以让第一根法线不再取等，同时保住参考构型中的接触。"),
     ["-z'(0)\\le-\\tfrac12 f'(0)\\allowbreak \\implies f'(0)\\le2z'(0)\\lt0.414","h-\\tfrac12 z'(0)\\le C f'(0)\\allowbreak \\implies f'(0)>0.90","\\frac{h-z'(0)/2}{C}\\le f'(0)\\le\\frac{h+z'(0)/2}{1.06}"],
     t("The third line uses the modified bound of Step 4 at the two normals $\\pm L$. It admits $0.908$. As $f=2\\arctan\\rho$, a linear choice $\\rho=0.454y$ starts with just this slope. A suitable initial derivative is only a design constraint. We still need to check all heights and all normals.", "第三行使用第四步的新上界，考察 $\\pm L$ 两根法线。这个区间容得下 $0.908$。因为 $f=2\\arctan\\rho$，让 $\\rho=0.454y$ 就恰好得到这个初始斜率。初始斜率合适只是设计的第一关，仍要检查所有高度和所有法线。")]
   );
   break;
  case '5/4':
   sections.splice(1,0,
    [t("Write all three pieces and check the join", "把三段写齐，再查接缝"),
     t("Set $P=48^\\circ$ and keep $L=60^\\circ$, $T=54^\\circ$. The outer two pieces are reflections of each other with a change of sign. The central sine joins them because $J(0)=q=A\\sin6^\\circ$.", "记 $P=48^\\circ$，沿用 $L=60^\\circ$、$T=54^\\circ$。最外面的两段互为反射，再多一个负号。中间正弦段能和它们接上，是因为 $J(0)=q=A\\sin6^\\circ$。"),
     ["B(s)=\\begin{cases}J(P-s)&0\\le s\\le P,\\\\ A\\sin(T-s)&P\\le s\\le L,\\\\ -J(s-L)&L\\le s\\le2L.\\end{cases}","B(108^\\circ)=-J(48^\\circ)\\allowbreak \\le-0.847\\lt h-D"],
     t("Since $J$ increases on the relevant interval, $B$ decreases. Every eligible near-end projection is at least $h-D$, so after the projection bound is verified, neither offset can reach $108^\\circ$. This also makes the reflected argument below legitimate.", "相关区间上 $J$ 递增，因而 $B$ 递减。每个可用的最小投影都至少是 $h-D$，所以一旦验证投影上界，任何一个偏角都到不了 $108^\\circ$。这样下一段的反射代换也在有效范围内。")]
   );
   break;
  case '5/5':
   sections.splice(3,0,
    [t("Read a certificate row yourself", "亲手读一行证书"),
     t("On a height interval $[\\ell,H]$ substitute $y=\\ell+(H-\\ell)u$. Subtract $y/10000$ from the lower polynomial before expanding it. If the result is $\\sum a_j u^j$, multiply each $u^j$ by $(u+(1-u))^{6-j}$ to obtain the Bernstein coefficients.", "在高度区间 $[\\ell,H]$ 上代入 $y=\\ell+(H-\\ell)u$。先把下界多项式减掉 $y/10000$ 再展开。若所得多项式写成 $\\sum a_j u^j$，就给每一项 $u^j$ 乘上 $(u+(1-u))^{6-j}$，整理出伯恩斯坦系数。"),
     ["b_i=\\sum_{j=0}^i\\frac{\\binom{i}{j}}{\\binom{6}{j}}a_j,\\allowbreak \\qquad b_0=a_0,\\qquad b_1=a_0+a_1/6","Q_{L,b}\\ge y/10000\\allowbreak \\quad\\Longrightarrow\\quad B(|L-f|)-G(L)\\ge\\frac{y}{10000w}"],
     t("The $L,b$ row on $[1/4,0.736]$ uses a split at $1/2$. Its two entries $248$ and $160$ are minima scaled by $10^5$ and rounded down. Thus every coefficient on the second interval is at least $160/10^5$. Other rows can have a zero coefficient. The subtracted term still gives strict positivity for $y>0$.", "表中 $L,b$ 这一行把 $[1/4,0.736]$ 在 $1/2$ 处再切一次。两格的 $248$ 和 $160$ 是最小系数放大 $10^5$ 倍再向下取整的结果。因此第二小段每一个系数都至少是 $160/10^5$。其他行允许系数为零，因为预先扣掉的那一项在 $y>0$ 时仍会给出严格正值。")]
   );
   sections.splice(2,0,
    [t("Remove a square root without sampling it", "怎样不靠采样消掉根号？"),
     t("The horizontal retreat $z=D-x$ contains a square root. The wall identity gives a polynomial lower bound instead. The known rational upper bound $2(D+h)\\le4.842$ and $z\\ge0$ let us substitute repeatedly on the right.", "横向退让量 $z=D-x$ 里面带着根号。用贴壁恒等式可以换得一个多项式下界。已知有理上界 $2(D+h)\\le4.842$，又有 $z\\ge0$，就能反复把刚得到的下界代入右边。"),
     ["4.842z\\ge y+y^2+z^2\\allowbreak \\implies z\\ge0.2065y","4.842z\\ge y+(1+0.2065^2)y^2","z\\ge Z=0.2065y+0.215y^2\\allowbreak +0.018y^3+0.01y^4"],
     t("For example $4.842\\cdot0.215\\le1+0.2065^2$. The cubic and quartic coefficients come from squaring the preceding lower bounds in the same way. The replacement is used with the sign that gives a lower bound on the projection difference.", "例如 $4.842\\cdot0.215\\le1+0.2065^2$，就保住了二次项。继续把前一轮的下界平方，就会生出三次和四次项。替换时还要逐项核对符号，确保所得结果仍是投影之差的下界。")],
    [t("How an endpoint becomes a polynomial", "一个端点怎样变成多项式？"),
     t("Set $w=1+\\rho^2$, $p=1-\\rho^2$, $k=2\\rho$. Multiplying the difference by $w>0$ clears the trigonometric denominator without changing its sign. Here is the paper's lower polynomial at $t=L$ in the branch $f\\ge L-P$. All decimals are rational.", "令 $w=1+\\rho^2$、$p=1-\\rho^2$、$k=2\\rho$。把差值乘以正数 $w$，就能消去三角函数的分母而不改变符号。举一条论文里的实际下界，取 $t=L$ 且 $f\\ge L-P$。所有有限小数都按精确有理数处理。"),
     ["w\\cos f=p,\\qquad w\\sin f=k","w(B(|L-f|)-G(L))\\ge Q_{L,b}","Q_{L,b}=-0.1336p+1.0551k\\allowbreak +0.0889w","\\phantom{Q_{L,b}=}+(Z/2-0.8661y)w"],
     t("On either height branch $\\rho$ is linear. Thus $w$ has degree at most two and $Zw$ at most six. This is why degree six will suffice. The paper derives the constants by outward bounds, checking square roots by squaring rational endpoints.", "在任一高度分支上，$\\rho$ 都是一次式。因此 $w$ 至多二次，$Zw$ 至多六次。这就是下文次数六的来历。论文用向外放宽的有理界得到这些系数，涉及根号时通过对有理端点平方来核对。")]
   );
   sections.splice(1,0,
    [t("Where do we split the angle?", "角度要在哪里切开？"),
     t("Cut wherever the nearest vertex changes or the offset $|t-f|$ changes formula in $B$. Keep the distinct cuts in sorted order. The first line lists the vertex and domain boundaries. The second gives the extra cuts from the projection bound.", "最小投影换了顶点，或者偏角 $|t-f|$ 让 $B$ 换了公式，都必须切开。把切点合并排序。第一行列出顶点切换处和范围端点，第二行是投影上界带来的额外切点。"),
     ["-\\pi/2,\\quad -L,\\quad 0,\\quad L,\\quad 2L","f-L,\\quad f-P,\\quad f,\\quad \\allowbreak f+P,\\quad f+L"],
     t("The cuts $L$ and $f+P$ can exchange order when $f=L-P=12^\\circ$. The proof checks the two orders where necessary. Between cuts, both expressions are linear combinations of sine and cosine, so their difference is as well.", "当 $f=L-P=12^\\circ$ 时，$L$ 和 $f+P$ 的先后可能交换，需要分别检查两种次序。两个相邻切点之间，上下两个式子都是正弦和余弦的线性组合，差值也一样。")]
   );
   break;
  case '5/6':
   sections.splice(3,0,
    [t("Why is there no freedom left to turn a piece?", "为什么连每一块的朝向都固定了？"),
     t("At $y=0$, the assigned direction is the center ray and is normal to a side. The center distance is fixed at $D$. Choosing the ray therefore determines both the center and the set of vertices. Rotations by $60^\\circ$ of a single regular hexagon only permute its vertices.", "在 $y=0$ 处，分配的方向既是中心射线，又垂直于一条边。中心距固定为 $D$。所以一旦选定射线，中心和顶点集合也都确定了。单独把正六边形旋转 $60^\\circ$，只会置换它自身的顶点。"),
     ["6\\cdot72^\\circ=432^\\circ>360^\\circ"],
     t("The same pair estimate applies to any pair in a hypothetical six-piece packing in this disk. Six directions would need more than a full turn. The candidate radius therefore has capacity exactly five.", "如果在同样的圆盘里放进六块，任意两块仍须满足刚才的角度下界，于是六根指针需要超过一整圈。这也证明了候选半径的容量恰好为五。")]
   );
   break;
 }
}
