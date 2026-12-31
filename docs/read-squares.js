'use strict';
function ReadSquares(t,n,step){
 if(n===10)return [
 [
  t('How can six pieces move in a smallest disk?','已经是最小的圆盘，怎么还有六块能动？'),
  [
   [t('Read the radius from one corner','从一个角读出半径'),
    t('The side length is one. Put a square at each center $(\\pm 1,\\pm 1)$ with sides parallel to the axes. The outermost vertex in the first quadrant is $(3/2, 3/2)$. A convex disk containing the four vertices contains the entire square.','每块边长为一。在 $(\\pm 1,\\pm 1)$ 各放一块，边与坐标轴平行。第一象限最外面的角是 $(3/2, 3/2)$。圆盘是凸的，包住四个顶点就包住了整个正方形。'),
    ["R^2=(\\tfrac32)^2+(\\tfrac32)^2=\\tfrac92","R=\\frac3{\\sqrt2}"]],
   [t('Measure a sliding lane','量出能滑动的范围'),
    t('For a square centered at $(0,b)$ with $b$ positive, the farthest vertex is at $(\\tfrac{1}{2},b+\\tfrac{1}{2})$ or its reflection. Its sides clear the corner tiles because the horizontal center separation is exactly one. To stay above the middle row we require $b\\ge 1$.','正上方那块的中心是 $(0,b)$，最远的顶点是 $(\\tfrac{1}{2},b+\\tfrac{1}{2})$ 或它的镜像。与两块角上的方块相比，中心横向正好相差一，内部已经错开。要与中排错开，只需再让 $b\\ge 1$。'),
    ["\\frac14+(b+\\tfrac12)^2\\le\\frac92","1\\le b\\le L=\\frac{\\sqrt{17}-1}{2}\\approx1.56155"],
    t('The lower tile has its own independent choice. The same wall calculation bounds the absolute horizontal position of any middle center by $L$.','下方那块可以独立选择高度。横着做一遍相同计算，中排每个中心的横坐标绝对值也不能超过 $L$。')],
   [t('Spend the remaining length','把剩下的长度分出去'),
    t('Order the four middle centers from left to right. Three gaps of at least one use three of the available $2L$ units. The slack can go into the gaps or the two ends. Vertical separation already keeps this row away from the other six tiles.','把中间四个中心从左到右排列。可用的长度为 $2L$，三个间隔各用掉至少一。剩余的量可以分给任意间隔，也可以留在两端。中排与另外六块在竖直方向已经错开。'),
    ["-L\\le t_1,\\quad t_{i+1}-t_i\\ge1,\\quad t_4\\le L","2L-3=\\sqrt{17}-4\\approx0.12311"],
    t('We have now built a whole family of packings. Proving that every optimum looks like this requires starting over with arbitrary rotations.','这样已经造出了一整族摆法。要证明每个最优解都长这样，还得重新出发，允许每一块任意旋转。')]
  ],
  t('If the four middle centers start at $-1.5,-0.5, 0.5, 1.5$, how far can the whole row slide to the right?','中排四个中心从 $-1.5$、$-0.5$、0.5、1.5 出发，整排一起向右最多滑多远？'),
  t('The rightmost center reaches $L$ first. Its travel is $L- 1.5\\approx 0.06155$, exactly half of the total slack because the initial row was centered.','最右边的中心先碰到上限 $L$，能走 $L- 1.5\\approx 0.06155$。初始中排居中，所以这正好是总余量的一半。')
 ],
 [
  t('Why does a tilted square still cost at least $45^\\circ$?','方块斜着切入，为什么还要占至少 $45^\\circ$？'),
  [
   [t('Choose the circle from a chord','从一条单位弦倒推测试圆'),
    t('A chord spanning a central angle $\\theta$ has length $2r\\sin(\\theta /2)$. Eight equal arcs would each span $45^\\circ$. Ask for the corresponding chord to have the side length of one square.','圆心角为 $\\theta$ 的弦长是 $2r\\sin(\\theta /2)$。八段等弧各占 $45^\\circ$。反过来要求这条弦恰好长一，与正方形边长相等。'),
    ["2r\\sin22.5^\\circ=1","r^2=\\frac1{2-\\sqrt2}=1+\\frac1{\\sqrt2}"],
    t('When the circle enters and leaves through opposite sides, its endpoints are at least one apart. The chord argument settles that case. It says much less when the two sides meet at a corner.','若圆从一对对边进出，两端距离至少是一，弦长已经够用。可如果从两条相邻边进出，光靠弦长就不够了。')],
   [t('Keep track of the exceptional squares','把例外挑出来'),
    t('Turn the axes with each square and reflect as needed so its center has $x\\ge y\\ge 0$. Write $d$ for its distance from the origin. Call it narrow if $d\\lt 1$ and $x\\lt 0.80657$. The decimal is an exact cutoff. Every other tile has $d\\ge 0.80657$. The outer wall also gives $d\\le L$.','坐标轴跟着每一块转，必要时再反射，使中心坐标满足 $x\\ge y\\ge 0$。用 $d$ 表示中心到圆心的距离。若 $d\\lt 1$ 且 $x\\lt 0.80657$，就称它为窄类。这里的小数是精确阈值。其余每块都有 $d\\ge 0.80657$。外壁还给出 $d\\le L$。'),
    ["(x+\\tfrac12)^2+(y+\\tfrac12)^2\\le\\tfrac92","d^2+d\\le d^2+x+y\\le4","|r-d|\\lt\\tfrac12"],
    t('So on its center ray the test circle meets the interior of each non-narrow tile. The endpoint calculation in the paper shows the intersection is one arc.','因此沿着每块非窄类的中心射线，测试圆都穿过方块内部。论文进一步解出端点，得到交集是连续的一段弧。')],
   [t('Work through one adjacent pair','算一对相邻边的情形'),
    t('For the two edges nearer the origin set $A= x-\\tfrac{1}{2}, B= y-\\tfrac{1}{2}$ and $u= \\frac{1}{\\sqrt{2}}$. Their angles are $\\arccos(A/r)$ and $\\arcsin(B/r)$. To leave $45^\\circ$ between them, rotate the second ray forward by $45^\\circ$ and compare horizontal coordinates.','看靠近圆心的两条边，记 $A= x-\\tfrac{1}{2}$、$B= y-\\tfrac{1}{2}$、$u= \\frac{1}{\\sqrt{2}}$。两个交点的角度为 $\\arccos(A/r)$ 与 $\\arcsin(B/r)$。想让两者至少相差 $45^\\circ$，就把后一条射线向前转 $45^\\circ$，比较横坐标。'),
    ["A\\le u\\sqrt{r^2-B^2}-uB","A^2+B^2+2uAB\\le\\frac{r^2}{2}"],
    t('The second line is sufficient by squaring when $A+uB$ is positive. Now assume $x+y\\ge 1$. Write $s= A+B, v= A-B$. The wall gives $0\\le s\\le 1$ and $v^{2}\\le 9-(s+2)^{2}$.','当 $A+uB$ 为正时，移项平方便得到第二行。先取 $x+y\\ge 1$，令 $s= A+B$、$v= A-B$。由外壁条件可得 $0\\le s\\le 1$ 且 $v^{2}\\le 9-(s+2)^{2}$。')],
   [t('Let the wall do the work','外壁条件在这里派上用场'),
    t('Writing the left side in these two variables separates a sum and a difference. Substitute the largest allowed $v^{2}$.','把刚才的左端用和与差重写，再用 $v^{2}$ 的上界代入。'),
    ["A^2+B^2+2uAB","{}=\\frac{1+u}{2}s^2+\\frac{1-u}{2}v^2","{}\\le\\frac{1+u}{2}s^2+\\frac{1-u}{2}\\bigl[9-(s+2)^2\\bigr]"],
    t('The last quadratic bends upward. Its maximum on $[0,1]$ is at an endpoint. The larger value is at 1 and equals $(1+u)/2= r^{2}/2$. The source also checks $x+y\\lt 1$ and the far edges. All cases together give the $45^\\circ$ lemma.','最后是开口向上的二次函数，区间 $[0,1]$ 上的最大值在端点。较大的端点值在 1，正好等于 $(1+u)/2= r^{2}/2$。原文还核对了 $x+y\\lt 1$ 和两条远边的情形。各情形合起来才得到 $45^\\circ$ 引理。')]
  ],
  t('In the near-edge calculation, what center gives equality at $s= 1$?','近边计算里，$s= 1$ 时取等的中心在哪里？'),
  t('Then $v^{2}\\le 9-9= 0$. Thus $A= B=\\tfrac{1}{2}$ and $x= y= 1$. One of the corner squares has appeared in the algebra.','此时 $v^{2}\\le 9-9= 0$，所以 $A= B=\\tfrac{1}{2}$，即 $x= y= 1$。一块角上的方块就这样从代数里冒了出来。')
 ],
 [
  t('How can a single unit rule out a whole case?','为什么差一个单位就能排除一整类摆法？'),
  [
   [t('Make a count on each circle','先在每个圆上单独计数'),
    t('A square cuts off some fraction of a circle. Two squares may meet along an edge, but that line meets the circle in only finitely many points. Shared points contribute no angle. Add all the fractions on a given circle and the result is at most one.','每个方块截走圆周的一部分。两块可以沿一条边相接，但直线与圆周最多只相交于有限个点。重复的点没有角度，所以同一个圆上各块所占的比例相加至多为一。'),
    "\\sum_i\\frac{A_r(Q_i)}{2\\pi}\\le1",
    t('Choose eleven concentric circles. Multiply the eleven inequalities by nonnegative integers totaling 999,999 and add. The result bounds the total score, even if some arcs are empty.','选十一条同心圆。把这十一条不等式分别乘上总和为 999,999 的非负整数，再加起来。即使某些圆与某些方块不相交，总得分仍然受到这个上界限制。')],
   [t('Read the three price levels','看清三档分数'),
    t('Let I count centers at distance $d\\lt 1$. Let $K$ count the narrow squares among them. The verified lower bounds used here charge 67,000 to every tile. Reaching the inner class adds 66,300, and being narrow adds a further 21,600.','用 $I$ 数中心距离 $d\\lt 1$ 的内块，用 $K$ 数其中的窄类。这里采用形式化证明核验的下界。每块至少计 67,000 分，内块再加 66,300，窄类还要再加 21,600。'),
    ["67\\,000+66\\,300=133\\,300","133\\,300+21\\,600=154\\,900"],
    t('The paper obtains 155,200 for a narrow tile. The slightly weaker 154,900 already suffices. These one-tile inequalities require covering all allowed positions. Checking a drawing alone could never supply them.','论文给窄类的下界是 155,200。稍弱的 154,900 已经够用。要得到这三档单块下界，必须覆盖所有允许的位置，不能只量一幅构型图。')],
   [t('Combine the two independent counts','把两种计数放在一起'),
    t('On the special circle, at most eight non-narrow squares fit, so $K\\ge 2$. On the weighted circles, try $I= 4$ and $K= 3$.','特殊测试圆上最多放得下八块非窄类，所以 $K\\ge 2$。再看多圆加权的总分，试代 $I= 4$、$K= 3$。'),
    ["670\\,000+4\\cdot66\\,300+3\\cdot21\\,600","{}=1\\,000\\,000>999\\,999"],
    t('Increasing either count only makes things worse. Since $K\\le I$, any $K\\ge 3$ now forces $I= K= 3$. The other possibility is $K= 2$. This small gap is exact integer arithmetic.','任一个计数增加都会超出更多。因为 $K\\le I$，所以一旦 $K\\ge 3$，就只能是 $I= K= 3$。另一种可能是 $K= 2$。这一分的差距来自精确的整数运算。')]
  ],
  t('With $I= K= 3$, how much of the weighted budget is left?','如果 $I= K= 3$，加权总分还有多少余量？'),
  t('The lower bound is $670{,}000+ 198{,}900+ 64{,}800= 933{,}700$. That leaves 66,299, one short of the cost of another inner tile. Geometry has to settle this surviving case.','下界是 $670{,}000+ 198{,}900+ 64{,}800= 933{,}700$，还剩 66,299。再多一块内块正好差一分。这种幸存的情况还得用几何来排除。')
 ],
 [
  t('What information did the counts throw away?','光数方块，丢掉了什么信息？'),
  [
   [t('Restore the order around the circle','把绕圆一周的顺序找回来'),
    t('Suppose $I= K= 3$. The seven other arcs each contain a $45^\\circ$ subarc. Mark the midpoint of each chosen subarc. Consecutive marks must be at least $45^\\circ$ apart since the subarcs have disjoint interiors. This accounts for $315^\\circ$ and leaves just $45^\\circ$ of total slack.','假设 $I= K= 3$。其余七块的圆弧各包含一段 $45^\\circ$ 的子弧，在每段子弧的中点做标记。子弧内部互不相交，所以相邻标记至少相隔 $45^\\circ$。七段共用掉 $315^\\circ$，整圈只剩 $45^\\circ$ 可分配。'),
    "7\\times45^\\circ+45^\\circ=360^\\circ",
    t('Each inner tile also needs room. A separating line between it and an outer tile prevents the outer mark from occupying certain angles. This is information about a pair that the weighted sum could not see.','每个内块也需要空间。它与外块之间必须有一条分离线，因此外块的标记不可能出现在某些角度上。这是两块之间的关系，加权总分看不到它。')],
   [t('Count between three moving cuts','在三条切分射线之间计数'),
    t('The Lean proof anchors a cut to each inner frame before it subdivides positions. It proves the cuts keep their cyclic order. Between neighboring cuts record the numbers of marks $a, b$ and $c$, allowing zero. Seven identical dots and two dividers specify such a triple.','Lean 证明在细分位置之前，就给每个内块的局部坐标系选定一条切分射线，并证明三条射线的循环顺序保持不变。在相邻两条之间分别数出 $a$、$b$、$c$ 个标记，可以为零。七个相同的点加两根隔板就能编码一组三元数。'),
    ["a+b+c=7","\\binom92=36,\\qquad \\frac{36}{3}=12"],
    t('No triple can equal its one-place rotation because 7 is not divisible by 3. Lean keeps twelve cyclic cases. Identifying mirror images as well gives the eight cases in the paper.','七不能被三整除，没有一组三元数在轮换一位后保持原样。所以 Lean 保留十二个循环等价类。论文又把镜像视为同类，得到八类。')],
   [t('Put a lower bound on a gap','给一道角间隙写出下界'),
    t('In a certified region, measure mark positions from the corresponding frame angles. Suppose the first mark must be at least $U_{i}$ past frame $i$ and the last at most $L_{j}$ past frame $j$. For $m$ positive marks in between, getting from first to last takes at least $(m-1)\\times 45^\\circ$.','在一个已经核验的位置范围里，用各自坐标系的方向作为角度起点。假设第一枚标记至少要到第 $i$ 个方向加 $U_{i}$，最后一枚至多到第 $j$ 个方向加 $L_{j}$。当中共有 $m$ 枚标记且 $m\\gt 0$ 时，从第一枚走到最后一枚至少需要 $(m-1)\\times 45^\\circ$。'),
    "\\theta_j-\\theta_i\\ge U_i-L_j+(m-1)45^\\circ",
    t('Angles are unwrapped along the chosen route. Compare this with the separation bound for the inner pair and keep the stronger one. The verifier splits the position ranges until every case is outside the domain or needs more angle than is available. The formula for $m\\gt 0$ is never applied to an empty gap.','这里的角度顺着所选方向展开，跨过零度时继续累加。再与内块之间的分离下界比较，取较强的一条。验证器不断细分位置范围，直到每一类都越出了允许区域，或所需角度超出了可用总量。空隙里没有标记时，不能套用 $m\\gt 0$ 的公式。')]
  ],
  t('If four marks fall in a gap, how far apart are the first and last at minimum?','一道间隙里有四个标记，首尾最少相隔几度？'),
  t('There are three intervals between four marks. They require at least $135^\\circ$. The distances from the cuts to the two end marks must still be included separately.','四个标记之间有三个间隔，至少要 $135^\\circ$。两端的标记离各自切分射线还有多远，仍要另外计算。')
 ],
 [
  t('How does equality force four corners but leave a sliding row?','为什么等号锁住了四角，却放过了中排？'),
  [
   [t('Look closely at a shared endpoint','盯住两段弧的公共端点'),
    t('We are left with $K= 2$. Eight arcs cover at least $8\\times 45^\\circ$ and at most $360^\\circ$. Every one has exactly $45^\\circ$. In the local coordinates of step two the only equality types are $A, D$ and $C$.','现在只剩 $K= 2$。八段弧合计至少占 $8\\times 45^\\circ$，又至多占 $360^\\circ$。每段都恰好是 $45^\\circ$。用第二步的局部坐标，取等只可能有 $A$、$D$、$C$ 三种。'),
    ["\\mathrm A=(x,0),\\quad0.80657\\le x\\le L","\\mathrm D=(\\tfrac1{\\sqrt2},\\tfrac1{\\sqrt2}),\\quad\\mathrm C=(1,1)"],
    t('At a shared endpoint, a tiny radial step inward enters the interior for $A$ and $D$. For $C$ a step outward enters it. If neighbors allowed the same step, their interiors would overlap. So every other tile must be $C$.','在公共端点处，沿半径向内挪一点会进入 $A$ 或 $D$ 的内部，向外挪一点则会进入 $C$ 的内部。相邻两块若允许同向挪动，内部就会重叠。于是每隔一块必定有一个 $C$。')],
   [t('Find the radius before classifying the rest','先锁定半径，再追问其余方块'),
    t('Equality arcs are centered on the center rays. Rotate the four $C$ tiles into the corners $(\\pm 1,\\pm 1)$. Their outer vertices reach $\\frac{3}{\\sqrt{2}}$, so a smaller disk is impossible. A $D$ on the upper axis would put its vertex $(\\frac{1}{\\sqrt{2}},1)$ strictly inside the upper right square, excluding $D$ by symmetry on all four axes.','取等时每段弧都关于中心射线对称。整体旋转后，四个 $C$ 就在 $(\\pm 1,\\pm 1)$。最远的角已经达到 $\\frac{3}{\\sqrt{2}}$，更小的圆盘不可能。若正上方放一个 $D$，它的顶点 $(\\frac{1}{\\sqrt{2}},1)$ 就会钻进右上方块的内部。四个方向同理，因此只剩 $A$。')],
   [t('Test the last two against each other','让最后两块互相检验'),
    t('Each square contains a disk of radius $\\tfrac{1}{2}$, so the two centers must be at least one apart. The paper projects a tilted narrow square onto the corner edges and its own axes, obtaining $d\\le 1-\\frac{1}{\\sqrt{2}}$. An aligned one must sit on an axis to avoid its nearest corner, hence $d\\le L-1$ by the A on that ray.','每块都包含半径 $\\tfrac{1}{2}$ 的圆盘，所以两中心至少相隔一。论文把倾斜的窄类分别投影到角块和自身的轴上，得到 $d\\le 1-\\frac{1}{\\sqrt{2}}$。摆正的窄类要避开最近的角块，就得待在坐标轴上，再由同一射线上的 $A$ 得到 $d\\le L-1$。'),
    ["(1-\\tfrac1{\\sqrt2})+(L-1)\\lt1","\\sqrt2\\,(L-1)\\lt1"],
    t('The first line excludes any tilt by the triangle inequality. The second excludes perpendicular rays by Pythagoras. The same ray also fails. On opposite rays they give precisely the middle row from step one.','第一行用三角不等式排除任何倾斜。第二行用勾股定理排除垂直的两条射线。同一条射线更放不下。于是它们分居相反方向，正好回到第一步的中排。')]
  ],
  t('Why is there no room for an eleventh tile at this radius, even after rearrangement?','允许全部重排，为什么这个半径仍装不下第十一块？'),
  t('At most eight are non-narrow, so $I\\ge K\\ge 3$. The total would be at least $11\\times 67{,}000+ 3\\times(66{,}300+ 21{,}600)= 1{,}000{,}700$. This exceeds 999,999 without any equality analysis.','非窄类至多八块，所以 $I\\ge K\\ge 3$。总分至少为 $11\\times 67{,}000+ 3\\times(66{,}300+ 21{,}600)= 1{,}000{,}700$。已经超过 999,999，这里连等号分析都不需要。')
 ]
 ][step-1];
 if(n===11)return [
 [
  t('Which two neighbors set the limits of the slide?','究竟是哪两块卡住了滑块的上下限？'),
  [
   [t('Fix the viewpoint','先选好观察方向'),
    t('Rotate the whole picture until square 7 is horizontal. Four other squares tilt in two pairs. In this frame the optimal model fixes every center coordinate except the height $y_{7}$. We will first check the freedom inside this model. The global part must still show that every optimum has this form.','把整幅图转到 7 号方块的一条边水平。另有四块分成两对，各自倾斜。在这个坐标系里，最优模型固定了除高度 $y_{7}$ 之外的所有中心坐标。先检查模型内部真的能滑动，后面再证明每个最优解都要长成这样。'),
    ["R_{11}\\approx2.213866846133286","x_7\\approx-0.5237705383"],
    t('The two side contacts of 7 use horizontal normals. Their equations involve $x_{7}$ but contain no $y_{7}$. Moving straight up preserves both contacts until another neighbor stops the motion.','7 号左右两处接触的法线都是水平的。接触方程里出现了 $x_{7}$，却完全没有 $y_{7}$。竖直平移会保留这两处接触，直到撞上别的邻居。')],
   [t('At the lower end, add two half-sides','下限只要加两个半边长'),
    t('Square 6 is below 7 and their horizontal spans overlap. The bottom of 7 must stay at or above the top of 6. Boundaries are allowed to touch.','6 号在 7 号下方，两者的水平投影有重叠。7 号下边的高度不能低于 6 号上边的高度。边界允许相接。'),
    ["y_7-\\tfrac12\\ge y_6+\\tfrac12","L_7=y_6+1\\approx-0.39752950966535"]],
   [t('At the upper end, project onto the tilted normal','上限要沿斜法线投影'),
    t('Let $n=(p,q)$ be the unit normal pointing from 7 toward 8, with both components positive. Project the center difference onto $n$. Square 8 uses half-width $\\tfrac{1}{2}$ along its own normal. Square 7 uses $(p+q)/2$ because its top right corner projects farthest.','用 $n=(p,q)$ 表示从 7 号指向 8 号的那根单位法线，两个分量都为正。把中心差投影到 $n$ 上。8 号沿自己的法线只占半宽 $\\tfrac{1}{2}$。7 号的右上角投影最远，所以占的半宽为 $(p+q)/2$。'),
    ["p(x_8-x_7)+q(y_8-y_7)\\ge\\frac{1+p+q}{2}","U_7=y_8\\allowbreak +\\frac{p(x_8-x_7)-(1+p+q)/2}{q}","U_7\\approx-0.31932352598604"],
    t('Solving gives $y_{7}\\le U_{7}$. The full check excludes escape along another separating axis and checks the wall and every remaining pair for the entire closed interval. Endpoint pictures alone would miss the interior of the slide.','解得 $y_{7}\\le U_{7}$。完整核验还要排除换一根分离轴绕过去的可能，并在整个闭区间内检查圆壁和其余各对方块。只画两张端点图还不能保证中途处处合法。')]
  ],
  t('How long is the slide, in units of the side length?','用边长作单位，这块能滑多远？'),
  t('Subtract the two heights in order. $U_{7}-L_{7}\\approx 0.07820598367931$, about 7.82% of a side. The endpoint equations define the exact interval.','用上限减下限，得到 $U_{7}-L_{7}\\approx 0.07820598367931$，约为一个边长的 7.82%。精确区间由端点方程给出。')
 ],
 [
  t('How do eleven freely turning squares become two cases?','十一块都能自由旋转，怎么只剩两类？'),
  [
   [t('Ask three different questions of the same packing','对同一组方块做三次计数'),
    t('Consider any rival inside radius 2.21386685. A center closer than one to the origin is inner. All others are outer. As in the ten-square problem, measure the fraction of each concentric circle covered by a tile. Each of three different weighted averages has a total budget of one million after scaling.','考虑任意半径不超过 2.21386685 的竞争摆法。中心到圆心距离小于一的是内块，其余是外块。和十块问题一样，测量每一块在同心圆上占的比例。用三套不同权重分别加权平均，放大后每套各自的总分都不超过一百万。'),
    ["W_1\\quad9\\cdot111\\,130=1\\,000\\,170","W_2\\quad 5\\cdot144\\,000+6\\cdot48\\,000\\allowbreak =1\\,008\\,000","W_3\\quad8\\cdot110\\,400+117\\,000\\allowbreak =1\\,000\\,200"],
    t('The first line rules out nine outer tiles. The second rules out five inner ones. The third says that with three inner tiles, none can have a largest absolute local center coordinate $x\\ge 0.84$. Each line uses its own certified one-tile bounds. Never add scores from different rows.','第一行排除九块外块，第二行排除五块内块。第三行说明若只有三块内块，它们在各自局部坐标中的中心分量绝对值之最大者 $x$ 都必须小于 0.84。每行用的是各自核验过的单块下界，不能把不同行的得分混加。')],
   [t('Record who goes between whom','记录谁夹在谁之间'),
    t('Write $k$ for the number of inner centers. Only three or four remain possible. In circular order, count how many outer centers occur between each consecutive pair of inner ones. The proof handles ties in the ordering. A gap can contain zero outer centers.','用 $k$ 记内块数，只可能有三块或四块。沿环绕圆心的次序，数出每对相邻内块之间有几个外块。完整证明处理了排序相同的边界情形。一个间隙里也可以没有外块。'),
    ["k=4\\qquad a+b+c+d=7","k=3\\qquad a+b+c=8"],
    t('In the four-inner case there are $\\binom{10}{3}= 120$ ordered lists. Rotating or reversing the order leaves 20 patterns. For three entries, rotation and reversal generate every permutation, so sorting gives ten patterns.','四块在内时，用隔板法得到 $\\binom{10}{3}= 120$ 个有序列表。合并轮换和反向后得到二十类。三块在内时，轮换和反向能生成全部排列，把三项从小到大写出就只剩十类。')],
   [t('Compare each route with its complement','把一条路径和它的另一半拼起来'),
    t('The separation and wall inequalities put lower bounds on the angles needed along each route. A route and its complement together have only $360^\\circ$. The angular checks eliminate the twenty four-inner patterns and these eight triples.','分离条件和圆壁条件都能给出每条路径所需角度的下界。一条路径加上它的补路径总共只有 $360^\\circ$。逐区间核验后，四块在内的二十类全部排除，三块在内也排除了下面八类。'),
    "008,\\;017,\\;026,\\;035,\\;\\allowbreak 044,\\;116,\\;125,\\;134",
    t('Here 008 means $(0,0,8)$. Only $(2,2,4)$ and $(2,3,3)$ survive this step. They still have to pass stronger tests.','这里 008 是 $(0,0,8)$ 的简写。到这一步只留下 $(2,2,4)$ 与 $(2,3,3)$。它们还要面对更强的检验。')]
  ],
  t('How can you list all ten sorted triples without a program?','不用程序，怎样列全这十种按从小到大排列的三元组？'),
  t('The smallest entry $a$ can only be $0, 1$ or 2. Choose $b$ from a through the integer part of $(8-a)/2$ and set $c= 8-a-b$. This gives five choices, then three, then two.','最小项 $a$ 只能是 0、1、2。让 $b$ 从 $a$ 取到 $(8-a)/2$ 的整数部分，再令 $c= 8-a-b$。依次得到五种、三种、两种，一共十种。')
 ],
 [
  t('What does a computer have to exclude?','计算机究竟要排除什么？'),
  [
   [t('A shared variable cannot take two values','同一个变量不能取两个值'),
    t('Suppose two paths share one parameter $x$ in $[0,1]$. One path uses angle $A(x)= 100^\\circ+ 8^\\circ x$ and the other uses $B(x)= 100^\\circ+ 8^\\circ(1-x)$. Their separate minima total $200^\\circ$. But the first minimum needs $x= 0$ and the second needs $x= 1$.','假设两条路径共用一个参数 $x$，范围为 $[0,1]$。第一条要用 $A(x)= 100^\\circ+ 8^\\circ x$，另一条要用 $B(x)= 100^\\circ+ 8^\\circ(1-x)$。各自最小值相加只有 $200^\\circ$。可第一条取最小时 $x= 0$，第二条取最小时 $x= 1$。'),
    ["\\min A+\\min B=200^\\circ","\\min(A+B)=208^\\circ"],
    t('A limit of $205^\\circ$ would pass the separate test and fail the joint one. In $(2,2,4)$ the two real paths share four outer squares $O_{4}$ to $O_{7}$. Every shared center and direction must agree. The numbers in this example only illustrate the logical distinction.','若只给 $205^\\circ$，分开算排除不了，合起来算就能排除。真实的 $(2,2,4)$ 中，两条路径共用四块外块 $O_{4}$ 到 $O_{7}$，中心和朝向必须逐一相同。这里的角度数字只用来说明推理上的区别。')],
   [t('Cover a continuum with inequalities','用不等式覆盖一整段'),
    t('Try to rule out $x(1-x)\\ge\\tfrac{1}{3}$ for every $x$ in $[0,1]$. In a subinterval $[a,b]$, both factors are nonnegative. Each has a simple upper bound.','试着排除 $[0,1]$ 内任何满足 $x(1-x)\\ge\\tfrac{1}{3}$ 的 $x$。在小段 $[a,b]$ 上，两个因子都非负，也都很容易给出上界。'),
    ["x\\le b,\\quad 1-x\\le 1-a","x(1-x)\\le b(1-a)"],
    t('On the whole interval the estimate gives 1. Split into eight equal parts and the largest bound drops to $5/16$. Every point belongs to a checked part. The same idea works for boxes, one interval per variable.','在整段上这个估计只给出 1。切成八等份后，最大的上界降到 $5/16$。每个点都落在某一段里。把每个变量各自的区间合起来就是一个盒子，同样可以逐盒核验。')],
   [t('Follow each surviving box to its destination','每个还没有排除的盒子，都要有下文'),
    t('For $(2,2,4)$, the bounds eventually contradict one another. For $(2,3,3)$, a real optimum survives. The task is to force every survivor close enough to the model for local inequalities to apply. The paper uses a four-stage exclusion and a cover with 31 windows, each with additional arguments.','$(2,2,4)$ 的下界最终互相矛盾。$(2,3,3)$ 却真的有最优解。此时要证明每个幸存者都进入了局部不等式能处理的范围。论文分别用了四阶段排除和含 31 个窗口的覆盖，每个窗口还要有后续论证。'),
    null,
    t('The Lean proof uses a different subdivision. Its two branches check shared positions and interval bounds directly. In either route a region can be discarded only when a bound covers every position inside it.','Lean 证明采用另一套细分，在两个分支里分别核对共用位置和区间估计。两条路线都要求给出覆盖整个区域的依据，才能把这个区域排除。')]
  ],
  t('If you only tested the endpoints 0 and 1, could you also rule out $x(1-x)\\ge\\tfrac{1}{5}$?','如果只测试 0 和 1 两个端点，能排除 $x(1-x)\\ge\\tfrac{1}{5}$ 吗？'),
  t('No. The two endpoint values are zero, yet $x=\\tfrac{1}{2}$ gives $\\tfrac{1}{4}$. A bound over a whole interval has to include that middle value.','不能。两个端点的值都是零，但 $x=\\tfrac{1}{2}$ 时达到 $\\tfrac{1}{4}$。覆盖整段的上界必须把这个中间值也算进去。')
 ],
 [
  t('How do 24 equations and 26 equations give the same radius?','24 个方程和 26 个方程，怎么会给出同一个半径？'),
  [
   [t('Count the unknowns carefully','先把未知量数清楚'),
    t('Start with 22 center coordinates. Leave out the sliding height $y_{7}$. Squares 4 and 11 share an angle, and 5 and 8 share another. Include the unknown radius $R$. The paper stores each angle as one half-angle tangent $u$. Lean stores it as a pair $(c,s)$ of cosine and sine.','十一块共有 22 个中心坐标，先拿掉可以滑动的 $y_{7}$。4 号与 11 号共用一个角，5 号与 8 号共用另一个角。再加上未知半径 $R$。论文用一个半角正切 $u$ 存一个角，Lean 用余弦和正弦 $(c,s)$ 存一个角。'),
    ["21+2+1=24","21+4+1=26","c=\\frac{1-u^2}{1+u^2},\\qquad s=\\frac{2u}{1+u^2}"],
    t('Each pair adds a normalization $c^{2}+s^{2}= 1$. The inverse $u= s/(1+c)$ is defined in the certified boxes. This lets the paper compare the two coordinate descriptions of the root.','每多一个坐标对，就补一条 $c^{2}+s^{2}= 1$。在核验的盒子里，逆变换 $u= s/(1+c)$ 有意义，于是可以把两个坐标系统里的根放在一起比较。')],
   [t('Write one equation of each kind','每一类接触写一条例子'),
    t('The model has ten wall vertices. For example, if a vertex is at $(X,Y)$, its squared distance is $R^{2}$. Fourteen contacts between tiles contribute nine side-to-side and five vertex-to-side equations. For the parallel contact of 7 and 2 the difference of center coordinates is exactly one.','模型中有十个触壁顶点。例如顶点在 $(X,Y)$，到圆心的距离平方就是 $R^{2}$。方块之间十四处接触给出九条边对边、五条顶点对边的方程。比如 7 号与 2 号平行接触，横坐标之差正好是一。'),
    ["X^2+Y^2=R^2","x_2-x_7=1","10+9+5+2=26"],
    t('This system describes the frame. The extra contact at either end of the slide is an inequality that becomes tight there. A rival packing has no obligation to start with these contacts.','这套方程刻画的是骨架。滑到任一端才多出来的接触，平时是一条不等式，到端点才取等。竞争摆法开始时完全不必具备这些接触。')],
   [t('Prove that a root exists and is isolated','既要有根，也要隔离出唯一的根'),
    t('Write $F$ for the 24 residuals in the paper. Near a numerical guess $x_{0}$ choose a rational matrix $C$ approximating the inverse derivative. One correction step is $T(x)= x- C F(x)$. Over the entire closed box, rational bounds prove that $T$ maps the box into itself and shrinks every distance in the maximum norm.','把论文中 24 个方程移到左边，合起来叫 $F$。在数值猜测 $x_{0}$ 附近，用有理矩阵 $C$ 近似导数矩阵的逆。一次修正就是 $T(x)= x- C F(x)$。有理区间估计证明，$T$ 把整个闭盒子映回自身，并按最大坐标差度量缩小距离。'),
    ["\\|T(x)-T(y)\\|_\\infty\\le L\\|x-y\\|_\\infty","L\\lt10^{-8}","T(x)=x\\implies C F(x)=0"],
    t('Iterating $T$ gives a convergent sequence because the successive steps fall like a geometric series. Two distinct fixed points would have to move closer while staying fixed. Since $C$ is invertible, the unique fixed point solves $F= 0$. This proves uniqueness inside the box. The previous step explains why the global argument is still needed.','反复修正时，每一步的距离按等比级数衰减，所以序列收敛。如果有两个不同的不动点，它们既要保持不动，距离又要缩小，这不可能。又因为 $C$ 可逆，唯一不动点就解出了 $F= 0$。这里得到的是盒子里的唯一性。上一步解释了为什么还需要全局论证。')]
  ],
  t('Can two equations for two unknowns still have infinitely many solutions?','两个未知量、两个方程，也能有无穷多组解吗？'),
  t('Yes. The equations $x+y= 1$ and $2x+2y= 2$ describe the same line. Counting equations gives no guarantee of uniqueness.','能。$x+y= 1$ 和 $2x+2y= 2$ 描述了同一条直线。所以只数方程并不能保证唯一。')
 ],
 [
  t('What survives if the disk grows slightly?','圆盘再大一点，哪些结论还能保住？'),
  [
   [t('Measure the extra room in the wall equation','把半径余量换成方程里的余量'),
    t('Let $R$ be the exact minimum and let $r$ be the available radius. The wall constraint uses a squared distance. Its change divided by $2R$ is called $\\Delta$. Write $\\varepsilon= r-R$ and expand the square.','记精确最小半径为 $R$，实际可用半径为 $r$。圆壁条件用的是距离平方。把它的变化量除以 $2R$，记作 $\\Delta$。写 $\\varepsilon= r-R$，展开平方就能看清它的大小。'),
    "\\Delta=\\frac{r^2-R^2}{2R}=\\varepsilon+\\frac{\\varepsilon^2}{2R}",
    t('For a tiny increase, $\\Delta$ is close to $\\varepsilon$. The following estimates apply only for $R\\le r\\le 2.21386685$.','半径只增加一点时，$\\Delta$ 与 $\\varepsilon$ 非常接近。以下估计只在 $R\\le r\\le 2.21386685$ 这个范围内使用。')],
   [t('Count the errors after aligning the picture','把图对齐，再量误差'),
    t('Allow a common rotation, reflection and relabeling. Fix the direction of square 7. Let $m$ be the largest of 21 center-coordinate errors and ten angle errors measured in radians modulo a quarter turn. Compare the model at the actual sliding height, postponing the question of whether that height lies in its interval.','允许整体旋转、反射和重新编号，把 7 号的方向固定。剩下 21 个中心坐标误差和十个角度误差，取其中的最大值 $m$。角度用弧度，允许相差整倍数的直角。比较时先把模型放在实际的滑块高度，暂时不管这个高度有没有越界。'),
    ["m\\le201\\Delta","\\operatorname{dist}(y_7,[L_7,U_7])\\le402\\Delta"],
    t('These are the formal bounds. Distance to an interval is zero inside it and equals the distance to the nearer end outside it. At $\\Delta= 10^{-9}$ the two upper bounds are 0.000000201 and 0.000000402. The slider can still travel its full original interval.','这是形式化定理的界。到区间的距离在区间内部为零，外部则取到最近端点的距离。若 $\\Delta= 10^{-9}$，两条上界分别为 0.000000201 和 0.000000402。滑块在原区间内依旧可以走完全程。')],
   [t('See how a linear bound can emerge','为什么误差能被一次式控制'),
    t('The paper gives a separate estimate with constants 384 and 960. In that argument a weighted combination of constraints first bounds $m$ coarsely. Another bound contains a small quadratic remainder. If $m\\le b\\Delta$ is already known, one factor of $m$ can be replaced by a fixed small number.','论文的另一条证明给出常数 384 与 960。那条路线先把约束加权，粗略控制 $m$，再得到一个带二次余项的估计。假设已经有 $m\\le b\\Delta$，就可以把 $m^{2}$ 中的一个因子换成固定的小上界。'),
    ["(1-10^{-6})m\\le382\\Delta+1605m^2","m^2\\le b\\Delta_{\\max}m","\\Delta_{\\max}=3.867\\cdot10^{-9}"],
    t('Move the last term to the left and check that the coefficient stays positive. Repeating tightens $b$ from 113525 to $1294, 386$ and 384. Both proofs give $m= 0$ at the minimum, leaving just the allowed height of square 7. Distinct heights give distinct packings even after the allowed symmetries.','把余项移到左边，并核对剩下的系数为正。反复代入，$b$ 从 113525 依次收紧到 1294、386、384。两条证明在最小半径时都给出 $m= 0$，只留下 7 号在允许区间内的高度。即使考虑所有允许的对称变换，不同高度仍给出不同构型。')]
  ],
  t('Does $m= 0$ mean the slider has to be at the midpoint?','$m= 0$ 是否要求滑块停在正中间？'),
  t('No. Its height was left out of $m$. At $\\Delta= 0$ the second inequality requires exactly $L_{7}\\le y_{7}\\le U_{7}$, including both endpoints.','不要求。$m$ 的定义就没有算入这个高度。$\\Delta= 0$ 时，第二条不等式只要求 $L_{7}\\le y_{7}\\le U_{7}$，两端都包括在内。')
 ]
 ][step-1];
 return TwelvePath(t,step);
}
