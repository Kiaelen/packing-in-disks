'use strict';
function ReadSquares(t,n,step){
 if(n===10)return [
 [
  t('How can six pieces move in a smallest disk?','已经是最小的圆盘，怎么还有六块能动？'),
  [
   [t('Read the radius from one corner','从一个角读出半径'),
    t('The side length is one. Put a square at each center (±1, ±1) with sides parallel to the axes. The outermost vertex in the first quadrant is (3/2, 3/2). A convex disk containing the four vertices contains the entire square.','每块边长为一。在 (±1, ±1) 各放一块，边与坐标轴平行。第一象限最外面的角是 (3/2, 3/2)。圆盘是凸的，包住四个顶点就包住了整个正方形。'),
    ['R² = (3/2)² + (3/2)² = 9/2','R = 3/√2']],
   [t('Measure a sliding lane','量出能滑动的范围'),
    t('For a square centered at (0,b) with b positive, the farthest vertex is at (½,b+½) or its reflection. Its sides clear the corner tiles because the horizontal center separation is exactly one. To stay above the middle row we require b ≥ 1.','正上方那块的中心是 (0,b)，最远的顶点是 (½,b+½) 或它的镜像。与两块角上的方块相比，中心横向正好相差一，内部已经错开。要与中排错开，只需再让 b ≥ 1。'),
    ['¼ + (b+½)² ≤ 9/2','1 ≤ b ≤ L = (√17−1)/2 ≈ 1.56155'],
    t('The lower tile has its own independent choice. The same wall calculation bounds the absolute horizontal position of any middle center by L.','下方那块可以独立选择高度。横着做一遍相同计算，中排每个中心的横坐标绝对值也不能超过 L。')],
   [t('Spend the remaining length','把剩下的长度分出去'),
    t('Order the four middle centers from left to right. Three gaps of at least one use three of the available 2L units. The slack can go into the gaps or the two ends. Vertical separation already keeps this row away from the other six tiles.','把中间四个中心从左到右排列。可用的长度为 2L，三个间隔各用掉至少一。剩余的量可以分给任意间隔，也可以留在两端。中排与另外六块在竖直方向已经错开。'),
    ['−L ≤ t₁,   tᵢ₊₁ − tᵢ ≥ 1,   t₄ ≤ L','2L − 3 = √17 − 4 ≈ 0.12311'],
    t('We have now built a whole family of packings. Proving that every optimum looks like this requires starting over with arbitrary rotations.','这样已经造出了一整族摆法。要证明每个最优解都长这样，还得重新出发，允许每一块任意旋转。')]
  ],
  t('If the four middle centers start at −1.5, −0.5, 0.5, 1.5, how far can the whole row slide to the right?','中排四个中心从 −1.5、−0.5、0.5、1.5 出发，整排一起向右最多滑多远？'),
  t('The rightmost center reaches L first. Its travel is L − 1.5 ≈ 0.06155, exactly half of the total slack because the initial row was centered.','最右边的中心先碰到上限 L，能走 L − 1.5 ≈ 0.06155。初始中排居中，所以这正好是总余量的一半。')
 ],
 [
  t('Why does a tilted square still cost at least 45°?','方块斜着切入，为什么还要占至少 45°？'),
  [
   [t('Choose the circle from a chord','从一条单位弦倒推测试圆'),
    t('A chord spanning a central angle θ has length 2r sin(θ/2). Eight equal arcs would each span 45°. Ask for the corresponding chord to have the side length of one square.','圆心角为 θ 的弦长是 2r sin(θ/2)。八段等弧各占 45°。反过来要求这条弦恰好长一，与正方形边长相等。'),
    ['2r sin 22.5° = 1','r² = 1/(2−√2) = 1 + 1/√2'],
    t('When the circle enters and leaves through opposite sides, its endpoints are at least one apart. The chord argument settles that case. It says much less when the two sides meet at a corner.','若圆从一对对边进出，两端距离至少是一，弦长已经够用。可如果从两条相邻边进出，光靠弦长就不够了。')],
   [t('Keep track of the exceptional squares','把例外挑出来'),
    t('Turn the axes with each square and reflect as needed so its center has x ≥ y ≥ 0. Write d for its distance from the origin. Call it narrow if d < 1 and x < 0.80657. The decimal is an exact cutoff. Every other tile has d ≥ 0.80657. The outer wall also gives d ≤ L.','坐标轴跟着每一块转，必要时再反射，使中心坐标满足 x ≥ y ≥ 0。用 d 表示中心到圆心的距离。若 d < 1 且 x < 0.80657，就称它为窄类。这里的小数是精确阈值。其余每块都有 d ≥ 0.80657。外壁还给出 d ≤ L。'),
    ['(x+½)² + (y+½)² ≤ 9/2','d² + d ≤ d² + x + y ≤ 4','|r − d| < ½'],
    t('So on its center ray the test circle meets the interior of each non-narrow tile. The endpoint calculation in the paper shows the intersection is one arc.','因此沿着每块非窄类的中心射线，测试圆都穿过方块内部。论文进一步解出端点，得到交集是连续的一段弧。')],
   [t('Work through one adjacent pair','算一对相邻边的情形'),
    t('For the two edges nearer the origin set A = x−½, B = y−½ and u = 1/√2. Their angles are arccos(A/r) and arcsin(B/r). To leave 45° between them, rotate the second ray forward by 45° and compare horizontal coordinates.','看靠近圆心的两条边，记 A = x−½、B = y−½、u = 1/√2。两个交点的角度为 arccos(A/r) 与 arcsin(B/r)。想让两者至少相差 45°，就把后一条射线向前转 45°，比较横坐标。'),
    ['A ≤ u√(r²−B²) − uB','A² + B² + 2uAB ≤ r²/2'],
    t('The second line is sufficient by squaring when A+uB is positive. Now assume x+y ≥ 1. Write s = A+B, v = A−B. The wall gives 0 ≤ s ≤ 1 and v² ≤ 9−(s+2)².','当 A+uB 为正时，移项平方便得到第二行。先取 x+y ≥ 1，令 s = A+B、v = A−B。由外壁条件可得 0 ≤ s ≤ 1 且 v² ≤ 9−(s+2)²。')],
   [t('Let the wall do the work','外壁条件在这里派上用场'),
    t('Writing the left side in these two variables separates a sum and a difference. Substitute the largest allowed v².','把刚才的左端用和与差重写，再用 v² 的上界代入。'),
    ['A²+B²+2uAB = (1+u)s²/2 + (1−u)v²/2','≤ (1+u)s²/2 + (1−u)(9−(s+2)²)/2'],
    t('The last quadratic bends upward. Its maximum on [0,1] is at an endpoint. The larger value is at 1 and equals (1+u)/2 = r²/2. The source also checks x+y < 1 and the far edges. All cases together give the 45° lemma.','最后是开口向上的二次函数，区间 [0,1] 上的最大值在端点。较大的端点值在 1，正好等于 (1+u)/2 = r²/2。原文还核对了 x+y < 1 和两条远边的情形。各情形合起来才得到 45° 引理。')]
  ],
  t('In the near-edge calculation, what center gives equality at s = 1?','近边计算里，s = 1 时取等的中心在哪里？'),
  t('Then v² ≤ 9−9 = 0. Thus A = B = ½ and x = y = 1. One of the corner squares has appeared in the algebra.','此时 v² ≤ 9−9 = 0，所以 A = B = ½，即 x = y = 1。一块角上的方块就这样从代数里冒了出来。')
 ],
 [
  t('How can a single unit rule out a whole case?','为什么差一个单位就能排除一整类摆法？'),
  [
   [t('Make a count on each circle','先在每个圆上单独计数'),
    t('A square cuts off some fraction of a circle. Two squares may meet along an edge, but that line meets the circle in only finitely many points. Shared points contribute no angle. Add all the fractions on a given circle and the result is at most one.','每个方块截走圆周的一部分。两块可以沿一条边相接，但直线与圆周最多只相交于有限个点。重复的点没有角度，所以同一个圆上各块所占的比例相加至多为一。'),
    'Σᵢ arcᵢ / (2π) ≤ 1',
    t('Choose eleven concentric circles. Multiply the eleven inequalities by nonnegative integers totaling 999,999 and add. The result bounds the total score, even if some arcs are empty.','选十一条同心圆。把这十一条不等式分别乘上总和为 999,999 的非负整数，再加起来。即使某些圆与某些方块不相交，总得分仍然受到这个上界限制。')],
   [t('Read the three price levels','看清三档分数'),
    t('Let I count centers at distance d < 1. Let K count the narrow squares among them. The verified lower bounds used here charge 67,000 to every tile. Reaching the inner class adds 66,300, and being narrow adds a further 21,600.','用 I 数中心距离 d < 1 的内块，用 K 数其中的窄类。这里采用形式化证明核验的下界。每块至少计 67,000 分，内块再加 66,300，窄类还要再加 21,600。'),
    ['67,000 + 66,300 = 133,300','133,300 + 21,600 = 154,900'],
    t('The paper obtains 155,200 for a narrow tile. The slightly weaker 154,900 already suffices. These one-tile inequalities require covering all allowed positions. Checking a drawing alone could never supply them.','论文给窄类的下界是 155,200。稍弱的 154,900 已经够用。要得到这三档单块下界，必须覆盖所有允许的位置，不能只量一幅构型图。')],
   [t('Combine the two independent counts','把两种计数放在一起'),
    t('On the special circle, at most eight non-narrow squares fit, so K ≥ 2. On the weighted circles, try I = 4 and K = 3.','特殊测试圆上最多放得下八块非窄类，所以 K ≥ 2。再看多圆加权的总分，试代 I = 4、K = 3。'),
    ['670,000 + 4 × 66,300 + 3 × 21,600','= 1,000,000 > 999,999'],
    t('Increasing either count only makes things worse. Since K ≤ I, any K ≥ 3 now forces I = K = 3. The other possibility is K = 2. This small gap is exact integer arithmetic.','任一个计数增加都会超出更多。因为 K ≤ I，所以一旦 K ≥ 3，就只能是 I = K = 3。另一种可能是 K = 2。这一分的差距来自精确的整数运算。')]
  ],
  t('With I = K = 3, how much of the weighted budget is left?','如果 I = K = 3，加权总分还有多少余量？'),
  t('The lower bound is 670,000 + 198,900 + 64,800 = 933,700. That leaves 66,299, one short of the cost of another inner tile. Geometry has to settle this surviving case.','下界是 670,000 + 198,900 + 64,800 = 933,700，还剩 66,299。再多一块内块正好差一分。这种幸存的情况还得用几何来排除。')
 ],
 [
  t('What information did the counts throw away?','光数方块，丢掉了什么信息？'),
  [
   [t('Restore the order around the circle','把绕圆一周的顺序找回来'),
    t('Suppose I = K = 3. The seven other arcs each contain a 45° subarc. Mark the midpoint of each chosen subarc. Consecutive marks must be at least 45° apart since the subarcs have disjoint interiors. This accounts for 315° and leaves just 45° of total slack.','假设 I = K = 3。其余七块的圆弧各包含一段 45° 的子弧，在每段子弧的中点做标记。子弧内部互不相交，所以相邻标记至少相隔 45°。七段共用掉 315°，整圈只剩 45° 可分配。'),
    '7 × 45° + 45° = 360°',
    t('Each inner tile also needs room. A separating line between it and an outer tile prevents the outer mark from occupying certain angles. This is information about a pair that the weighted sum could not see.','每个内块也需要空间。它与外块之间必须有一条分离线，因此外块的标记不可能出现在某些角度上。这是两块之间的关系，加权总分看不到它。')],
   [t('Count between three moving cuts','在三条切分射线之间计数'),
    t('The Lean proof anchors a cut to each inner frame before it subdivides positions. It proves the cuts keep their cyclic order. Between neighboring cuts record the numbers of marks a, b and c, allowing zero. Seven identical dots and two dividers specify such a triple.','Lean 证明在细分位置之前，就给每个内块的局部坐标系选定一条切分射线，并证明三条射线的循环顺序保持不变。在相邻两条之间分别数出 a、b、c 个标记，可以为零。七个相同的点加两根隔板就能编码一组三元数。'),
    ['a + b + c = 7','C(9,2) = 36,   36 / 3 = 12'],
    t('No triple can equal its one-place rotation because 7 is not divisible by 3. Lean keeps twelve cyclic cases. Identifying mirror images as well gives the eight cases in the paper.','七不能被三整除，没有一组三元数在轮换一位后保持原样。所以 Lean 保留十二个循环等价类。论文又把镜像视为同类，得到八类。')],
   [t('Put a lower bound on a gap','给一道角间隙写出下界'),
    t('In a certified region, measure mark positions from the corresponding frame angles. Suppose the first mark must be at least Uᵢ past frame i and the last at most Lⱼ past frame j. For m positive marks in between, getting from first to last takes at least (m−1) × 45°.','在一个已经核验的位置范围里，用各自坐标系的方向作为角度起点。假设第一枚标记至少要到第 i 个方向加 Uᵢ，最后一枚至多到第 j 个方向加 Lⱼ。当中共有 m 枚标记且 m > 0 时，从第一枚走到最后一枚至少需要 (m−1) × 45°。'),
    'θⱼ − θᵢ ≥ Uᵢ − Lⱼ + (m−1) × 45°',
    t('Angles are unwrapped along the chosen route. Compare this with the separation bound for the inner pair and keep the stronger one. The verifier splits the position ranges until every case is outside the domain or needs more angle than is available. The formula for m > 0 is never applied to an empty gap.','这里的角度顺着所选方向展开，跨过零度时继续累加。再与内块之间的分离下界比较，取较强的一条。验证器不断细分位置范围，直到每一类都越出了允许区域，或所需角度超出了可用总量。空隙里没有标记时，不能套用 m > 0 的公式。')]
  ],
  t('If four marks fall in a gap, how far apart are the first and last at minimum?','一道间隙里有四个标记，首尾最少相隔几度？'),
  t('There are three intervals between four marks. They require at least 135°. The distances from the cuts to the two end marks must still be included separately.','四个标记之间有三个间隔，至少要 135°。两端的标记离各自切分射线还有多远，仍要另外计算。')
 ],
 [
  t('How does equality force four corners but leave a sliding row?','为什么等号锁住了四角，却放过了中排？'),
  [
   [t('Look closely at a shared endpoint','盯住两段弧的公共端点'),
    t('We are left with K = 2. Eight arcs cover at least 8 × 45° and at most 360°. Every one has exactly 45°. In the local coordinates of step two the only equality types are A, D and C.','现在只剩 K = 2。八段弧合计至少占 8 × 45°，又至多占 360°。每段都恰好是 45°。用第二步的局部坐标，取等只可能有 A、D、C 三种。'),
    ['A = (x,0),   0.80657 ≤ x ≤ L','D = (1/√2,1/√2),   C = (1,1)'],
    t('At a shared endpoint, a tiny radial step inward enters the interior for A and D. For C a step outward enters it. If neighbors allowed the same step, their interiors would overlap. So every other tile must be C.','在公共端点处，沿半径向内挪一点会进入 A 或 D 的内部，向外挪一点则会进入 C 的内部。相邻两块若允许同向挪动，内部就会重叠。于是每隔一块必定有一个 C。')],
   [t('Find the radius before classifying the rest','先锁定半径，再追问其余方块'),
    t('Equality arcs are centered on the center rays. Rotate the four C tiles into the corners (±1, ±1). Their outer vertices reach 3/√2, so a smaller disk is impossible. A D on the upper axis would put its vertex (1/√2,1) strictly inside the upper right square, excluding D by symmetry on all four axes.','取等时每段弧都关于中心射线对称。整体旋转后，四个 C 就在 (±1, ±1)。最远的角已经达到 3/√2，更小的圆盘不可能。若正上方放一个 D，它的顶点 (1/√2,1) 就会钻进右上方块的内部。四个方向同理，因此只剩 A。')],
   [t('Test the last two against each other','让最后两块互相检验'),
    t('Each square contains a disk of radius ½, so the two centers must be at least one apart. The paper projects a tilted narrow square onto the corner edges and its own axes, obtaining d ≤ 1−1/√2. An aligned one must sit on an axis to avoid its nearest corner, hence d ≤ L−1 by the A on that ray.','每块都包含半径 ½ 的圆盘，所以两中心至少相隔一。论文把倾斜的窄类分别投影到角块和自身的轴上，得到 d ≤ 1−1/√2。摆正的窄类要避开最近的角块，就得待在坐标轴上，再由同一射线上的 A 得到 d ≤ L−1。'),
    ['(1−1/√2) + (L−1) < 1','√2 (L−1) < 1'],
    t('The first line excludes any tilt by the triangle inequality. The second excludes perpendicular rays by Pythagoras. The same ray also fails. On opposite rays they give precisely the middle row from step one.','第一行用三角不等式排除任何倾斜。第二行用勾股定理排除垂直的两条射线。同一条射线更放不下。于是它们分居相反方向，正好回到第一步的中排。')]
  ],
  t('Why is there no room for an eleventh tile at this radius, even after rearrangement?','允许全部重排，为什么这个半径仍装不下第十一块？'),
  t('At most eight are non-narrow, so I ≥ K ≥ 3. The total would be at least 11 × 67,000 + 3 × (66,300 + 21,600) = 1,000,700. This exceeds 999,999 without any equality analysis.','非窄类至多八块，所以 I ≥ K ≥ 3。总分至少为 11 × 67,000 + 3 × (66,300 + 21,600) = 1,000,700。已经超过 999,999，这里连等号分析都不需要。')
 ]
 ][step-1];
 if(n===11)return [
 [
  t('Which two neighbors set the limits of the slide?','究竟是哪两块卡住了滑块的上下限？'),
  [
   [t('Fix the viewpoint','先选好观察方向'),
    t('Rotate the whole picture until square 7 is horizontal. Four other squares tilt in two pairs. In this frame the optimal model fixes every center coordinate except the height y₇. We will first check the freedom inside this model. The global part must still show that every optimum has this form.','把整幅图转到 7 号方块的一条边水平。另有四块分成两对，各自倾斜。在这个坐标系里，最优模型固定了除高度 y₇ 之外的所有中心坐标。先检查模型内部真的能滑动，后面再证明每个最优解都要长成这样。'),
    ['R₁₁ ≈ 2.213866846133286','x₇ ≈ −0.5237705383'],
    t('The two side contacts of 7 use horizontal normals. Their equations involve x₇ but contain no y₇. Moving straight up preserves both contacts until another neighbor stops the motion.','7 号左右两处接触的法线都是水平的。接触方程里出现了 x₇，却完全没有 y₇。竖直平移会保留这两处接触，直到撞上别的邻居。')],
   [t('At the lower end, add two half-sides','下限只要加两个半边长'),
    t('Square 6 is below 7 and their horizontal spans overlap. The bottom of 7 must stay at or above the top of 6. Boundaries are allowed to touch.','6 号在 7 号下方，两者的水平投影有重叠。7 号下边的高度不能低于 6 号上边的高度。边界允许相接。'),
    ['y₇ − ½ ≥ y₆ + ½','L₇ = y₆ + 1 ≈ −0.39752950966535']],
   [t('At the upper end, project onto the tilted normal','上限要沿斜法线投影'),
    t('Let n = (p,q) be the unit normal pointing from 7 toward 8, with both components positive. Project the center difference onto n. Square 8 uses half-width ½ along its own normal. Square 7 uses (p+q)/2 because its top right corner projects farthest.','用 n = (p,q) 表示从 7 号指向 8 号的那根单位法线，两个分量都为正。把中心差投影到 n 上。8 号沿自己的法线只占半宽 ½。7 号的右上角投影最远，所以占的半宽为 (p+q)/2。'),
    ['p(x₈−x₇) + q(y₈−y₇) ≥ (1+p+q)/2','U₇ = y₈ + [p(x₈−x₇) − (1+p+q)/2]/q','U₇ ≈ −0.31932352598604'],
    t('Solving gives y₇ ≤ U₇. The full check excludes escape along another separating axis and checks the wall and every remaining pair for the entire closed interval. Endpoint pictures alone would miss the interior of the slide.','解得 y₇ ≤ U₇。完整核验还要排除换一根分离轴绕过去的可能，并在整个闭区间内检查圆壁和其余各对方块。只画两张端点图还不能保证中途处处合法。')]
  ],
  t('How long is the slide, in units of the side length?','用边长作单位，这块能滑多远？'),
  t('Subtract the two heights in order. U₇−L₇ ≈ 0.07820598367931, about 7.82% of a side. The endpoint equations define the exact interval.','用上限减下限，得到 U₇−L₇ ≈ 0.07820598367931，约为一个边长的 7.82%。精确区间由端点方程给出。')
 ],
 [
  t('How do eleven freely turning squares become two cases?','十一块都能自由旋转，怎么只剩两类？'),
  [
   [t('Ask three different questions of the same packing','对同一组方块做三次计数'),
    t('Consider any rival inside radius 2.21386685. A center closer than one to the origin is inner. All others are outer. As in the ten-square problem, measure the fraction of each concentric circle covered by a tile. Each of three different weighted averages has a total budget of one million after scaling.','考虑任意半径不超过 2.21386685 的竞争摆法。中心到圆心距离小于一的是内块，其余是外块。和十块问题一样，测量每一块在同心圆上占的比例。用三套不同权重分别加权平均，放大后每套各自的总分都不超过一百万。'),
    ['W₁   9 × 111,130 = 1,000,170','W₂   5 × 144,000 + 6 × 48,000 = 1,008,000','W₃   8 × 110,400 + 117,000 = 1,000,200'],
    t('The first line rules out nine outer tiles. The second rules out five inner ones. The third says that with three inner tiles, none can have a largest absolute local center coordinate x ≥ 0.84. Each line uses its own certified one-tile bounds. Never add scores from different rows.','第一行排除九块外块，第二行排除五块内块。第三行说明若只有三块内块，它们在各自局部坐标中的中心分量绝对值之最大者 x 都必须小于 0.84。每行用的是各自核验过的单块下界，不能把不同行的得分混加。')],
   [t('Record who goes between whom','记录谁夹在谁之间'),
    t('This leaves three or four inner centers. In circular order, count how many outer centers occur between each consecutive pair of inner ones. The proof handles ties in the ordering. A gap can contain zero outer centers.','内块只可能有三块或四块。沿环绕圆心的次序，数出每对相邻内块之间有几个外块。完整证明处理了排序相同的边界情形。一个间隙里也可以没有外块。'),
    [t('4 inner   a+b+c+d = 7','4 块在内　a+b+c+d = 7'),t('3 inner   a+b+c = 8','3 块在内　a+b+c = 8')],
    t('In the four-inner case there are C(10,3) = 120 ordered lists. Rotating or reversing the order leaves 20 patterns. For three entries, rotation and reversal generate every permutation, so sorting gives ten patterns.','四块在内时，用隔板法得到 C(10,3) = 120 个有序列表。合并轮换和反向后得到二十类。三块在内时，轮换和反向能生成全部排列，把三项从小到大写出就只剩十类。')],
   [t('Compare each route with its complement','把一条路径和它的另一半拼起来'),
    t('The separation and wall inequalities put lower bounds on the angles needed along each route. A route and its complement together have only 360°. The angular checks eliminate the twenty four-inner patterns and these eight triples.','分离条件和圆壁条件都能给出每条路径所需角度的下界。一条路径加上它的补路径总共只有 360°。逐区间核验后，四块在内的二十类全部排除，三块在内也排除了下面八类。'),
    ['008, 017, 026, 035, 044, 116, 125, 134'],
    t('Here 008 means (0,0,8). Only (2,2,4) and (2,3,3) survive this step. They still have to pass stronger tests.','这里 008 是 (0,0,8) 的简写。到这一步只留下 (2,2,4) 与 (2,3,3)。它们还要面对更强的检验。')]
  ],
  t('How can you list all ten sorted triples without a program?','不用程序，怎样列全这十种按从小到大排列的三元组？'),
  t('The smallest entry a can only be 0, 1 or 2. Choose b from a through the integer part of (8−a)/2 and set c = 8−a−b. This gives five choices, then three, then two.','最小项 a 只能是 0、1、2。让 b 从 a 取到 (8−a)/2 的整数部分，再令 c = 8−a−b。依次得到五种、三种、两种，一共十种。')
 ],
 [
  t('What does a computer have to exclude?','计算机究竟要排除什么？'),
  [
   [t('A shared variable cannot take two values','同一个变量不能取两个值'),
    t('Suppose two paths share one parameter x in [0,1]. One path uses angle A(x) = 100° + 8°x and the other uses B(x) = 100° + 8°(1−x). Their separate minima total 200°. But the first minimum needs x = 0 and the second needs x = 1.','假设两条路径共用一个参数 x，范围为 [0,1]。第一条要用 A(x) = 100° + 8°x，另一条要用 B(x) = 100° + 8°(1−x)。各自最小值相加只有 200°。可第一条取最小时 x = 0，第二条取最小时 x = 1。'),
    ['min A + min B = 200°','min (A+B) = 208°'],
    t('A limit of 205° would pass the separate test and fail the joint one. In (2,2,4) the two real paths share four outer squares O₄ to O₇. Every shared center and direction must agree. The numbers in this example only illustrate the logical distinction.','若只给 205°，分开算排除不了，合起来算就能排除。真实的 (2,2,4) 中，两条路径共用四块外块 O₄ 到 O₇，中心和朝向必须逐一相同。这里的角度数字只用来说明推理上的区别。')],
   [t('Cover a continuum with inequalities','用不等式覆盖一整段'),
    t('Try to rule out x(1−x) ≥ ⅓ for every x in [0,1]. In a subinterval [a,b], both factors are nonnegative. Each has a simple upper bound.','试着排除 [0,1] 内任何满足 x(1−x) ≥ ⅓ 的 x。在小段 [a,b] 上，两个因子都非负，也都很容易给出上界。'),
    ['x ≤ b,   1−x ≤ 1−a','x(1−x) ≤ b(1−a)'],
    t('On the whole interval the estimate gives 1. Split into eight equal parts and the largest bound drops to 5/16. Every point belongs to a checked part. The same idea works for boxes, one interval per variable.','在整段上这个估计只给出 1。切成八等份后，最大的上界降到 5/16。每个点都落在某一段里。把每个变量各自的区间合起来就是一个盒子，同样可以逐盒核验。')],
   [t('Follow each surviving box to its destination','每个还没有排除的盒子，都要有下文'),
    t('For (2,2,4), the bounds eventually contradict one another. For (2,3,3), a real optimum survives. The task is to force every survivor close enough to the model for local inequalities to apply. The paper uses a four-stage exclusion and a cover with 31 windows, each with additional arguments.','(2,2,4) 的下界最终互相矛盾。(2,3,3) 却真的有最优解。此时要证明每个幸存者都进入了局部不等式能处理的范围。论文分别用了四阶段排除和含 31 个窗口的覆盖，每个窗口还要有后续论证。'),
    null,
    t('The Lean proof uses a different subdivision. Its two branches check shared positions and interval bounds directly. In either route a region can be discarded only when a bound covers every position inside it.','Lean 证明采用另一套细分，在两个分支里分别核对共用位置和区间估计。两条路线都要求给出覆盖整个区域的依据，才能把这个区域排除。')]
  ],
  t('If you only tested the endpoints 0 and 1, could you also rule out x(1−x) ≥ ⅕?','如果只测试 0 和 1 两个端点，能排除 x(1−x) ≥ ⅕ 吗？'),
  t('No. The two endpoint values are zero, yet x = ½ gives ¼. A bound over a whole interval has to include that middle value.','不能。两个端点的值都是零，但 x = ½ 时达到 ¼。覆盖整段的上界必须把这个中间值也算进去。')
 ],
 [
  t('How do 24 equations and 26 equations give the same radius?','24 个方程和 26 个方程，怎么会给出同一个半径？'),
  [
   [t('Count the unknowns carefully','先把未知量数清楚'),
    t('Start with 22 center coordinates. Leave out the sliding height y₇. Squares 4 and 11 share an angle, and 5 and 8 share another. Include the unknown radius R. The paper stores each angle as one half-angle tangent u. Lean stores it as a pair (c,s) of cosine and sine.','十一块共有 22 个中心坐标，先拿掉可以滑动的 y₇。4 号与 11 号共用一个角，5 号与 8 号共用另一个角。再加上未知半径 R。论文用一个半角正切 u 存一个角，Lean 用余弦和正弦 (c,s) 存一个角。'),
    [t('Paper    21 + 2 + 1 = 24','论文　21 + 2 + 1 = 24'),t('Lean    21 + 4 + 1 = 26','Lean　21 + 4 + 1 = 26'),'c = (1−u²)/(1+u²),   s = 2u/(1+u²)'],
    t('Each pair adds a normalization c²+s² = 1. The inverse u = s/(1+c) is defined in the certified boxes. This lets the paper compare the two coordinate descriptions of the root.','每多一个坐标对，就补一条 c²+s² = 1。在核验的盒子里，逆变换 u = s/(1+c) 有意义，于是可以把两个坐标系统里的根放在一起比较。')],
   [t('Write one equation of each kind','每一类接触写一条例子'),
    t('The model has ten wall vertices. For example, if a vertex is at (X,Y), its squared distance is R². Fourteen contacts between tiles contribute nine side-to-side and five vertex-to-side equations. For the parallel contact of 7 and 2 the difference of center coordinates is exactly one.','模型中有十个触壁顶点。例如顶点在 (X,Y)，到圆心的距离平方就是 R²。方块之间十四处接触给出九条边对边、五条顶点对边的方程。比如 7 号与 2 号平行接触，横坐标之差正好是一。'),
    ['X² + Y² = R²','x₂ − x₇ = 1','10 + 9 + 5 + 2 = 26'],
    t('This system describes the frame. The extra contact at either end of the slide is an inequality that becomes tight there. A rival packing has no obligation to start with these contacts.','这套方程刻画的是骨架。滑到任一端才多出来的接触，平时是一条不等式，到端点才取等。竞争摆法开始时完全不必具备这些接触。')],
   [t('Prove that a root exists and is isolated','既要有根，也要隔离出唯一的根'),
    t('Write F for the 24 residuals in the paper. Near a numerical guess x₀ choose a rational matrix C approximating the inverse derivative. One correction step is T(x) = x − C F(x). Over the entire closed box, rational bounds prove that T maps the box into itself and shrinks every distance in the maximum norm.','把论文中 24 个方程移到左边，合起来叫 F。在数值猜测 x₀ 附近，用有理矩阵 C 近似导数矩阵的逆。一次修正就是 T(x) = x − C F(x)。有理区间估计证明，T 把整个闭盒子映回自身，并按最大坐标差度量缩小距离。'),
    ['‖T(x)−T(y)‖∞ ≤ L ‖x−y‖∞,   L < 10⁻⁸','T(x) = x   ⇒   C F(x) = 0'],
    t('Iterating T gives a convergent sequence because the successive steps fall like a geometric series. Two distinct fixed points would have to move closer while staying fixed. Since C is invertible, the unique fixed point solves F = 0. This proves uniqueness inside the box. The previous step explains why the global argument is still needed.','反复修正时，每一步的距离按等比级数衰减，所以序列收敛。如果有两个不同的不动点，它们既要保持不动，距离又要缩小，这不可能。又因为 C 可逆，唯一不动点就解出了 F = 0。这里得到的是盒子里的唯一性。上一步解释了为什么还需要全局论证。')]
  ],
  t('Can two equations for two unknowns still have infinitely many solutions?','两个未知量、两个方程，也能有无穷多组解吗？'),
  t('Yes. The equations x+y = 1 and 2x+2y = 2 describe the same line. Counting equations gives no guarantee of uniqueness.','能。x+y = 1 和 2x+2y = 2 描述了同一条直线。所以只数方程并不能保证唯一。')
 ],
 [
  t('What survives if the disk grows slightly?','圆盘再大一点，哪些结论还能保住？'),
  [
   [t('Measure the extra room in the wall equation','把半径余量换成方程里的余量'),
    t('Let R be the exact minimum and let r be the available radius. The wall constraint uses a squared distance. Its change divided by 2R is called Δ. Write ε = r−R and expand the square.','记精确最小半径为 R，实际可用半径为 r。圆壁条件用的是距离平方。把它的变化量除以 2R，记作 Δ。写 ε = r−R，展开平方就能看清它的大小。'),
    ['Δ = (r² − R²)/(2R)','= ε + ε²/(2R)'],
    t('For a tiny increase, Δ is close to ε. The following estimates apply only for R ≤ r ≤ 2.21386685.','半径只增加一点时，Δ 与 ε 非常接近。以下估计只在 R ≤ r ≤ 2.21386685 这个范围内使用。')],
   [t('Count the errors after aligning the picture','把图对齐，再量误差'),
    t('Allow a common rotation, reflection and relabeling. Fix the direction of square 7. Let m be the largest of 21 center-coordinate errors and ten angle errors measured in radians modulo a quarter turn. Compare the model at the actual sliding height, postponing the question of whether that height lies in its interval.','允许整体旋转、反射和重新编号，把 7 号的方向固定。剩下 21 个中心坐标误差和十个角度误差，取其中的最大值 m。角度用弧度，允许相差整倍数的直角。比较时先把模型放在实际的滑块高度，暂时不管这个高度有没有越界。'),
    ['m ≤ 201 Δ','dist(y₇, [L₇,U₇]) ≤ 402 Δ'],
    t('These are the formal bounds. Distance to an interval is zero inside it and equals the distance to the nearer end outside it. At Δ = 10⁻⁹ the two upper bounds are 0.000000201 and 0.000000402. The slider can still travel its full original interval.','这是形式化定理的界。到区间的距离在区间内部为零，外部则取到最近端点的距离。若 Δ = 10⁻⁹，两条上界分别为 0.000000201 和 0.000000402。滑块在原区间内依旧可以走完全程。')],
   [t('See how a linear bound can emerge','为什么误差能被一次式控制'),
    t('The paper gives a separate estimate with constants 384 and 960. In that argument a weighted combination of constraints first bounds m coarsely. Another bound contains a small quadratic remainder. If m ≤ bΔ is already known, one factor of m can be replaced by a fixed small number.','论文的另一条证明给出常数 384 与 960。那条路线先把约束加权，粗略控制 m，再得到一个带二次余项的估计。假设已经有 m ≤ bΔ，就可以把 m² 中的一个因子换成固定的小上界。'),
    ['(1−10⁻⁶)m ≤ 382Δ + 1605m²','m² ≤ b Δₘₐₓ m','Δₘₐₓ = 3.867 × 10⁻⁹'],
    t('Move the last term to the left and check that the coefficient stays positive. Repeating tightens b from 113525 to 1294, 386 and 384. Both proofs give m = 0 at the minimum, leaving just the allowed height of square 7. Distinct heights give distinct packings even after the allowed symmetries.','把余项移到左边，并核对剩下的系数为正。反复代入，b 从 113525 依次收紧到 1294、386、384。两条证明在最小半径时都给出 m = 0，只留下 7 号在允许区间内的高度。即使考虑所有允许的对称变换，不同高度仍给出不同构型。')]
  ],
  t('Does m = 0 mean the slider has to be at the midpoint?','m = 0 是否要求滑块停在正中间？'),
  t('No. Its height was left out of m. At Δ = 0 the second inequality requires exactly L₇ ≤ y₇ ≤ U₇, including both endpoints.','不要求。m 的定义就没有算入这个高度。Δ = 0 时，第二条不等式只要求 L₇ ≤ y₇ ≤ U₇，两端都包括在内。')
 ]
 ][step-1];
 return [
 [
  t('Why does a square grid tell us so little about rotations?','画好方格阵以后，为什么还得研究旋转？'),
  [
   [t('Check the construction first','先把构造算清楚'),
    t('Center the grid [−2,2] × [−2,2] at the origin. Remove the four corner cells. The remaining twelve tiles are the union of two rectangles, a horizontal bar and a vertical bar.','把 [−2,2] × [−2,2] 的方格阵放在原点正中，去掉四个角上的单元格。剩下的十二块合起来就是一横一竖两个长方形的并集。'),
    ['C = ([−2,2] × [−1,1]) ∪ ([−1,1] × [−2,2])','R² = 2² + 1² = 5'],
    t('Every vertex is within radius √5, so convexity puts each whole square inside the disk. A different arrangement might still be better. Even the general area bound πR² ≥ 12 gives only R ≥ √(12/π) ≈ 1.9544.','所有顶点都在半径 √5 内，由凸性可知整个方块都在盘里。别的摆法是否更好还没解决。单靠面积 πR² ≥ 12，只能推出 R ≥ √(12/π) ≈ 1.9544。')],
   [t('Rotate the axes for just one tile','只给一块方块转坐标轴'),
    t('Pick one of the competing squares. Keep the origin fixed but choose axes along its edges, swapping and reversing the axes until the center satisfies 0 ≤ y ≤ x. Its farthest vertex is now (x+½,y+½).','从竞争摆法中任取一块。原点不变，坐标轴沿着这块的边取，交换坐标轴或改变正向，直到中心满足 0 ≤ y ≤ x。此时最远顶点就是 (x+½,y+½)。'),
    ['Q = [x−½,x+½] × [y−½,y+½]','(x+½)² + (y+½)² ≤ 5'],
    t('Every smaller candidate also obeys this constraint. It leaves just two variables for a one-tile estimate. Later, comparing neighbors will require common coordinates again.','所有更小的候选圆盘也满足这条约束。做单块估计时就只剩下两个变量。最后比较相邻位置时，还得回到公共坐标系。')],
   [t('Measure something rotations preserve','量一个转完以后不变的东西'),
    t('Fix a radius r and run a point once around that circle. Count the angles for which it is inside the tile. Call the total in radians Aᵣ(Q). Turning or reflecting the axes leaves this total unchanged.','固定半径 r，让一点沿圆周走一圈。把点落在方块里时转过的角度加起来，用弧度计，记为 Aᵣ(Q)。转动或反射坐标轴不会改变这个总量。'),
    'Aᵣ(Q) = 2π × '+t('fraction of the circle inside Q','圆周落在 Q 里的比例'),
    t('At small radii the four central squares each receive a quarter of the circle. Farther out the other squares begin to contribute. By changing r we can tell where a tile sits.','半径很小时，中间四块各得四分之一圈。再往外，别的方块也开始得分。改变 r 就能辨认方块大致处在哪一层。')]
  ],
  t('Why do these local coordinates not impose a common orientation on the packing?','给每块选局部坐标，为什么没有暗中假设大家都平行？'),
  t('Only a statement about one square and concentric circles is evaluated in that frame. Its score is a real number unchanged on returning to the original picture. We add the scores without combining coordinates from different frames.','每次只在局部坐标里研究一个方块与同心圆的关系。回到原图，算出的实数分数不变。相加的是分数，用不着混合不同坐标系里的坐标。')
 ],
 [
  t('How can one force four centers inside a unit circle?','怎样逼出四个中心距不超过一的方块？'),
  [
   [t('Give each test circle a weight','给每条测试圆一个权重'),
    t('Two squares with disjoint interiors can share a boundary segment. A circle meets such a segment in at most two points. Since finitely many points have zero angular length, on any one circle the total angle used is at most 2π.','两块内部不交的方块可以共用一段边界。圆与这段线最多交于两点。有限个点不占角度，所以每条测试圆上所有方块的角度之和都不超过 2π。'),
    ['F(Q) = Σᵣ aᵣ Aᵣ(Q)','Σᵢ F(Qᵢ) ≤ 2π Σᵣ aᵣ = M'],
    t('The first measure uses thirteen positive weights. Each aᵣ tells us how strongly to count one circle. The weighted sum M is the total available score.','第一组测度用了十三个正权重。每个 aᵣ 指定对应圆周上的角度要乘多少。M 就是全部可用分数。')],
   [t('Add a bonus only for inner tiles','只给内块补分'),
    t('Here the inner test includes the boundary. Set χ = 1 when x²+y² ≤ 1 and χ = 0 otherwise. For a positive constant E, the certificate proves the following strict bound for every allowed position.','这道题把边界也算作内部这一类。当 x²+y² ≤ 1 时记 χ = 1，否则记 χ = 0。取正数 E，证书对每个允许的位置都证明了下面的严格下界。'),
    'F(Q) + (E/3) χ > (M+E)/12',
    t('A tile near the middle can have a low raw score. The bonus covers its shortfall. The size E/3 is useful because three bonuses together use up exactly E.','靠中心的块原始得分可能偏低，用补分把它托起来。选 E/3 很巧，恰好三份补分才凑够 E。')],
   [t('Sum first, then use integrality','先相加，再用整数性'),
    t('Let k be the number of inner tiles. Adding the twelve strict inequalities gives a strict lower bound. The circle budgets give the upper bound.','记内块总数为 k。十二条严格不等式相加得到严格下界，各条圆周的总量限制给出上界。'),
    ['M + E < Σᵢ F(Qᵢ) + kE/3 ≤ M + kE/3','E < kE/3   ⇒   k > 3   ⇒   k ≥ 4'],
    t('This is the whole counting step. The substantial verification is the uniform one-square bound used just above. The second measure will turn this count into equality.','计数这一步就是这么短。真正需要大量核验的是刚才对所有单块位置都成立的下界。下一组测度要把这个计数逼到取等。')]
  ],
  t('What would fail if the single-square lower bound used ≥ instead of >?','如果单块下界只有大于等于，哪一步会失效？'),
  t('We would obtain k ≥ 3. The case k = 3 would remain possible. Integrality only helps after the strict comparison has ruled out three.','最终只能得到 k ≥ 3，三块的情况还在。得先用严格不等式排除三，整数性才能把结论推到四。')
 ],
 [
  t('Why is the disk of radius √2 enough?','为什么盖住半径 √2 就够了？'),
  [
   [t('Locate the first gap in the cross','找到十字的第一个缺口'),
    t('The two bars of the cross reach the coordinate value 2, but on a diagonal they end at (1,1) and its reflections. For a point (u,v) in the disk of radius √2, the two absolute coordinates cannot both exceed one.','十字两臂沿坐标轴伸到了 2，可沿对角线只到 (1,1) 和它的镜像。在半径 √2 的圆盘里，点 (u,v) 的两个坐标绝对值不可能同时超过一。'),
    ['u² + v² ≤ 2   ⇒   min(|u|,|v|) ≤ 1','max(|u|,|v|) ≤ √2 < 2'],
    t('The point belongs to at least one bar. A disk of radius 2 would reach (1.2,1.2), which neither bar contains. The second score G uses radii only up to 1.32, safely inside √2.','因此这个点至少落在一条臂里。半径为 2 的圆盘却包含 (1.2,1.2)，它不在任一条臂里。第二个分数 G 最远只用到半径 1.32，完全落在 √2 内。')],
   [t('Combine angles with areas','把圆周上的角度和圆盘里的面积放在一起'),
    t('Write Dᵣ(Q) for the area of Q inside the disk of radius r. A thin ring of radius s and thickness ds contributes approximately s Aₛ(Q) ds, which explains the area integral.','记 Dᵣ(Q) 为方块与半径 r 圆盘的相交面积。半径 s、厚度 ds 的薄环大约贡献 s Aₛ(Q) ds，这就给出了面积积分。'),
    ['Dᵣ(Q) = ∫₀ʳ s Aₛ(Q) ds','G(Q) = Σᵣ bᵣ Aᵣ(Q) + Σᵣ cᵣ Dᵣ(Q)'],
    t('The circle weights are nonnegative. Some disk coefficients cᵣ are negative, so we have to check what weight a point actually receives before using a total budget.','圆周权重非负。圆盘系数 cᵣ 中却有负数，所以使用总量限制前，得先看一个点实际分到了多少权重。')],
   [t('Add every disk that contains a point','把覆盖同一点的圆盘全部算进来'),
    t('A point at distance s receives weight from exactly those disks of radius r ≥ s. At s = 1.13 only the last two disks contribute. Multiply by 10¹⁰ to use integers.','离圆心距离 s 的点，恰好被所有半径 r ≥ s 的圆盘盖住。在 s = 1.13 处，只有最后两个圆盘贡献。把数值放大 10¹⁰ 倍，用整数计算。'),
    ['13,368,422,375 − 8,279,523,065','= 5,088,899,310 > 0'],
    t('Sort the radii and sum from each entry to the end. All such sums are nonnegative. This gives nonnegative area density everywhere. The entire score is supported where the example cross has no gaps.','按半径从小到大排好，从每一项一直加到末尾。所有这样的后缀和都非负，因此每一处的面积密度都非负。整个分数只分布在示例十字完整覆盖的区域里。')]
  ],
  t('Beyond radius 1.14 all area weights vanish. Can a tile still receive a score there?','超过半径 1.14 后，面积密度全为零。方块在那以外还可能得到分数吗？'),
  t('Yes. The angular part still counts arcs on circles up to radius 1.32. Coverage must include both parts of G.','可以。角度部分还会计入若干圆周上的弧，最远到 1.32。十字的覆盖范围需要同时包含这两部分。')
 ],
 [
  t('How can a total determine every single square?','一个总数，怎么能反过来确定每一块？'),
  [
   [t('Use the example to measure the whole supply','先用示例构型算出总量'),
    t('In local coordinates a central square of the cross has center P and an arm square has center T. Let α and β be their respective scores. Every point carrying weight lies in the cross. Shared edges have zero weight, so adding the twelve scores counts the entire supply once.','在各自的局部坐标中，十字中心的方块中心为 P，臂上的方块中心为 T。把两种得分分别记作 α 与 β。所有带权的点都在十字里，而公共边的测度为零，所以十二块的得分之和正好把总量算了一遍。'),
    ['P = (½,½),   T = (3/2,½)','α = G(P),   β = G(T)','G(ℝ²) = 4α + 8β']],
   [t('Prove sharp prices for arbitrary squares','再给任意方块找精确下界'),
    t('The key one-square lemma says an inner tile scores at least α, with equality only at P. An outer tile scores at least β, with equality only at T. Also α > β. Why can the proof check many positions at once? Consider a whole box of centers.','关键的单块引理说，内块至少得 α 分，只有 P 取等。外块至少得 β 分，只有 T 取等。还有 α > β。证明为什么能一次检查许多位置？考虑整盒中心坐标。'),
    ['x ∈ [l,u],   y ∈ [v,w]','[u−½,l+½] × [w−½,v+½] ⊆ Q(x,y)'],
    t('Every square in the box contains that common rectangle, when nonempty. Its score gives a lower bound because the measure is nonnegative. Smaller boxes improve the estimate. Close to equality, the paper also controls derivatives to isolate the two minima.','只要这个公共矩形非空，盒子里的每个方块都包含它。测度非负，矩形得分就给出了统一下界。盒子越小，估计能越精细。接近取等时，论文还控制导数，隔离出这两个唯一极小位置。')],
   [t('Account for every bit of excess','看看还能不能多占一点'),
    t('Now forget the example and take any packing. From the first measure k ≥ 4. Subtract the total supply from the lower bound for these twelve squares.','现在放下示例，拿出任意一组摆法。第一组测度已经证明 k ≥ 4。把十二块的得分下界减去全部可用总量。'),
    ['kα + (12−k)β − (4α + 8β)','= (k−4)(α−β) ≥ 0'],
    t('The actual sum cannot exceed the supply. Hence k = 4. Even one tile above its own minimum would overspend. Every tile is forced to P or T in its own frame. The far vertex of T is (2,1), already at radius √5.','实际总分不能超过总量，所以 k = 4。哪怕有一块比它自己的最低分多一点，总分也会超出。每一块在自己的局部坐标中都被迫处于 P 或 T。T 的最远顶点是 (2,1)，半径已经达到 √5。')]
  ],
  t('What would the total tell us if α and β were equal?','如果 α 和 β 相等，这个总数还能告诉我们什么？'),
  t('The excess would vanish for every k. Equality of the total would still force each tile to its minimum, but this subtraction alone would no longer pick out k = 4.','此时无论 k 是多少，差值都为零。总分取等仍能逼出每一块都取最低分，但光靠这次相减就无法确定 k = 4。')
 ],
 [
  t('How do twelve local pictures become a single cross?','十二幅局部图，怎样拼成唯一的十字？'),
  [
   [t('Zoom in at the origin','把圆心附近放大'),
    t('A P square has one vertex at the origin. On a sufficiently small circle around that vertex its interior cuts out exactly an open quarter-circle. Four such arcs have disjoint interiors and together use all 360°. Their endpoints must meet in cyclic order.','每个 P 方块都有一个顶点在圆心。以这个点为心画一个很小的圆，方块内部恰好截出一段开四分之一圆弧。四段弧互不重叠，又用完了全部 360°，所以端点必须首尾衔接。'),
    ['4 × 90° = 360°','[−1,1] × [−1,1]'],
    t('Their sides now use the same two perpendicular axes. After one common rotation, the four central tiles fill the square displayed above.','于是四块都沿着同一对垂直轴。整体旋转一次，它们就恰好铺满上面这个中央大正方形。')],
   [t('Follow the closest vertex of an outer tile','找到外块离圆心最近的顶点'),
    t('In its own frame a T square occupies [1,2] × [0,1]. Its unique nearest point to the origin is (1,0). In the common picture this vertex must lie on the unit circle. Every point of that circle except the four axis points is strictly inside one of the central tiles.','T 方块在自己的坐标里占据 [1,2] × [0,1]，离圆心最近的点只有 (1,0)。回到公共坐标，这个顶点一定在单位圆上。单位圆除四个坐标轴交点外，每一点都落在某个中央方块的内部。'),
    ['(1,0),   (0,1),   (−1,0),   (0,−1)'],
    t('If an outer vertex were strictly inside a central tile, nearby interior points of the outer square would be there too. Only these four side midpoints remain.','若外块的顶点钻进了中央方块内部，靠近它的一些外块内点也会钻进去。于是只剩下这四个边中点。')],
   [t('Use every remaining position','把最后八个位置用完'),
    t('From a midpoint one edge of T goes radially outward. The other follows the tangent in one of two directions. At (1,0) this means one square directly above and one directly below the positive horizontal axis.','从边中点出发，T 的一条边沿半径向外，另一条沿切线，可以选两个方向。例如在 (1,0) 处，一块贴着正横轴上方，另一块贴着下方。'),
    ['4 × 2 = 8'],
    t('There are eight outer tiles and these eight positions cannot be reused. All must be filled. This proves uniqueness up to rotation and relabeling, along with the minimum radius.','外块一共八块，八个位置没有一个能重复使用，只能全部填满。这样除了最小半径，还得到了忽略整体旋转与编号之后的唯一性。')]
  ],
  t('Could thirteen tiles fit in the same disk if we changed everything?','如果全部重新摆，这个圆盘有可能容纳十三块吗？'),
  t('Delete any one of the thirteen. Each remaining set of twelve must contain exactly four inner tiles. Compare deleting i and deleting j. Their inner indicators must be equal, for every i and j. Then every twelve would have either zero or twelve inner tiles, never four.','任删一块，剩下十二块都必须恰有四块在内。比较删第 i 块和删第 j 块，可知它们的内块指示量相等。任意两块都如此，那剩下十二块就只能全在内或全在外，不可能恰有四块在内。')
 ]
 ][step-1];
}
