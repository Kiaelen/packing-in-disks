'use strict';
/* A guided reading of the proofs. Each panel links to its formal or paper source.
   The diagrams deliberately separate exact statements from numerical experiments. */
function ProofPage(ui, page){
const {n,step,zh}=page;
const {main,$,icon,t,url,counts,link,lean,paper,paperRoot,radius,num}=ui;
const R=radius(n),src=lean(n),pdf=paper(n),paper11=paperRoot+'eleven-squares/papers/eleven/';
const parallel=paperRoot+'eleven-squares/papers/parallel/main.pdf';
const lessons={
10:[
 [t('Construction','构造'),t('Four corners, six sliders','四角固定，六块可滑'),
 t('Place four unit squares at the centers $(\\pm 1,\\pm 1)$. A far corner is at $(1.5, 1.5)$, so the distance to the origin gives a first candidate for the radius.','先把四块单位正方形的中心放在 $(\\pm 1,\\pm 1)$。最远的一处顶点是 $(1.5, 1.5)$，它到原点的距离给出候选半径。'),
 "\\sqrt{(3/2)^2+(3/2)^2}=\\frac3{\\sqrt2}",
 t('The top and bottom squares slide independently. Four more slide along the horizontal axis. Their centers must stay at least one unit apart. Try changing one position at a time.','上下两块可各自竖直滑动。另四块沿横轴滑动，相邻中心至少相距一个单位。试着逐个移动它们。'),
 t('How far can a square slide?','沿轴最多能滑多远？'),
 t('For center $(x, 0)$, the most distant corner has squared distance $(|x|+\\tfrac{1}{2})^{2}+\\tfrac{1}{4}$. The wall requires this to be at most $9/2$, so $|x|\\le L=(\\sqrt{17}- 1)/2$. The vertical centers have distances in $[1, L]$. The four horizontal coordinates lie in $[-L, L]$ in order with gaps at least one. Every such choice works. This establishes an upper bound.','中心在 $(x, 0)$ 时，最远顶点的距离平方是 $(|x|+\\tfrac{1}{2})^{2}+\\tfrac{1}{4}$。它不能超过 $9/2$，因此 $|x|\\le L=(\\sqrt{17}- 1)/2$。上下两块的中心距可取 $[1, L]$，中间四块横坐标依次落在 $[-L, L]$ 内且间距至少为一。任一这样的选择都可行，给出了半径上界。'),
 pdf,t('Construction in the paper','论文中的构造')],
 [t('Arcs','圆弧'),t('Eight slices of a circle','八段圆弧恰好一圈'),
 t('Draw a smaller circle through the packing. Choose its radius so that a chord of length one cuts off exactly $45^\\circ$. Move the slider to see why the choice matters.','在构型里画一条同心测试圆，让长为一的弦恰好对应 $45^\\circ$ 圆心角。拉动滑块，观察半径的选择为什么重要。'),
 "r=\\frac1{2\\sin22.5^\\circ}\\approx1.306563",
 t('For any competing packing of radius at most $\\frac{3}{\\sqrt{2}}$, every square outside a small central class covers at least $45^\\circ$ on this circle. Different squares can share endpoints, but no arc of positive length. At most eight squares can be outside the class.','对半径不超过 $\\frac{3}{\\sqrt{2}}$ 的任一候选摆法，除了一小类靠近圆心的方块，其余每块在这条圆上至少占 $45^\\circ$。不同方块可以共享端点，但不能共享有正长度的弧。因此这类例外之外最多八块。'),
 t('Which squares are exceptions?','例外是哪些方块？'),
 t('Use the square’s own axes to express its center relative to the disk center as $(a, b)$. A square is narrow when $a^{2}+ b^{2}\\lt 1$ and $\\max(|a|,|b|)\\lt 0.80657$. The universal arc bound takes a separate geometric argument. The colored arcs here are computed for one example.','用与该方块两边平行的坐标轴表示它相对圆心的中心坐标 $(a, b)$。当 $a^{2}+ b^{2}\\lt 1$ 且 $\\max(|a|,|b|)\\lt 0.80657$ 时，把它归为窄类。图中只计算一个构型的彩色圆弧，普适的弧长下界另需几何论证。'),
 pdf,t('Arc bound in the paper','论文中的圆弧下界')],
 [t('Counting','计数'),t('A margin of one','只差一个单位'),
 t('Let I count centers at distance less than one, and $K$ the narrow squares among them. The arc test gives $K\\ge 2$. A weighted sum over eleven test circles gives another necessary condition.','记 $I$ 为中心距严格小于一的块数，$K$ 为其中的窄类块数。上一条弧长界给出 $K\\ge 2$。对十一条测试圆加权求和，还能得到一个必要条件。'),
 "670\\,000+66\\,300 I+21\\,600 K\\allowbreak \\le999\\,999",
 t('Try $I= 4$ and $K= 3$. The required total is 1,000,000. Increasing either count only makes the excess larger. Since $K\\le I$, the possibilities reduce to $K= 2$ or $I= K= 3$.','试取 $I= 4$、$K= 3$，需要的总量恰好是 1,000,000。任一计数再增加只会超出更多。由于 $K\\le I$，只需考虑 $K= 2$ 或 $I= K= 3$。'),
 t('Where do the integers come from?','这些整数从何而来？'),
 t('Lean certifies a charge of at least 67,000 for every square, another 66,300 for every inner one and another 21,600 for every narrow one. Normalized total mass is at most 999,999 in these units. The original paper uses 155,200 per narrow square. Here the Lean bound is 154,900. Both are sufficient.','Lean 核验的下界给每块计入至少 67,000，内块再加 66,300，窄类再加 21,600。在这个尺度上可用总量至多是 999,999。原论文给窄类的下界是 155,200，图中用的是 Lean 的 154,900，两者都足够。'),
 src+'AutoCert.lean#L347',t('Weighted circle certificate','加权圆证书')],
 [t('Exclusion','排除'),t('Order matters','环绕次序很重要'),
 t('Suppose there are three narrow squares and seven outer ones. Each outer square supplies an angular marker. Neighboring markers must be at least $45^\\circ$ apart. This leaves just $45^\\circ$ of spare angle around the whole circle.','假设有三块窄类和七块外块。每个外块提供一个角度标记，相邻标记之间至少相隔 $45^\\circ$，整圈只剩 $45^\\circ$ 可以分配。'),
 "360^\\circ-7\\cdot45^\\circ=45^\\circ",
 t('A cut associated with each narrow square divides the markers into three groups. Rotate the cut in the sketch. The counts change, but they always sum to seven. The proof checks which gaps are geometrically possible for each cyclic count.','每个窄类方块给出一条分界射线，把标记分成三组。转动示意图中的射线，三组数量会变化，总和一直是七。证明按环绕计数检查每种间隙能否在几何上实现。'),
 t('How do the cases fail?','这些情形为何都不成立？'),
 t('In one refinement let $L$ and $U$ bound a marker-free interval relative to each inner frame. With $m\\gt 0$ markers between two cuts, the frame gap is at least $U_{i}- L_{j}+(m- 1)45^\\circ$. Combining this with separation bounds over 12 cyclic cases forces incompatible angle sums. The diagram illustrates counting only. The linked proof handles all cuts and refinements.','在一次细分中，用 $L$、$U$ 描述相对内块坐标系不含标记的区间。两条分界线间若有 $m\\gt 0$ 个标记，两坐标系的夹角至少为 $U_{i}- L_{j}+(m- 1)45^\\circ$。把它与分离轴下界合用，12 种循环情形都产生角度和的矛盾。图中只演示计数，链接中的证明覆盖全部细分。'),
 src+'THREE.md',t('The three-square exclusion','三窄块排除证明')],
 [t('Equality','等号'),t('No room for eleven','第十一块放不下'),
 t('Only $K= 2$ remains. Eight arcs of at least $45^\\circ$ must fill the circle exactly. At a shared endpoint the two squares must occupy opposite radial sides. The equality cases therefore alternate, forcing four corners. A corner at $(1.5, 1.5)$ forces the radius back up to the construction.','只剩 $K= 2$。八段至少 $45^\\circ$ 的圆弧恰好占满一圈。公共端点处，相邻两块只能分别占据径向的内外两侧。等号类型必须交替出现，从而确定四个角块。顶点 $(1.5, 1.5)$ 把半径下界推回构造的数值。'),
 "R_{10}=\\frac3{\\sqrt2}\\approx2.12132034",
 t('The other six squares have exactly the freedom in the first diagram. What about an eleventh square? It would force $K\\ge 3$, and hence $I\\ge 3$. Even this cheapest possible count exceeds the available mass.','其余六块的自由度恰好如第一幅图所示。如果放第十一块，弧长计数迫使 $K\\ge 3$，从而 $I\\ge 3$。即便按最低计数也会超出可用总量。'),
 t('Check the arithmetic','核对算术'),
 t('For $n$ squares at this radius, use $n- K\\le 8$ and $67{,}000 n+ 66{,}300 I+ 21{,}600 K\\le 999{,}999$. At $n= 11$ the left side is at least 1,000,700. Any larger packing would contain an eleven-square subpacking.','在这个半径下，$n$ 块必须满足 $n- K\\le 8$ 和 $67{,}000 n+ 66{,}300 I+ 21{,}600 K\\le 999{,}999$。令 $n= 11$，左侧至少为 1,000,700。更多块的摆法也必定包含十一块。'),
 src+'Challenge.lean',t('Exact theorem statements','精确定理陈述')]
],
11:[
 [t('Slider','滑块'),t('One square slips through','仅余一块能滑动'),
 t('Four tilted squares help the disk shrink a little further than any parallel arrangement. Ten squares form a fixed frame. Square 7 has a fixed horizontal position, yet it can move vertically.','四块斜放的正方形让圆盘比任何平行摆法都能再缩小一点。十块构成固定骨架，第 7 块的横坐标也固定，但它可以上下移动。'),
 "L_7\\approx-0.397530,\\quad U_7\\approx-0.319324",
 t('Move the slider to either end. At the lower limit square 7 rests on square 6. At the upper limit its top right corner touches the tilted side of square 8. Both endpoints work.','把滑块移到两端。最低处，第 7 块的底边落在第 6 块上。最高处，它的右上角碰到第 8 块的斜边。两个端点都可取到。'),
 t('How much does turning help?','旋转能省下多少？'),
 t('With all sides parallel the best radius is about 2.21564940. Allowing rotation saves about 0.00178256. The height endpoints shown here are rounded. The exact model defines both using its isolated root.','边全部平行时，最优半径约为 2.21564940。允许旋转后节约约 0.00178256。这里的高度端点经过舍入，精确值由模型中隔离出的根定义。')+' '+link(parallel,t('Parallel case','平行情形')),
 src+'ElevenModel.lean',t('Exact coordinate model','精确坐标模型')],
 [t('Directions','方向'),t('Count between the rays','数一数射线之间的方块'),
 t('Could a completely different arrangement fit in a smaller disk? The global proof starts with any competitor of radius at most 2.21386685. It forces three centers strictly inside the unit circle and eight outside that inner class.','完全不同的构型能否装进更小的圆盘？全局证明从任意半径不超过 2.21386685 的候选出发，先推出恰有三个中心严格落在单位圆内，另有八块不属于这类。'),
 "11=3+(2+3+3)",
 t('Draw rays from the origin through the three inner centers. Count the other centers between consecutive rays. In this packing the counts are $2, 3$ and 3. Select a sector to isolate its outer squares.','从圆心向三个内块中心作射线。按绕圆次序，数每对相邻射线之间的其余中心。在这个构型中数量为 2、3、3。点选一个扇区，看看它包含哪些外块。'),
 t('Why keep the order?','为什么要保留次序？'),
 t('A count of eight outer squares forgets which ones must fit between the same neighbors. After the angular exclusions, only the cyclic types $(2, 2, 4)$ and $(2, 3, 3)$ survive, up to rotation of the list and reversal.','只记外块共八块，会丢掉哪些块必须挤在同一对邻居之间的信息。由角度界排除其余情形后，忽略循环移位和反向，只剩 $(2, 2, 4)$ 与 $(2, 3, 3)$。'),
 pdf,t('Global reduction in the paper','论文中的全局约化')],
 [t('Two cases','两种情形'),t('The same four squares','两条路径共用四块'),
 t('In the $(2, 2, 4)$ case, follow the two paths in the diagram. Both pass through the four gold positions. Optimizing each path on its own could place those four squares differently. A packing has to use the same four positions twice.','在 $(2, 2, 4)$ 的情形，沿图中的两条路径走一遍。它们都经过金色的四个位置。分别优化两条路径，可能会把这四块放在不同位置。真实摆法必须让两条路径共用同一组位置。'),
 "O_4,\\ O_5,\\ O_6,\\ O_7",
 t('Keeping those coordinates shared makes the two bounds incompatible. For $(2, 3, 3)$, a finite cover of coordinate and angle intervals confines any survivor to a neighborhood of the contact model.','保留这组共享坐标，两条路径的约束就无法同时满足。对 $(2, 3, 3)$，证明用有限个坐标与角度区间覆盖全部可能，把剩余候选限制在接触模型附近。'),
 t('What does the computation prove?','计算到底排除了什么？'),
 t('The paper uses 31 regions and further arguments inside them. Finishing the search accounts for the regions. Separate arguments inside each one are essential. The Lean proof subdivides the problem differently. Both approaches bound whole sets of positions.','论文用到 31 个区域，并在各区域内继续论证。搜索完成说明候选落入这些区域，区域内部的证明仍然必需。Lean 证明的细分方式不同。两条路线都对整组位置给出界。')+' '+link(src+'Proof233.md',t('The $(2, 3, 3)$ cover','$(2, 3, 3)$ 的覆盖')),
 src+'Proof224.md',t('Shared positions in $(2, 2, 4)$','$(2, 2, 4)$ 的共用位置')],
 [t('Contacts','接触'),t('What locks the frame?','骨架是怎样锁定的？'),
 t('Choose the axes of square 7 as a reference. At an interior height, ten vertices meet the wall and fourteen pairs of squares touch. Toggle the layers to see which contacts enter the model.','以第 7 块的两条边为坐标方向。高度取区间内部时，有十个顶点触壁，十四对方块接触。切换图层，看看模型用到了哪些接触。'),
 "10+14+2=26",
 t('The contact equations and two direction normalizations give a system in 26 unknowns. A rational box isolates a unique root. Its last coordinate is the radius. A separate local argument rules out every smaller nearby radius.','接触方程加上两个方向归一化方程，构成有 26 个未知数的方程组。一个有理区间盒隔离出唯一的根，其最后一维就是半径。还需要局部论证，才能排除附近更小的半径。'),
 t('Why is counting equations insufficient?','为什么不能只数方程？'),
 t('The number of equations does not guarantee independence or uniqueness. Also, contacts are inequalities for a rival packing. The proof controls those inequalities near the isolated model and then uses the global reduction to cover all rivals.','方程个数不能保证独立性或唯一性。对其他摆法，接触条件还是不等式。证明在隔离出的模型附近控制这些不等式，再由全局约化覆盖所有候选。'),
 src+'ElevenModel.lean',t('Equations in Lean','Lean 中的方程组')],
 [t('Stability','稳定性'),t('Almost as small','只把半径放宽一点'),
 t('After aligning the packing, 31 constrained position and angle errors are each at most $201\\Delta$. The free height can stray at most $402\\Delta$ beyond its allowed interval. These bounds apply up to radius 2.21386685.','将构型对齐后，31 个受约束的位置和角度误差各自不超过 $201\\Delta$。自由高度到允许区间的距离至多为 $402\\Delta$。这些界适用于不超过 2.21386685 的半径。'),
 "\\Delta=\\frac{r^2-R_{11}^2}{2R_{11}}",
 t('At the exact minimum, $\\Delta$ vanishes. Ten squares are fixed in the chosen frame and the height of square 7 can use its entire interval. Distinct heights remain distinct even after rotations, reflections and relabeling.','在精确最小值处，$\\Delta$ 归零。选定坐标系后，十块被固定，第 7 块仍能用完整的高度区间。即使允许旋转、反射、重新编号，不同高度的构型也不等价。'),
 t('How many fit?','这个半径能放几块？'),
 t('The radius is the isolated root coordinate, approximately 2.21386684613328644884. Twelve squares need $\\sqrt{5}$. Thus the disk holds exactly eleven from this minimum up to, but excluding, $\\sqrt{5}$. The graph uses the paper’s coordinates for the stability estimates.','半径是隔离根的坐标，约为 2.21386684613328644884。十二块需要 $\\sqrt{5}$。因此从这个最小半径起到 $\\sqrt{5}$ 之前，容量恰为十一。稳定性图使用论文坐标。'),
 paper11+'formal.tex',t('Stability in paper coordinates','论文坐标下的稳定性')]
],
12:[
 [t('Construction','构造'),t('Cut off four corners','切去四个角'),
 t('Start with a four-by-four grid of unit squares. Remove the four corner cells and let the circle shrink until it reaches the next vertices.','从四乘四的单位方格阵出发。去掉四个角上的方格，把圆缩小到刚好碰到下一层顶点。'),
 "R_{12}\\le \\sqrt{2^2+1^2}=\\sqrt5",
 t('This gives an upper bound. Count the squares with center distance at most one and call the count $k$. The cross has $k= 4$. We will force the same count in any competing packing, then use equality to recover every square.','这给出了半径上界。把中心距不超过一的方块叫内块，记内块数为 $k$。十字里 $k= 4$。接下来要迫使任意竞争摆法都有这个块数，再利用等号把每块找回来。'),
 t('What does the drawing prove?','这一幅图证明了什么？'),
 t('Each corner lies inside the disk, and the disk is convex, so it contains the whole square. Grid interiors are disjoint. This gives an upper bound on the least radius.','每个顶点都在闭圆盘内，圆盘又是凸的，所以整块都在盘内。网格内各块的内部互不相交。这给出了最小半径的上界。'),
 pdf,t('Cross construction','十字构型')],
 [t('Counting','计数'),t('At least four inside','里面至少有四块'),
 t('The first test must exclude $k\\le 3$. Add the angles captured on thirteen circles with positive weights to form a score $F$. The full circles carry $M$ in all. Reserve $E\\gt 0$ more and give only inner squares the bonus $E/3$.','第一道检验要排除 $k\\le 3$。用十三条同心圆上的角度加权形成得分 $F$，所有圆合计能提供 $M$ 分。另留 $E\\gt 0$ 分，专给内块补分，每块补 $E/3$。'),
 ["F(Q)+\\frac E3\\,\\chi(Q)>\\frac{M+E}{12}","M+E\\lt M+\\frac{kE}{3}\\implies k\\ge4"],
 t('Sum the first line over all twelve. The total exceeds $M+ E$. Since the arcs themselves contribute at most $M$, the bonuses must exceed $E$. Three bonuses only tie. The derivation below builds this test as a linear program.','第一行对十二块相加，总分严格超过 $M+ E$。圆弧最多贡献 $M$，所以补分必须超过 $E$。三份只能打平，至少得有四份。下方推导从一个线性规划开始构造这道检验。'),
 t('Where does the estimate come from?','这条估计从哪里来？'),
 t('The indicator $\\chi$ equals one for an inner square and zero otherwise. A single-square bound covers every center and orientation permitted by a wall of radius $\\sqrt{5}$. Different squares can share only finitely many points on each circle, so their angular scores sum to at most $M$.','内块的指示量 $\\chi$ 为 1，外块为 0。单块估计覆盖半径 $\\sqrt{5}$ 内所有允许的中心和朝向。不同方块在各测试圆上至多共用有限个点，因此角度得分之和至多为 $M$。'),
 pdf,t('First measure and weights','第一组测度及权重')],
 [t('Coverage','覆盖'),t('How much does the cross cover?','十字能盖住多大的圆？'),
 t('The second test must also control equality. Give inner and outer squares minimum costs $\\alpha$ and $\\beta$ with $\\alpha\\gt\\beta$. We want the cross to use the entire supply. Combine circle angles with disk areas and keep the support inside radius 1.32.','第二道检验还要追踪等号。设内外两类的最低分为 $\\alpha$ 和 $\\beta$，其中 $\\alpha\\gt\\beta$。希望十字恰好用尽全部可用分数。把圆周角度和圆盘面积结合起来，并把权重都放在半径 1.32 之内。'),
 ["D_r(Q)=\\int_{0}^{r}s\\,A_s(Q)\\,ds","G(Q)=\\sum_r b_r A_r(Q)+\\sum_r c_r D_r(Q)","1.32\\lt\\sqrt2,\\quad G(C)=4\\alpha+8\\beta"],
 t('Here $C$ is the cross. $A_s(Q)$ is the angle covered at radius $s$. A thin ring contributes its arc length times its thickness to $D_r(Q)$. The lower limit is the number $0$. The cross covers the disk of radius $\\sqrt{2}$, so the four inner and eight outer pieces together use all of $G$.','$C$ 表示十字，$A_s(Q)$ 是方块在半径 $s$ 的圆上截得的角度。面积 $D_r(Q)$ 从半径 $0$ 积起，每道薄环贡献弧长乘以厚度。十字能盖满半径 $\\sqrt{2}$ 的圆盘，所以它的四块内块和八块外块恰好用尽 $G$ 的总量。'),
 t('Why stop at $\\sqrt{2}$?','为什么只能到 $\\sqrt{2}$？'),
 t('For example $(1.2, 1.2)$ lies inside the disk of radius two and outside the cross. Radius 1.32 already accounts for every component of $G$. The signed area weights combine to give a nonnegative density at every radius.','例如 $(1.2, 1.2)$ 位于半径二的圆盘内，却在十字以外。半径 1.32 已经包含 $G$ 的全部分量。带正负号的面积权重相加后，每个半径处的总密度均非负。'),
 pdf,t('Support of the second measure','第二组测度的支撑')],
 [t('Equality','等号'),t('Every inequality is tight','所有不等式都取等号'),
 t('Once we know that no inner or outer square beats its target score, we can add the twelve bounds. Try changing the inner count $k$ by one.','只要证明没有内块或外块能低于各自的目标分数，就能把十二条下界相加。试着把假设的内块数 $k$ 改动一块。'),
 ["k\\alpha+(12-k)\\beta\\le4\\alpha+8\\beta","(k-4)(\\alpha-\\beta)\\le0\\implies k\\le4"],
 t('Since $\\alpha\\gt\\beta$, a fifth inner square would cost too much. Together with $k\\ge 4$ this leaves equality everywhere. Below, we prove the two minima from the sampled search, the interval cover and the local derivative tests.','因为 $\\alpha\\gt\\beta$，第五块内块会让总分超标。结合 $k\\ge 4$，只剩处处取等。下方会从抽样搜索讲到区间覆盖和局部导数检验，证明这两个分数确实是最小值。'),
 t('What are $\\alpha$ and $\\beta$?','$\\alpha$ 和 $\\beta$ 是什么？'),
 t('They are the exact $G$ scores at the two equality positions, approximately 0.89245370 and 0.33917132. The displayed totals are rounded. The comparison in the proof uses the exact scores.','它们是两种等号位置处 $G$ 的精确值，约为 0.89245370 与 0.33917132。图中总量经过舍入，证明比较的是精确分数。'),
 pdf,t('Single-square equality cases','单块等号条件')],
 [t('Rigidity','刚性'),t('The cross is forced','只能摆成十字'),
 t('At equality an inner center has coordinate magnitudes $(\\tfrac{1}{2},\\tfrac{1}{2})$ in the square’s own axes. Each such square has a vertex at the origin. The four right angles fit together there, forming a two-by-two block.','等号成立时，在方块自身的坐标系中，内块中心的坐标绝对值为 $(\\tfrac{1}{2},\\tfrac{1}{2})$，所以每块都以圆心为顶点。四个直角拼满一周，组成二乘二方阵。'),
 "R_{12}=\\sqrt5\\approx2.23606798",
 t('An outer center has magnitudes $(\\tfrac{3}{2},\\tfrac{1}{2})$, up to swapping axes. Its nearest corner is one unit from the origin. On the unit circle only the four side midpoints avoid the interiors of the central squares. Two positions at each midpoint force the cross, up to rotation and relabeling.','交换坐标轴后，外块中心坐标的绝对值为 $(\\tfrac{3}{2},\\tfrac{1}{2})$，最近顶点距圆心为一。单位圆上只有四条边的中点能避开内块的内部。每个中点恰能接两块，于是只能摆成十字，允许整体旋转和重编号。'),
 t('Can a thirteenth square fit?','能否再放第十三块？'),
 t('Deleting any one of thirteen would leave a twelve-square packing, always with four inner squares. There would have to be both inner and outer squares. Deleting an inner one and deleting an outer one would give different inner counts, a contradiction.','若有十三块，任删一块都留下十二块，且必有四块是内块。因此原摆法兼有内外块。分别删一块内块或外块，得到的内块数必然不同，矛盾。'),
 src+'Challenge.lean',t('Exact theorem statements','精确定理陈述')]
]};
if(n<10)lessons[n]=HexLessons(ui,n);
const total=lessons[n].length;
const [label,title,opening,equation,explanation,why,more,source,ref]=lessons[n][step-1];
const basics=url('proof',n,step),detail=basics+'/derive';
const walk=ProofReadings(ui,page);
const next=step===total?url('verify',n):url('proof',n,step+1);
const prev=step===1?url('story',n):url('proof',n,step-1);
const moves=()=>`<div class="turn-page">
 <a class="button quiet" href="${prev}">${step===1?t('Back to story','返回故事'):t('Previous','上一步')}</a>
 <a class="button primary" href="${next}">${step===total?t('See verification','查看核验'):t('Next step','下一步')}</a></div>`;
main.innerHTML=`<section class="wrap explorer">
 <div class="topline"><div class="kicker">${t('Proof explorer','证明导览')}</div>${counts('proof',n)}</div>
 <nav class="steps" style="--length:${total}" aria-label="${t('Proof steps','证明步骤')}">${lessons[n].map(([name],i)=>`<a href="${url('proof',n,i+1)}" ${i+1===step?'aria-current="step"':''} class="${i+1<step?'seen':''}"><span>${i+1}</span>${name}</a>`).join('')}</nav>
 <div class="proof-grid">
   <article class="proof-copy"><span class="step-name">${t('Step','步骤')} ${step} / ${total} · ${label}</span>
     <h1>${title}</h1><p>${opening}</p><div class="formula">${DiskMath.block(equation)}</div><p>${explanation}</p>
   </article>
   <figure class="diagram" id="diagram" aria-label="${title}"></figure>
   <div class="go-deeper"><a class="read-steps" href="${detail}">${icon('book',19)}${t('Work through the derivation','跟着推导')}<span aria-hidden="true">↓</span></a>
    <a class="long-read" href="${url('proof',n,'guide')}">${t('Read all steps together','从头连读整篇推导')} <span aria-hidden="true">→</span></a><details><summary>${why}</summary><p>${more}</p></details>
    <div class="paper-cite">${icon('document',17)} ${link(source,ref)}</div>${moves()}</div>
 </div>
 <section class="walk" id="scene-derive" tabindex="-1" aria-labelledby="walk-heading">
  ${walk.html}
  <a class="long-read" href="${url('proof',n,'guide')+'/'+step}">${t('Continue here in the full derivation','在整篇推导中从这一步接着读')} <span aria-hidden="true">→</span></a>
  <div class="after-walk"><a class="back-to-diagram" href="${basics}">↑ ${t('Back to the diagram','回到本步图解')}</a>${moves()}</div>
 </section>
 <p class="scope">${t('This guide explains the argument through examples. The','这里通过实例串起证明思路。完整的普适估计、分支论证和等号条件见')} ${link(pdf,t('paper','论文'))} ${t('and the','及')} ${link(src+'Solution.lean',t('Lean proof','Lean 证明'))}${t(' give the full bounds and case analysis.','。')}</p>
</section>`;
if(n<10)HexPanel(ui,page,$('#diagram'));else ProofDiagram(ui,page);
walk.bind();
}
