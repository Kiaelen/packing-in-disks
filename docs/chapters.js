'use strict';
/* An essay pairs each experiment with its mathematical scope. Numbers refer to
   a proof diagram. Named figures are shared with the geometry laboratory. */
function Essay(ui,n){
const {t,link}=ui;
const D=(title,history,question)=>({title,history,question});
const S=(kind,step,title,start,body,equation,end)=>({kind,step,title,start,body,equation,end});
const Q=(question,answers,index,explain)=>({question,answers,index,explain});
const archive=link('https://erich-friedman.github.io/packing/'+(n<10?'hexincir':'squincir')+'/',t('Friedman’s table','Friedman 的构型表'));
const hexOrigin=t('In March 2026, Maurizio Morandi supplied the layouts for four and five hexagons listed in '+archive+'.','2026 年 3 月，Maurizio Morandi 给出了四块和五块的摆法，收录在 '+archive+' 中。');
const angles=n===4?'$90^\\circ$':'$72^\\circ$',run=n===4?'0.91':'1.25',seen=n===4?'$87.16^\\circ$':'$69.43^\\circ$';
const rays=S('rays',n===4?2:3,
 t('A pair that defeats the obvious proof','只拿两块，就能把这个猜想推翻'),
 t('Draw a ray from the origin to each center. If every pair of rays had a gap of at least '+angles+', the proof would almost write itself. Slide these two tiles to the right.','从圆心连到每块的中心。要是任意两条射线都至少相隔 '+angles+'，把角度加起来就快证完了。试着把图里这两块一起往右推。'),
 t('The hexagons keep a whole side in common. Their centers are $(a,\\pm\\frac{\\sqrt{3}}{2})$. At $a = '+run+'$ both still fit, even though the blue rays have closed to about '+seen+'.','两块始终共用一整条边，中心在 $(a,\\pm\\frac{\\sqrt{3}}{2})$。当 $a = '+run+'$ 时，它们仍在圆内，蓝色射线却只相隔约 '+seen+'。'),
 '2\\arctan\\frac{\\sqrt3}{2a}\\lt '+(n===4?'90':'72')+'^\\circ,\\quad a='+run,
 t('This pair disproves a proposed bound for pairs. It need not extend to a complete packing. Look at the gold rays. Each tile can carry a direction that remembers which way its sides face.','这个两块的反例足以推翻关于任意一对的猜想，无须把它补成完整构型。再看金色虚线。给每块另配一个方向，就能把它哪条边朝外也算进去。'));
if(n===4)return [
 D(t('What would you put on the rim?','该让哪一部分碰到圆周？'),
 hexOrigin+t(' Imagine holding all four tiles in the same orientation. Push one toward the right and one toward the top. The first presents a flat side. The second presents a tip.',' 现在把四块都摆成同一个朝向。一块往右推，一块往上推。右边的是一条平边迎向圆周，上边的却是一个尖角。'),
 t('If the centers form a square, which tile hits the wall first?','如果四个中心围成正方形，哪一块会先碰到圆周？')),
 S('balance',1,t('Let the side catch up with the tip','让平边追上尖角'),
 t('Start at equal distances. The upper tip reaches the circle while both corners of the right side are still inside. Move the horizontal pair outward and the vertical pair inward.','从“等距离”出发。上方尖角已经触壁，右侧平边的两个端点还留着余量。把左右两块往外推，同时让上下两块往里收。'),
 t('Write $h=\\frac{\\sqrt{3}}{2}$ for the distance from the center of a hexagon to a side. To keep neighboring edges in contact, the two center distances must satisfy $x/2+ hy= 2h$. One required radius rises with $x$. The other falls.','记六边形中心到边的距离为 $h=\\frac{\\sqrt{3}}{2}$。要让相邻两块沿边贴住，横、纵两对的中心距就要满足 $x/2+ hy= 2h$。随着 $x$ 增大，两种触壁半径一升一降。'),
 "\\sqrt{(x+h)^2+\\tfrac14}=y+1",
 t('At the crossing, $x\\approx 1.31705$ and $y\\approx 1.23960$. All six outer vertices touch. This gives the best member of the moving family. What if someone rotates just one tile?','两者相等时，$x\\approx 1.31705$，$y\\approx 1.23960$，六个最外端的顶点同时触壁。这样只找到了这族摆法里最好的一种。如果有人把其中一块转过来呢？')),
 rays,
 S('mark',3,t('Give each tile its own compass','给每块六边形配一根指针'),
 t('Choose the side normal closest to the center ray. Make that normal horizontal and reflect the picture if needed. The center now lies between $0^\\circ$ and $30^\\circ$.','找到与中心射线最接近的边法线，把它当作水平轴。必要时把图翻转，中心就落在 $0^\\circ$ 到 $30^\\circ$ 之间。'),
 t('At height $y$, move the tile right until its outer corner reaches the rim. Call the new horizontal coordinate $A$. The nearest projection along the $60^\\circ$ normal is $A/2+ hy- h$. The assigned angle $f$ is chosen to make that projection plus $K(\\pi /3- f)$ constant.','固定高度 $y$，向右推到最外角刚好触壁，记这时的横坐标为 $A$。沿 $60^\\circ$ 法线取最小投影，得到 $A/2+ hy- h$。选择指针角 $f$ 时，让这个投影加上 $K(\\pi /3- f)$ 保持不变。'),
 "f=\\frac{A/2+hy-D/2}{K}",
 t('$D$ is the horizontal distance at balance and $K= 12(h- D/2)/\\pi$. The endpoints give $f= 0^\\circ$ and $30^\\circ$. In between, move the slider to compare the two directions. The auxiliary move concerns one tile at a time.','$D$ 是平衡时的横向中心距，$K= 12(h- D/2)/\\pi$。两端的 $f$ 分别是 $0^\\circ$ 和 $30^\\circ$。滑过中间，比较两条射线的朝向。这里向外推只是对单块作估计。')),
 S('contact',5,t('What a shared edge can tell us','一条公共边能告诉我们什么'),
 t('Turn the line through the contact. Only one direction separates these two neighbors. For any disjoint pair, choose a separating line and point the two opposite normals toward their respective tiles.','转一转经过接触处的直线。这一对邻居只有一个方向能分开。对任意两块内部不相交的六边形，都能选一条分离线，两根反向法线各指向一块。'),
 t('Let $b$ be the smallest projection of a tile on its normal and $s$ the angle in radians from that normal to its assigned ray. Select “See projections”. One interval ends at $-b_{2}$ and the next begins at $b_{1}$, so separation gives $b_{1}+ b_{2}\\ge 0$. The key bound $b\\le K(\\pi /4- s)$ on each side implies','把每块在对应法线上的最小投影记作 $b$，法线与指针的夹角用弧度 $s$ 表示。点“看投影”，一段到 $-b_{2}$ 结束，另一段从 $b_{1}$ 开始，所以分离给出 $b_{1}+ b_{2}\\ge 0$。分别套用关键估计 $b\\le K(\\pi /4- s)$，得到'),
 "0\\le b_1+b_2\\le K\\left(\\frac{\\pi}{2}-s_1-s_2\\right)",
 t('The normals are $180^\\circ$ apart. The offsets use up at most $90^\\circ$, leaving at least $90^\\circ$ between the assigned rays. Four gaps already exhaust the circle. Every inequality around the ring has to be tight.','两根法线相反，两个偏角合计至多 $90^\\circ$，所以指针至少相隔 $90^\\circ$。四段恰好用完一整圈，相邻各对的每一步估计都要取等。')),
 S('envelope',4,t('Read the touching points of two curves','从两条曲线的相遇处读出唯一性'),
 t('Hold the height fixed and sweep the normal. Blue gives the true nearest projection of the tile on the limiting arc. Gold gives the bound. Try the $60^\\circ$ normal, then change the height.','固定高度，转动法线。蓝线是极限弧上那块六边形的真实最小投影，金线是上界。先选 $60^\\circ$，再试着改变高度。'),
 t('For relevant normals, equality survives at $60^\\circ$ throughout the arc. The other chances are at $-60^\\circ$ at the bottom and $0^\\circ$ at the top. A tile has two neighbors on opposite sides of its assigned ray, so it cannot use the $60^\\circ$ option for both.','在证明涉及的法线范围内，$60^\\circ$ 这一处沿整段弧都能取等。另外两种机会只出现在下端的 $-60^\\circ$ 和上端的 $0^\\circ$。一块要同时照顾指针两侧的邻居，不能两次都用 $60^\\circ$ 那个选择。'),
 "H_4=\\frac{21-\\sqrt{145}}4",
 t('Every center must therefore be at an endpoint. The offsets on adjacent tiles must add to $90^\\circ$, so side and tip alternate. Up to rigid motion and relabeling, this recovers exactly the first picture. A fifth direction would require $450^\\circ$.','每个中心只好落在一个端点。相邻的两个偏角之和必须是 $90^\\circ$，所以平边与尖角交替。除去整体刚体运动和重新编号，只剩开篇那幅图。第五根指针则会让总需求达到 $450^\\circ$。')),
 [
 Q(t('At equal center distances, which tile reaches the rim first?','中心距相等时，哪一块先触壁？'),t(['Right','Top','Both together'],['右边','上边','一起']),1,t('The tip adds a full unit to the vertical distance. The corners of the flat side fall a little short.','尖角在纵向上多出整整一个单位。右侧平边的两端到圆心还稍近一点。')),
 Q(t('Two offsets are $60^\\circ$ and $30^\\circ$. What gap is guaranteed?','两个偏角为 $60^\\circ$ 和 $30^\\circ$，能保证多大的间隔？'),['60°','90°','120°'],1,t('Subtract both offsets from a straight angle. This is the tight pair at the optimum.','从平角里扣掉两个偏角。这正是最优构型的相邻一对。')),
 Q(t('How many vertices lie on the outer circle?','有几个顶点落在外圆上？'),['4','8','6'],2,t('Two side-facing hexagons give two apiece. Two tip-facing ones give one apiece.','平边朝外的两块各贡献两个顶点，尖角朝外的两块各贡献一个。'))
 ]];
if(n===5)return [
 D(t('Start with the empty space','先画出中间那块空白'),
 hexOrigin+t(' Look at the hole between the five tiles. Its outline suggests a recipe that never asks where a center should go.',' 看看五块之间的空隙。照着这道轮廓动笔，连中心坐标都可以先不算。'),
 t('Could a pentagon with the right side length determine the whole packing?','只给出正五边形的边长，能不能把整幅图都画出来？')),
 S('build',1,t('Build the ring from the inside out','沿五边形的边向外搭'),
 t('Select one tile. Now add copies one by one. Each new tile sits outside a different side of a regular pentagon of side one. The two rays from the origin to the ends of that side enclose a $72^\\circ$ sector.','先把滑块拉到一块，再逐块添回去。在边长为一的正五边形每条边外搭一块正六边形。从圆心连向这条边的两端，就围出一个 $72^\\circ$ 的扇区。'),
 t('The entire tile stays in its sector. Its center lies one pentagon apothem plus one hexagon apothem from the origin. Switch to the centers to see a second, larger pentagon.','整块都留在自己的扇区里。五边形和六边形的边心距相加，恰好是圆心到六边形中心的距离。切到“五个中心”，还会看见一个更大的正五边形。'),
 "D=\\frac12\\cot36^\\circ+\\frac{\\sqrt3}2",
 t('The far corners have coordinates $(D+\\frac{\\sqrt{3}}{2},\\pm\\tfrac{1}{2})$ in one sector. They give the radius 2.471349877…. Who says a lopsided arrangement could not do better?','在其中一个扇区里，最远两角的坐标是 $(D+\\frac{\\sqrt{3}}{2},\\pm\\tfrac{1}{2})$，得到半径 2.471349877… 。要是把某个扇区挤窄一点，会不会更好？')),
 rays,
 S('contact',2,t('A line that can turn twelve degrees','这条线还能转十二度'),
 t('Turn a line around the vertex shared by two neighbors. At $54^\\circ$ it separates them. Try $48^\\circ$ and $60^\\circ$. Both work, and so does every intermediate angle. Try $42^\\circ$ to see the line cut a tile. Select “See projections” to watch the two shadows overlap.','让一条直线绕相邻两块的公共顶点转。法线偏角取 $54^\\circ$ 能分开它们。再试 $48^\\circ$ 和 $60^\\circ$。两端和中间的每个角度都行。转到 $42^\\circ$，线就切进了其中一块。点“看投影”，看看两段影子是怎样重叠的。'),
 t('As one normal offset $s$ grows, the other is $108^\\circ- s$. The nearest projections of the two hexagons on their opposite normals cancel throughout this range. A sharp upper bound $B$ on those projections has to respect the whole interval of equality.','一根法线的偏角 $s$ 增大，另一根的偏角就是 $108^\\circ- s$。这整段里，两个六边形沿各自法线的最小投影都恰好互相抵消。想给投影找一个足够紧的上界 $B$，就得保留整段取等区间。'),
 ["B(s)=A\\sin(54^\\circ-s)","48^\\circ\\le s\\le60^\\circ"],
 t('$A$ is the circumradius of the small pentagon. Reflecting this piece about $54^\\circ$ reverses its sign. The proof continues it on both sides and chooses the gold directions to keep the true projections below it.','$A$ 是小五边形的外接圆半径。把自变量关于 $54^\\circ$ 对称，函数值就换号。证明把这段向两侧接长，再选定金色指针，使真实投影始终不超过相应的上界。')),
 S('turns',6,t('Five places around the circle','整圈只有五个位置'),
 t('For any competing pair, the two minimum projections along opposing separating normals must sum to at least zero. But $B$ decreases and $B(108^\\circ- s)=-B(s)$ on the relevant interval. A sum of offsets greater than $108^\\circ$ would make the two upper bounds add up to a negative number.','对任何一对竞争者，沿分离线两根反向法线的最小投影之和都至少是零。可是在相关区间里，$B$ 递减，并且 $B(108^\\circ- s)=-B(s)$。如果两个偏角合计超过 $108^\\circ$，两个上界之和就会变成负数。'),
 t('Subtract the offsets from $180^\\circ$. Every pair of assigned directions is separated by at least $72^\\circ$. Switch on the sixth mark to see why it can never fit.','从 $180^\\circ$ 里减掉偏角，两根指针至少还相隔 $72^\\circ$。试试多放一根指针，看看第六块为什么无处可去。'),
 "5(180^\\circ-108^\\circ)=360^\\circ",
 t('With five, the inequalities are all tight for neighbors. The equality analysis forces the center of each tile onto its outward side normal at distance $D$. The little pentagon we drew at the start is now compulsory.','恰好放五块时，相邻各对的估计全部取等。等号分析迫使每块中心都在朝外的边法线上，距圆心恰好为 $D$。开篇随手画下的小五边形，原来是每种最优摆法中必有的。')),
 S('coeff',5,t('How do you check infinitely many angles?','无穷多个角度，怎么逐一检查？'),
 t('The delicate step was keeping the true projections below $B$. Between changes of vertex or formula, the difference is a sine and cosine combination. On the short pieces used in the proof it suffices to check the ends. The ends still depend on a continuous height.','刚才最需要论证的，是把真实投影压在 $B$ 下方。只要支撑顶点和公式不变，两者之差就是正弦与余弦的线性组合。在证明用到的短区间上，检查两端就够了。麻烦在于端点还随高度连续变化。'),
 t('Rational estimates reduce the remaining checks to 17 polynomials. Choose one and move $u$. A degree-six Bernstein expansion writes its value as a weighted average of seven coefficients.','经过有理数估计，剩下 17 个多项式。任选一行，拖动 $u$。用六次 Bernstein 基展开，多项式的值就是七个系数的加权平均。'),
 "p(u)=\\sum_{i=0}^6 b_i\\binom6i u^i(1-u)^{6-i}",
 t('The weights are nonnegative and sum to one. All 119 coefficients are available below as exact fractions. This certifies nonnegativity on whole intervals. Strictness and the cases of equality require the accompanying argument.','各权重都非负，总和为一。展开图中的精确系数可以逐一查阅 119 个分数。这样能证明整段上的非负性。哪些地方严格大于零、哪里可能取等，还要接着读论证。')),
 [
 Q(t('Which pentagon has unit sides?','哪一个五边形的边长是一？'),t(['The hole','The centers','Both'],['中心空隙','五个中心','两个都是']),0,t('Every inner side is a full hexagon side. The centers lie farther out at distance $D$.','空隙的每条边都是正六边形的一整条边。五个中心在更远的 $D$ 处。')),
 Q(t('If one normal offset is $51^\\circ$, what is its partner at equality?','等号时，一个法线偏角为 $51^\\circ$，另一个是多少？'),['$21^\\circ$','$57^\\circ$','$69^\\circ$'],1,t('They add to $108^\\circ$. Both angles belong to the permitted twelve-degree interval.','两者相加是 $108^\\circ$，并且都落在允许的十二度范围内。')),
 Q(t('One Bernstein coefficient vanishes. Can the polynomial be positive throughout the open interval?','一个 Bernstein 系数为零，开区间内的函数值还可能处处为正吗？'),t(['No','Only at $\\tfrac{1}{2}$','Yes'],['不可能','只在 $\\tfrac{1}{2}$ 处','可以']),2,t('All seven weights are positive for $0\\lt u\\lt 1$. If all coefficients are nonnegative and at least one is positive, the sum is positive there.','在 $0\\lt u\\lt 1$ 时，七个权重都严格为正。若系数非负且至少一个为正，加权和在内部就为正。'))
 ]];
if(n===10)return [
 D(t('A packing you can rattle','已经最紧了，怎么还能晃？'),
 t('Erich Friedman recorded this layout in 1997. See '+archive+'. Draw the four squares centered at $(\\pm 1,\\pm 1)$. Their outer corners pin down a circle of radius $\\frac{3}{\\sqrt{2}}$. Now put six more squares into the empty lanes.','1997 年，Erich Friedman 记录下这幅摆法，见'+archive+'。先画出中心在 $(\\pm 1,\\pm 1)$ 的四个正方形。它们的外角定出了半径 $\\frac{3}{\\sqrt{2}}$ 的圆。再把六块塞进中间留下的两条通道。'),
 t('If six squares can still move, what keeps the circle from shrinking?','还有六块能动，是什么挡住了圆继续缩小？')),
 S('slack',1,t('Measure the spare room','这条通道里还剩多少余地'),
 t('Push the entire middle row to the left. Then push it right. The four squares in the row keep touching. Watch the short strip below the picture.','试试把中间一排推到最左，再推到最右。让这一排四块始终紧挨着。注意图下方那条放大了的色带。'),
 t('A center at $(x, 0)$ puts its far corner at distance $\\sqrt{(|x|+\\tfrac{1}{2})^{2}+\\tfrac{1}{4}}$. Keeping that corner in the circle gives $|x|\\le L$, where $L=(\\sqrt{17}- 1)/2$. The first and last centers must be at least three units apart.','中心在 $(x, 0)$ 时，最远角距圆心 $\\sqrt{(|x|+\\tfrac{1}{2})^{2}+\\tfrac{1}{4}}$。要求它不越界，得到 $|x|\\le L$，其中 $L=(\\sqrt{17}- 1)/2$。首尾两个中心至少要隔三个单位。'),
 "2L-3=\\sqrt{17}-4\\approx0.1231",
 t('This spare length can also be divided among the gaps. The top and bottom tiles have their own independent tracks. We have found a whole family at the same radius.','这点余量还可以分给块与块之间的缝隙。上、下两块分别有自己的滑道。一个半径，已经对应一整族解。')),
 S('tilt',1,t('Try to free a corner','把卡在圆周上的角转开'),
 t('Turn just one corner square while keeping its center fixed. The dashed outline shows where it started. Can you release a contact without paying for it somewhere else?','保持中心不变，只转动一块角上的正方形。虚线是它的原位。能不能让它离开圆周，同时避开邻居？'),
 t('The red regions show what this local change costs. Even if this particular move fails, a rival might move all ten centers and turn every square at once. A proof needs a measurement valid for every arrangement.','红色区域显示这次局部转动带来的重叠。即便这一步走不通，竞争者仍能同时移动十个中心、改变十个朝向。证明需要一个无论怎么摆都适用的量。'),
 "(x_i,y_i,\\theta_i),\\quad i=1,\\ldots,10",
 t('A useful clue comes from the spaces between the tiles. Instead of following a moving corner, trace a circle through the tiles and count how much of it each one covers.','线索藏在方块之间的空隙里。把注意力从一个角移开，画一条穿过许多块的圆，数每块盖掉了多长的一段。')),
 S(2,2,t('Choose a circle with a unit chord','让一条单位弦对着 $45^\\circ$'),
 t('Select the unit chord. Eight arcs fill the test circle. Its radius $\\rho$ was chosen so that $2\\rho\\sin(22.5^\\circ)= 1$. An edge of a square now has a natural angular price.','选“单位弦”，八段弧正好填满测试圆。这个半径 $\\rho$ 满足 $2\\rho\\sin(22.5^\\circ)= 1$。于是方块的边长有了对应的角度。'),
 t('In a disk of radius at most $\\frac{3}{\\sqrt{2}}$ the arc lemma guarantees at least $45^\\circ$ per square, except for a small central class. In the square’s own axes call its center $(a,b)$. A square is narrow if $a^{2}+ b^{2}\\lt 1$ and both $|a|$ and $|b|$ are less than 0.80657.','在半径至多 $\\frac{3}{\\sqrt{2}}$ 的圆盘中，弧长引理保证，除中心附近的一小类以外，每块至少覆盖 $45^\\circ$。在方块自己的坐标轴上记中心为 $(a,b)$。若 $a^{2}+ b^{2}\\lt 1$，且 $|a|$、$|b|$ 都小于 0.80657，就称为窄类。'),
 "(10-K)45^\\circ\\le360^\\circ",
 t('Here $K$ counts the narrow squares. At least two are needed, since distinct squares cannot share an arc of positive length. Could there be three?','这里 $K$ 是窄类块数。不同方块不可能共有一段正长度的圆弧，所以至少得有两块窄类。能不能有三块？')),
 S(3,3,t('The case that fails by one','刚好多出一个单位'),
 t('Count all centers at distance strictly less than one as $I$. Narrow squares are among them. Try $I= 4$ and $K= 3$. The required score hits a million. The available score stops at 999,999.','用 $I$ 数中心距严格小于一的方块，窄类都算在其中。试试 $I= 4$、$K= 3$。最低需求正好一百万，可用总量只有 999,999。'),
 t('These integers come from weighting several test circles and rounding guaranteed bounds safely. The Lean proof uses the following estimate. Its small margin is exact.','这些整数来自几条测试圆的加权和，再把严格证明的界向安全方向舍入。Lean 证明使用下面这个估计。相差的那一个单位是精确的。'),
 "670\\,000+66\\,300 I+21\\,600 K\\allowbreak \\le999\\,999",
 t('Apart from $K= 2$, only $I= K= 3$ survives. Three inner tiles cut the seven outer positions into groups. There are still arrangements of the counts to rule out.','除 $K= 2$ 外，只剩 $I= K= 3$ 这一支。三块内块把外圈七个位置分成几组。接下来要排除的，就是几组数字沿圆周的不同排法。')),
 S(4,4,t('When eight arcs meet end to end','八段弧首尾相接的那一刻'),
 t('Move a dividing ray in this counting sketch. For three inner tiles, the argument compares the space required by consecutive outer markers with the angles forced by separation of the inner squares. In the Lean argument the twelve cyclic cases give incompatible bounds.','在示意图上移动分界射线。假如有三块内块，一方面要给连续的外圈标记留出角度，另一方面内块互不相交也会限制夹角。在 Lean 采用的划分中，十二种循环情形都出现上下界冲突。'),
 t('That leaves $K= 2$. Return to the unit chord and inspect a joint. On one side a tiny radial step outward enters a corner tile. On the other side a step inward enters the neighboring tile. The two behaviors must alternate around the circle.','只剩 $K= 2$。回到单位弦图，选“看交界点”。从一个公共端点沿半径向外迈一小步就进入角块，向内则进入另一块。这两种角色必须沿圆周交替。'),
 "8\\cdot45^\\circ=360^\\circ",
 t('Exactly four corner tiles are forced. Their vertices touch the wall, so the radius cannot shrink. The remaining freedom is exactly the sliding we started with. Repeating the score count for eleven would require at least 1,000,700.','于是四个角块被确定。它们的顶点触壁，圆再也缩不小。剩下的自由度正是开头那些滑动。若多放一块，同样算分至少需要 1,000,700。')),
 [
 Q(t('How much can a tightly packed row of four travel?','紧挨着的整排四块能平移多远？'),['$\\sqrt{17}- 4$','$\\sqrt{17}- 3$','$\\tfrac{1}{2}$'],0,t('The available interval has length $2L$ and the four centers span three units.','允许区间长 $2L$，四个中心占去三个单位。')),
 Q(t('How many non-narrow squares can the test circle pay for?','测试圆最多能容纳多少块非窄类？'),['7','8','9'],1,t('No two can share an arc of positive length. Dividing $360^\\circ$ by $45^\\circ$ gives eight.','不能共享正长度的圆弧。把 $360^\\circ$ 除以 $45^\\circ$ 得到八。')),
 Q(t('Which counts need a further geometric argument after the two tests?','两次计数后，哪一组还要另用几何方法排除？'),['$I= 4, K= 3$','$I= 5, K= 4$','$I= 3, K= 3$'],2,t('Three of each stay within the integer budget. Their cyclic order supplies the missing constraint.','各有三块还没超出总量，要借助环绕次序补上最后一条限制。'))
 ]];
if(n===11)return [
 D(t('A gap smaller than a pencil line','比一根铅笔线还小的差距'),
 t('Milan Kovacic found the eleven-square arrangement in 2006. The drawing in '+archive+' looks almost parallel. Enlarge it. Four squares lean, and a thin band of white lies next to one of their neighbors.','Milan Kovacic 在 2006 年找到了十一块的摆法。'+archive+'里的小图看上去几乎横平竖直。把图放大，四块带着倾角，旁边还有一条细细的白缝。'),
 t('Which matters more, the tilt that you can see or the little gap that you might miss?','显眼的倾斜和容易漏看的细缝，各自起了什么作用？')),
 S('tilt',1,t('Straighten the four tilted squares','把四块斜着的方块摆正'),
 t('Start at the original tilt. Bring all four angles back toward zero, leaving the centers in place. Track the new overlaps. A tiny change in direction can decide whether a corner slips past an edge.','从“原倾角”开始，把四个倾角逐渐调回零，中心保持不动。看看哪些地方开始重叠。一个很小的角度变化，就能决定一只角能不能从旁边的边擦过去。'),
 t('One such trial only tests those particular centers. A separate result optimizes over all placements with parallel sides and gives a radius near 2.21564940. With rotations allowed the minimum is about 2.21386685.','这个实验只检查眼下这组中心。另有证明优化了所有边互相平行的摆法，给出约 2.21564940 的最小半径。允许自由旋转后，最小半径约为 2.21386685。'),
 ["2.215649403\\ldots-2.213866846\\ldots","{}\\approx0.00178256"],
 t('For one-meter tiles the saving is about 1.78 millimeters of radius. That is the whole advantage, even after optimizing every center.','如果方块边长一米，省下的半径约是一点七八毫米。把所有中心位置一起优化之后，差别就这么大。')),
 S(1,1,t('The square nobody has to pin down','有一块始终不用钉死'),
 t('Move square 7 down until it rests on square 6. Then move it up until its upper right corner meets square 8. Watch the two magnified views. The circle does not move.','把第 7 块一路放低，直到它搁在第 6 块上。再推高，直到右上角触到第 8 块。盯着两幅放大图，外圆一直没动。'),
 t('The permitted heights fill a closed interval. Its length is about forty-four times the saving in radius. An optimizer can return different coordinates on different runs and still be exactly right.','允许的高度是一整个闭区间，长度约为刚才半径差的四十四倍。优化程序两次返回不同坐标，完全可能两次都对。'),
 ["L_7\\le h\\le U_7","L_7\\approx-0.397530,\\quad U_7\\approx-0.319324"],
 t('A uniqueness claim about eleven fixed centers would fail. We need a statement about a rigid frame of ten squares and the full interval available to the last one.','声称十一个中心都固定，就把结论说错了。要证明的是十块构成的刚性框架，以及余下一块所能走遍的整个区间。')),
 S(2,2,t('Forget coordinates for a moment','先把坐标放到一旁'),
 t('A local fit gives no information about a rival on the far side of the search space. Start with any rival no larger than the target. Weighted circles and separation estimates first force three inner centers and eight outer ones.','把一幅图调到局部最紧，还不能排除截然不同的摆法。设有任意一个半径不大于目标值的竞争者。先用加权测试圆和分离估计，迫使它有三个内中心、八个外中心。'),
 t('Draw three rays through the inner centers. Click each sector to count the outer centers in order. Geometric exclusions leave two possible patterns, up to reversing or cycling the order.','从圆心向三个内中心画射线。依次点三个扇区，数一数每段里有几个外中心。经过几何排除，忽略循环移位和反向，只剩两种次序。'),
 "(2,2,4)\\qquad(2,3,3)",
 t('In the first, two paths through the ring must use the very same four positions. Their bounds conflict. The second includes the picture here. It needs a more delicate argument.','第一种里，沿圆周走的两条路径必须共用同样的四个位置，这让两组界互相冲突。第二种包含眼前这幅图，需要更细的分析。')),
 S(4,4,t('Which contacts determine the frame?','哪些接触把框架固定下来？'),
 t('Keep square 7 at an interior height. Turn on the wall contacts, then the contacts between squares. Ten vertices touch the rim and fourteen pairs touch each other.','把第 7 块留在区间内部。先只看触壁的点，再只看方块之间的接触。共有十个顶点触壁，十四对方块相接。'),
 t('Use the axes of square 7 as the reference. The contact equations and two direction normalizations define a system in 26 unknowns. A rational box isolates one root, including the radius coordinate.','用第 7 块的两条边确定坐标方向。接触方程加上两个方向的归一化条件，得到一个含 26 个未知数的系统。用一个有理端点的盒子隔离出一组根，半径就是其中一个坐标。'),
 "10+14+2=26",
 t('Counting equations cannot prove a unique root. And a rival can break contacts. The paper covers the remaining case by interval arguments, including 31 regions and separate deductions within them.','方程数量相同还不能保证根唯一。竞争者甚至可以脱离接触。论文用区间论证覆盖余下的情形，其中包括 31 个区域和各区域内部的单独推导。')),
 S(5,5,t('Let the extra radius go to zero','把多给的半径收回去'),
 t('Give the disk a tiny extra radius $\\Delta$. After alignment, the proof bounds each of 31 constrained errors by $201\\Delta$. The height can leave its allowed interval by at most $402\\Delta$.','给这个圆多加一点半径 $\\Delta$。把构型对齐后，证明把 31 个受约束的误差逐一压到 $201\\Delta$ 以内。自由高度偏出原区间的距离则至多为 $402\\Delta$。'),
 t('The bounds hold up to radius 2.21386685. Pull the slider all the way back. When $\\Delta$ vanishes the frame errors vanish, but every height in the interval remains possible.','这组界适用到半径 2.21386685。把滑块拉回最优点。$\\Delta$ 归零，框架误差也归零，那一整段可选高度却保留下来。'),
 "R_{11}\\approx2.21386684613328644884",
 t('The exact answer is the isolated root. The decimal just locates it. The next threshold is $\\sqrt{5}$, where the twelve-square cross finally fits.','精确答案由隔离出的根确定，这串小数标示它的位置。下一个临界值是 $\\sqrt{5}$，到那里才能放进十二块的十字。')),
 [
 Q(t('At an interior height, how many wall contacts are there?','第 7 块在区间内部时，有几个触壁顶点？'),['10','11','14'],0,t('Ten vertices hit the circle. Fourteen counts pairs of tiles touching each other.','十个顶点碰到圆周。十四是互相接触的方块对数。')),
 Q(t('What remains free when $\\Delta= 0$ after alignment?','对齐之后，$\\Delta= 0$ 时什么还可以变化？'),t(['The four tilts','The radius','Height of tile 7'],['四个倾角','半径','第 7 块的高度']),2,t('The distance to the allowed interval becomes zero. The interval itself still has length about 0.078206.','到允许区间的距离归零，区间本身的长度仍约为 0.078206。')),
 Q(t('Why couple the two paths in $(2, 2, 4)$?','为什么要把 $(2, 2, 4)$ 的两条路径放在一起看？'),t(['To fix a scale','They share four positions','To assume symmetry'],['固定比例','共用四个位置','预设对称']),1,t('Optimizing each path independently may assign incompatible coordinates to the same tiles.','两条路径分开优化，可能给同一块安排两个互不相容的位置。'))
 ]];
return [
 D(t('Erase the corners','先擦掉四个角'),
 t('In 1997 Erich Friedman recorded this twelve-square cross in '+archive+'. It looks like a school exercise. A $4\\times 4$ grid loses its four corner squares and the circle tightens around what remains.','1997 年，Erich Friedman 在'+archive+'里记录了这个十二块十字。画法像一道小学几何题。画一个 $4\\times 4$ 的方阵，擦掉四个角上的格子，让圆收紧到刚好包住剩下的部分。'),
 t('Why should a grid win when every square is allowed to turn?','题目允许每块自由旋转，为什么最后胜出的恰好是一张方格图？')),
 S(1,1,t('A radius you can read off the grid','从方格纸上读出半径'),
 t('Restore all sixteen squares. The corner $(2, 2)$ requires radius $\\sqrt{8}$. Remove the four corner squares. The farthest surviving corners now have coordinates like $(2, 1)$.','先把十六块补齐。角点 $(2, 2)$ 需要半径 $\\sqrt{8}$。去掉角上的四块，最远的顶点就变成了 $(2, 1)$ 这一类。'),
 t('Eight points touch the new circle. This is a construction at radius $\\sqrt{5}$. The area test, even if we could use every last bit of the disk, would give only $\\sqrt{12/\\pi}\\approx 1.9544$.','新圆上有八个触壁点。于是半径 $\\sqrt{5}$ 够用。只用面积估计，即使把圆里每一点都利用上，也只能推出半径至少为 $\\sqrt{12/\\pi}\\approx 1.9544$。'),
 "R_{12}\\le\\sqrt{2^2+1^2}=\\sqrt5",
 t('The target has four centers at distance at most one. Can we force that number in any packing? Call it $k$. We will find two measurements. One rules out $k\\le 3$, the other rules out $k\\ge5$ and says when equality is possible.','图里恰有四块的中心距不超过一。换成任意摆法，还能保住这个数吗？把这个数记作 $k$，先找一组测度排除 $k\\le 3$，再找一组排除 $k\\ge5$，同时追踪等号。')),
 S('diagonal',3,t('How far does the solid center reach?','十字中间，哪里是真的没有缝？'),
 t('Each arm reaches distance two along its axis. It is tempting to color the entire disk of radius two. Move the dot along the diagonal to $(1.2, 1.2)$. It has already left the cross.','沿坐标轴走，十字的臂都能伸到距离二。于是很容易顺手把半径二的整个圆盘都涂满。沿对角线把点移到 $(1.2, 1.2)$ 看看，它已经离开十字了。'),
 t('Inside the $4\\times 4$ grid a missing point must have both coordinate magnitudes greater than one. The largest centered disk covered in full has radius $\\sqrt{2}$.','在 $4\\times 4$ 方阵里，漏掉的点要同时满足两个坐标的绝对值都大于一。因此被完整盖住的最大同心圆盘半径是 $\\sqrt{2}$。'),
 "|x|>1,\\ |y|>1\\implies x^2+y^2>2",
 t('Remember 1.32. It is the outermost radius used in the second measurement. Since $1.32\\lt\\sqrt{2}$, all of the weight that matters there is covered.','记住 1.32。待会儿第二种测度用到的最外半径就是它。由于 $1.32\\lt\\sqrt{2}$，这组权重所在的地方全都盖住了。')),
 S(2,2,t('The first measurement counts the center','第一道测量，数清里面有几块'),
 t('Place thirteen thin circles at different radii. Move the slider to pick one. The first score $F$ of a square is the sum of the angles it covers on these circles, each multiplied by a positive weight.','画十三条半径不同的细圆，用滑块逐条看看。对每块正方形，把它在这些圆上覆盖的角度分别乘以正权重，再加起来，得到第一个分数 $F$。'),
 t('Call a tile inner when its center is at distance at most one. If $M$ is the total score available, disjoint interiors give $\\sum F\\le M$. A one-square estimate adds a bonus $E/3$ for each of the $k$ inner squares, where $E$ is positive. For twelve tiles it yields','中心距不超过一的称作内块。设整组圆可提供的总量为 $M$，内部互不重叠就保证 $\\sum F\\le M$。单块估计给每块内块加 $E/3$ 的奖励，其中 $E$ 为正。设有 $k$ 块内块，把十二块的严格不等式相加，得到'),
 ["M+E \\lt\\sum_{i=1}^{12} F(Q_i)+\\frac{kE}3","{}\\le M+\\frac{kE}3\\implies k\\ge4"],
 t('Three bonuses would only tie. The inequality is strict, so at least four centers must be inside or on the unit circle. This argument does not require the thirteen circles to be completely covered.','三份奖励最多只能打平。这里是严格不等式，于是至少四个中心要在单位圆内或圆上。这一步无须十三条测试圆全被盖住。')),
 S('inkBudget',4,t('The second measurement leaves no change','第二道测量，一点余量都不剩'),
 t('Now combine weighted angles and areas inside radius 1.32. The resulting nonnegative measure $G$ charges every inner square at least $\\alpha$ and every outer one at least $\\beta$, with $\\alpha\\gt\\beta$.','现在只在半径 1.32 内给圆周角度和面积加权。得到的非负测度 $G$ 让每个内块至少占 $\\alpha$，每个外块至少占 $\\beta$，并且 $\\alpha\\gt\\beta$。'),
 t('The cross covers this entire region and attains each individual minimum. It therefore tells us exactly how much is available. Try three, four and five inner squares.','十字盖住了这整片区域，而且每块恰好达到各自的最低值。把它们加在一起，就知道可用总量精确是多少。试着把内块数调成三、四和五。'),
 ["k\\alpha+(12-k)\\beta\\le4\\alpha+8\\beta","(k-4)(\\alpha-\\beta)\\le0\\implies k\\le4"],
 t('A fifth inner square costs too much. Four use the full amount. So the first test says at least four, the second says at most four, and every one of the twelve tiles has to attain equality.','第五块内块会让总量超支，四块刚好用尽。第一次测量要至少四块，第二次至多四块。更强的是，十二块里的每一块都得取等。')),
 S(5,5,t('Build the cross back from equality','从等号一步步拼回十字'),
 t('Start at zero sides filled. In its own axes each inner center has coordinate magnitudes $(\\tfrac{1}{2},\\tfrac{1}{2})$. All four tiles put a corner at the origin. Four right angles there produce a solid $2\\times 2$ square.','把“填满边数”拉到零。在各自的坐标系里，每块内块中心的两个坐标绝对值都是 $\\tfrac{1}{2}$。四块各有一个角落在圆心，四个直角拼成实心的 $2\\times 2$ 方阵。'),
 t('The nearest corner of every outer tile lies on the unit circle. Only the four side midpoints of the central block are available. Each can accommodate two tiles. Add the sides one by one.','每个外块最近的角都在单位圆上。中央方阵只给这条圆留下四个边中点，每个中点至多接两块。试着逐边拼上去。'),
 "4+4\\cdot2=12",
 t('There is no choice left apart from an overall symmetry and the labels. The reconstructed cross touches the rim at $\\sqrt{5}$, so every smaller disk fails. Compare the ten-square story, where equality still leaves room to slide.','除去整体对称和编号，再无其他选择。拼回来的十字一定在 $\\sqrt{5}$ 处触壁，所以更小的圆都不行。再去对比十块，那里取等后竟然还能滑动。')),
 [
 Q(t('Which radius is the largest fully covered one?','完整覆盖的最大同心圆盘半径是多少？'),['1.32','$\\sqrt{2}$','2'],1,t('The uncovered corners begin just beyond $(\\pm 1,\\pm 1)$. The boundary itself is covered.','从 $(\\pm 1,\\pm 1)$ 沿对角线再往外一点就会漏出，边界本身仍被盖住。')),
 Q(t('Which part rules out exactly three inner squares?','哪一步排除了恰好三块内块？'),t(['Strict first test','Second test','Area alone'],['第一次的严格界','第二次测量','只看面积']),0,t('Three bonuses give $E$. The first estimate requires a strict excess over $M+ E$.','三份奖励加起来是 $E$。第一道估计要求严格超过 $M+ E$。')),
 Q(t('If thirteen fit, delete an inner tile or an outer tile. What must differ?','假如能放十三块，分别删掉一块内块或一块外块，什么一定不同？'),t(['Radius','Number of tiles','Number of inner tiles'],['半径','剩余总块数','内块数']),2,t('Any twelve have four inner and eight outer tiles, so both kinds exist. The two deletions leave inner counts differing by one, yet both must equal four.','任取十二块必有四内八外，因而两类都存在。两种删除留下的内块数相差一，却又都必须是四，矛盾。'))
 ]];
}


/* Expand the step a reader is most likely to want to derive by hand. */
function MarginNote(ui,n,i){
 const {t,url}=ui;
 const note=(title,body)=>`<details class="pencil-note"><summary>${title}</summary><p>${body}</p></details>`;
 if(n<10&&i===2)return note(
  t('Check the counterexample by hand','用纸笔核对这个反例'),
  t('The farthest corners are at $(a+\\tfrac{1}{2},\\pm\\sqrt{3})$. For $a=','最远的两角是 $(a+\\tfrac{1}{2},\\pm\\sqrt{3})$。取 $a=')+(n===4?'0.91':'1.25')+'$'+
  t(', so their squared distance is ','，它们到圆心的距离平方是 ')+(n===4?'$1.41^{2}+ 3= 4.9881\\lt H_{4}^{2}$':'$1.75^{2}+ 3= 6.0625\\lt H_{5}^{2}$')+
  t('. The shared edge puts the centers $\\sqrt{3}$ apart. Bisecting the angle leaves a right triangle with opposite leg $\\frac{\\sqrt{3}}{2}$ and adjacent leg $a$. This gives the arctangent formula above.','。因为共用一条边，两中心相距 $\\sqrt{3}$。平分圆心角后得到直角三角形，对边长 $\\frac{\\sqrt{3}}{2}$，邻边长 $a$，于是有了上面的反正切公式。'));
 if(n===4&&i===3)return note(
  t('Why is the center ray defined?','中心会不会恰好在圆心上？'),
  t('If the center is $d$ from the origin, some vertex is within $30^\\circ$ of the outward direction. Its squared distance is at least $d^{2}+ 2hd+ 1$. This forces $d\\le D$. Two disjoint hexagons contain disjoint open disks of radius $h$, so their centers are at least $2h$ apart. Every center is therefore at least $2h- D\\gt 0$ from the origin.','若中心距圆心 $d$，至少有一个顶点相对该中心的方向与朝外射线夹角不超过 $30^\\circ$。该顶点到圆心的距离平方至少是 $d^{2}+ 2hd+ 1$，从而 $d\\le D$。每块内含半径 $h$ 的开圆盘，所以两中心至少相距 $2h$。由三角不等式，任一中心距圆心至少为 $2h- D\\gt 0$。'));
 if(n===5&&i===3)return note(
  t('How is the gold ray chosen?','金色指针具体怎么选？'),
  t('Use the nearest side normal as the horizontal axis and reflect so the center is above it. Extend the center radially until an outer vertex meets the wall. Call its new height $y$. Set the angle $f= 2\\arctan\\rho$. For $y\\le\\tfrac{1}{4}$ take $\\rho= 0.454y$. Above $\\tfrac{1}{4}$ take $\\rho= 0.032+ 0.32y$. Each value has its own projection bound. Try the switch in ','把最接近中心射线的边法线作为横轴，必要时翻转到上半平面。沿中心射线向外移，直到顶点触壁，记此时的高度为 $y$。令指针角 $f= 2\\arctan\\rho$。当 $y\\le\\tfrac{1}{4}$ 时取 $\\rho= 0.454y$，超过 $\\tfrac{1}{4}$ 则取 $\\rho= 0.032+ 0.32y$。两段的投影界逐点验证。可以到')+
  `<a href="${url('proof',5,3)}">${t('the direction diagram','方向图')}</a>`+t('.','试试切换点两侧的值。'));
 if(n===5&&i===5)return note(
  t('Why subtract $y/10{,}000$?','为什么先减去 $y/10{,}000$？'),
  t('The displayed coefficients already include this subtraction. If the remainder is nonnegative, the original lower polynomial is at least $y/10{,}000$. Thus it is strictly positive at every $y\\gt 0$. Only $y= 0$ can still allow a tight bound.','图中的系数已经做了这一步减法。余下的多项式非负，就说明原本的下界至少是 $y/10{,}000$。因此只要 $y\\gt 0$ 就严格为正，只有 $y= 0$ 还可能取等。'));
 if(n===10&&i===1)return note(
  t('Where can a single slider stop?','单独一块可以滑到哪里？'),
  t('Take the top tile. Its center lies at $(0,y)$. At $y= 1$ its lower edge meets the middle row. At $y= L$ two corners reach the circle. Every intermediate height works. The bottom tile has the reflected interval. In the middle row consecutive centers must stay at least one unit apart.','以上面一块为例，中心在 $(0,y)$。当 $y= 1$ 时，下边与中间一排相接。当 $y= L$ 时，两个角触壁。中间的每个高度都可取到。下面一块有对称的区间。中间一排相邻中心至少要相距一。'));
 if(n===10&&i===4)return note(
  t('Why does the paper have a different score?','论文和 Lean 的数值为什么不同？'),
  t('The paper gives a narrow square a minimum of 155,200 units. This display uses the slightly weaker Lean lower bound $67{,}000+ 66{,}300+ 21{,}600= 154{,}900$. At $I= 4$ and $K= 3$ the paper gives 1,000,900. Both exceed the same limit.','论文给每个窄类块的下界是 155,200。这里按 Lean 中稍弱的下界 $67{,}000+ 66{,}300+ 21{,}600= 154{,}900$ 计算。当 $I= 4$、$K= 3$ 时，论文的版本得到 1,000,900。两者都超过同一个上限。'));
 if(n===11&&i===3)return note(
  t('Why do two good paths fail together?','各自可行的两条路径为什么合不起来？'),
  t('Suppose one path could only work with a certain tile far to the left, while the other needed that very tile far to the right. Keeping only the best angle for each path would erase the conflict. The actual argument keeps shared positions in both inequalities. See ','设想一条路径要求某块靠左，另一条路径要求同一块靠右。若只记下各条路径单独能达到的最好角度，冲突就消失了。实际论证把共享位置同时保留在两条不等式中。见')+
  `<a href="${url('proof',11,3)}">${t('the two paths','两条路径的示意图')}</a>`+t('.','。'));
 if(n===11&&i===4)return note(
  t('What is fixed by an isolated root?','隔离出一个根，确定了什么？'),
  t('A short decimal merely identifies a neighborhood. The model specifies equations and a rational box containing exactly one root. This defines the proposed radius without rounding. Excluding other packings, even those that do not realize those contacts, is a separate part of the proof.','有限位小数只能圈出一个邻域。模型给出方程和一个有理端点的盒子，证明盒子里恰有一个根，因而能不经舍入就定义候选半径。还要另行证明其他摆法也不能更优，包括没有这些接触的摆法。'));
 if(n===12&&i===2)return note(
  t('Why test the diagonal?','为什么挑对角线？'),
  t('At a fixed distance from the origin, the smaller of $|x|$ and $|y|$ is largest along a diagonal. A point can only slip into a missing corner when this smaller coordinate exceeds one. The first possible escape is therefore just beyond $(1,1)$ or a reflected copy.','固定到圆心的距离，$|x|$ 和 $|y|$ 中较小的一个沿对角线达到最大。只有当这个较小值超过一，点才可能落进缺角。所以最早漏出的点就在 $(1,1)$ 或其对称点外面一点点。'));
 if(n===12&&i===4)return note(
  t('Where does the total $4\\alpha+ 8\\beta$ come from?','$4\\alpha+ 8\\beta$ 为什么恰好是总量？'),
  t('On the cross, four tiles attain $\\alpha$ and eight attain $\\beta$. The support of $G$ lies inside the cross. Shared edges have zero area and meet each test circle in only finitely many points. Adding the twelve scores therefore counts all the available weight exactly once.','在十字中，四块的得分恰好为 $\\alpha$，八块恰好为 $\\beta$。$G$ 的支撑落在十字内。公共边的面积为零，和每条测试圆也只交于有限个点。因此十二块得分之和恰好把全部权重数了一次。'));
 return '';
}

function GameRules(ui,n){
 const {t}=ui,hex=n<10,g=hex?Hex:Pack,h=hex?Hex.h:.5;
 const side=(x,y,a,f)=>Ink.poly(g.corners([x,y,a]).map(([u,v])=>[80+28*u,38-28*v]),'tile fill-'+f);
 const a=hex?0:Math.PI/8;
 const s=side(0,0,a,hex?'foam':'a');
 const ps=g.corners([0,0,a]).map(([u,v])=>[80+28*u,38-28*v]);
 const ab=ps.map((p,j)=>[p,ps[(j+1)%ps.length]]).sort(([p,q],[u,v])=>p[1]+q[1]-u[1]-v[1])[0];
 const line=(p,q)=>Ink.line(...p,...q,'face-highlight');
 const show=(body,caption)=>'<div>'+Ink.svg('svg','viewBox="0 0 160 78" aria-hidden="true"',body)+'<span>'+caption+'</span></div>';
 return '<div class="rules-strip">'+show(s+line(...ab),t('Unit sides','边长为一'))+
  show(side(-h,0,0,hex?'sea':'a')+side(h,0,0,'gold'),t('Touching allowed','可以接触'))+
  show(side(0,0,0,'ghost')+side(0,0,.39,hex?'sky':'b')+Ink.path('M111 56 Q126 31 106 17 M116 16 L105 16 L107 26','scribble'),t('Free rotations','可自由旋转'))+'</div>';
}
function BuildChapters(ui,{n,hex,zh,chapter}){
 const {main,$,all,t,url,link,on,article,chapters,icon}=ui;
 const stories=Essay(ui,n),intro=stories[0],questions=stories[6];
 const names=t(['The question','Try it','A surprise','The idea','Closing in','The proof','Puzzles'],['起点','动手试','意外','关键想法','收紧范围','最后一步','小挑战']);
 const numeral=i=>'0'+(i+1);
 const anchor=i=>article(n,chapters[i]);
 const outline=chapters.map((s,i)=>`<a href="${anchor(i)}" data-chapter="${s}"><span>${numeral(i)}</span>${names[i]}</a>`).join('');
 const section=(i,body,cls='')=>`<section class="scene ${cls}" id="scene-${chapters[i]}" tabindex="-1" aria-labelledby="heading-${i}"><div class="wrap">${body}</div></section>`;
 const heading=(title,i)=>`<div class="chapter-index"><span>${numeral(i)}</span> ${names[i]}</div><h2 id="heading-${i}">${title}</h2>`;
 const rules=t('Find the smallest disk containing '+n+(hex?' regular hexagons':' squares')+'. The interiors must be disjoint.','把'+({4:'四',5:'五',10:'十',11:'十一',12:'十二'})[n]+'块'+(hex?'正六边形':'正方形')+'装进尽可能小的圆盘，内部不能重叠。');
 const prologue=section(0,`<div class="essay-copy">${heading(intro.title,0)}<p>${intro.history}</p><p class="quest">${intro.question}</p></div>
 <aside class="rule-sheet"><div class="case-label">${t('The challenge','题目')}</div><p>${rules}</p>${GameRules(ui,n)}
 <a class="essay-ref" href="${url('play')}">${t('Try your own arrangement','试试自己的摆法')} <span aria-hidden="true">→</span></a></aside>`,'first-page');
 const panels=stories.slice(1,6).map(({kind,step,title,start,body,equation,end},j)=>{
   const i=j+1;
   return section(i,`<div class="essay-copy">${heading(title,i)}<p class="prompt">${start}</p>
    <div class="argument"><p>${body}</p><div class="display-eq math">${DiskMath.block(equation)}</div><p>${end}</p>${MarginNote(ui,n,i)}
    <a class="essay-ref" href="${url('proof',n,step)}">${icon('book',17)}${t('Proof explorer · Step '+step,'证明导览 · 第 '+step+' 步')} <span aria-hidden="true">→</span></a></div></div>
    <figure class="diagram exhibit-panel" data-kind="${kind}" aria-labelledby="heading-${i}"></figure>`,i%2===0?'verso':'recto');
 }).join('');
 const quiz=section(6,`<div class="puzzle-intro">${heading(t('Before you turn the page','翻篇之前，试三道小题'),6)}
 <p>${t('Make a prediction. You can change your answer and go back to the diagrams at any time.','先猜一猜。选过的答案随时可以改，也可以回到前面的图里找线索。')}</p>
 <div class="progress-quiz" aria-live="polite"></div></div>
 <div class="quiz-list">${questions.map(({question,answers},j)=>`<div class="puzzle" role="group" aria-labelledby="question-${j}">
 <h3 id="question-${j}"><span>${j+1}.</span> ${question}</h3><div class="quiz-options">${answers.map((a,k)=>`<button type="button" data-answer="${k}" aria-pressed="false">${a}</button>`).join('')}</div>
 <p class="answer" aria-live="polite"></p></div>`).join('')}</div>`,'puzzle-end');
 const inspired=link(ui.nine,t('Nine Squares in a Circle','《圆内放九块正方形》'));
 const dirs=`<div class="reading-end wrap">
    <div><h3>${t('From diagrams to a proof','从图形走到证明')}</h3>
    <p>${t('These drawings use rounded coordinates. Follow the deductions step by step, or compare the statements with the Lean source.','图中坐标有舍入。可以逐步读推导，也可以直接对照论文和 Lean 中的命题。')}</p></div>
    <div class="reading-links"><a href="${url('proof')}" class="button primary">${icon('book',20)}${t('Explore the proof','分步看证明')}</a>
    <a href="${url('proof',n,'guide')}" class="button quiet">${t('Full derivation','连读推导')}</a>
    <a href="${url('verify')}" class="button quiet">${t('Papers & verification','论文与核验')}</a></div>
    </div>`;
 const name=t(hex?'Hexagons':'Squares',hex?'正六边形':'正方形');
 const label=t('In this story','本篇目录');
 $('.hero').insertAdjacentHTML('afterend',`<article id="essay" aria-label="${name} · ${n}"><div class="chapter-track">
    <div class="wrap"><nav class="chapter-nav" aria-label="${label}">${outline}</nav>
    <div class="chapter-mobile"><label for="contents">${n} · ${name}</label>
    <select id="contents" aria-label="${label}">${chapters.map((s,i)=>`<option value="${s}">${numeral(i)}　${names[i]}</option>`).join('')}</select>
    <a id="chapter-up" href="${url('story')}" aria-label="${t('Back to the first diagram','回到开篇图')}">↑</a></div>
    <div class="read-line" aria-hidden="true"></div></div></div>
    ${prologue}${panels}${quiz}${dirs}</article>`);
 const cross=hex?[10,11,12]:[4,5];
 const hooks={
   4:t('Why a square loses','中心为何没围成正方形'),
   5:t('The hidden pentagon','藏起来的正五边形'),
   10:t('Six sliding tiles','六块仍能滑动'),
   11:t('Four tiny tilts','四块微斜的方块'),
   12:t('A rigid cross','唯一的十字')
 };
 main.insertAdjacentHTML('beforeend',`<section class="more-shapes wrap"><div class="continue-label"><h2>${hex?t('Now try squares','再看看正方形'):t('What about hexagons?','换成正六边形呢？')}</h2>
 <a href="${url('story')}">↑ ${t('Back to top','回到开篇')}</a></div>
 <div class="continue-grid">${cross.map(j=>`<a href="${url('story',j)}">${j<10?HexArt.mini(j):Ink.mini(j)}
 <div><span class="case-label">${j} ${t(j<10?'hexagons':'squares',j<10?'块正六边形':'块正方形')}</span><h3>${hooks[j]} →</h3></div></a>`).join('')}</div>
 <p class="afterword">${t('Inspired by '+inspired+' by Roy Sadaka and Astra. The diagrams here are drawn from the individual constructions.','互动讲解形式受到 Roy Sadaka 与 Astra 的'+inspired+'启发。本站图形依据各题构型绘制。')}</p></section>`);
 for(const node of all('#essay .exhibit-panel')){
   const kind=node.dataset.kind;
   if(/^[1-5]$/.test(kind))ProofDiagram(ui,{n,zh,step:+kind},node);
   else Museum(ui,n,node,kind);
 }
 const solved=new Set();
 const progress=()=>{$('.progress-quiz').textContent=t(solved.size+' / 3 correct','已答对 '+solved.size+' / 3')};
 progress();
 all('.puzzle').forEach((box,j)=>{
   const {index,explain}=questions[j];
   const buttons=all('button',box),p=$('.answer',box);
   buttons.forEach((b,k)=>b.onclick=()=>{
      const ok=index===k;
      if(ok)solved.add(j);else solved.delete(j);
      progress();
      buttons.forEach(x=>{x.setAttribute('aria-pressed',x===b);x.classList.toggle('hit',x===b&&ok)});
      p.classList.toggle('hit',ok);
      p.textContent=ok?t('Correct. ','答对了。')+explain:t('Try again. Look at the diagram for this part. ','再想想。可以回到相应的图里做个实验。');
      DiskMath.prose(p);
      if(!ok){
        const part=({4:[1,4,1],5:[1,3,5],10:[1,3,4],11:[4,5,3],12:[2,3,5]})[n][j];
        const a=document.createElement('a');a.href=anchor(part);a.textContent=names[part]+' ↑';p.append(a);
      }
   });
 });
 const contents=$('#contents'),nav=all('.chapter-nav a'),targets=all('#essay .scene');
 const track=$('.chapter-track'),bar=$('.read-line'),essay=$('#essay');
 let active=-1,ticket;
 contents.onchange=()=>{const to=article(n,contents.value);if(to===location.hash)$('#scene-'+contents.value).scrollIntoView();else location.hash=to};
 function status(){
   ticket=0;
   const edge=track.offsetHeight+Math.min(125,innerHeight*.21);
   let i=0;
   for(let j=1;j<targets.length;j++)if(targets[j].getBoundingClientRect().top<=edge)i=j;
   if(i!==active){
     nav.forEach((a,j)=>{if(i===j)a.setAttribute('aria-current','location');else a.removeAttribute('aria-current')});
     contents.value=chapters[i];active=i;
   }
   const box=essay.getBoundingClientRect(),fraction=Math.max(0,Math.min(1,(-box.top+track.offsetHeight)/Math.max(1,box.height-innerHeight)));
   bar.style.transform='scaleX('+fraction+')';
 }
 const schedule=()=>{if(!ticket)ticket=requestAnimationFrame(status)};
 on(window,'scroll',schedule,{passive:true});on(window,'resize',schedule);
 ui.clean(()=>cancelAnimationFrame(ticket));
 status();
}
