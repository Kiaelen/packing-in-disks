'use strict';
function ReadHexagons(t,n,step){
 if(n===4)return [
 [
  t('Why do the two pairs meet the wall together?','为什么最好的时候，两对要同时触壁？'),
  [
   [t('Measure one tile first','先量一块六边形'),
    t('Join the center to the vertices. Each triangle is equilateral with side one. Its altitude $h$ is the distance to a side. The distance to a tip is one. These unequal lengths are why equal center distances waste space.','把中心连到六个顶点，得到六个边长为一的等边三角形。三角形的高 $h$ 就是中心到边的距离。中心到尖角却有整整一。两种长度不同，这就解释了为什么把中心摆得一样远会浪费空间。'),
    "h=\\sqrt{1-\\left(\\tfrac12\\right)^2}=\\frac{\\sqrt3}{2}"],
   [t('Find the contact equation','从两块的接触写出方程'),
    t('Place two centers at $(x,0)$ and $(0,y)$. Orient both tiles with vertical sides. A unit vector perpendicular to their shared sloping edge is $(\\tfrac{1}{2},-h)$. Dot the center displacement $(x,-y)$ with that vector. At contact the two projected half-widths add up to $2h$.','把两块的中心分别放在 $(x,0)$、$(0,y)$，都保留竖直的边。公共斜边的一根单位法向量是 $(\\tfrac{1}{2},-h)$。把中心位移 $(x,-y)$ 与它点乘。两块相接时，沿这个方向的两个半宽正好加到 $2h$。'),
    ["\\frac{x}{2}+hy=2h","y=2-\\frac{x}{2h}"]],
   [t('Minimize the larger of two distances','让较大的那个距离尽量小'),
    t('On the right the farthest vertices are $(x+h,\\pm\\tfrac{1}{2})$. At the top the farthest vertex is $(0,y+1)$. As $x$ increases the first distance increases, while the second decreases. Before they cross, increasing $x$ helps. After they cross it hurts.','右边一块最远的顶点在 $(x+h,\\pm\\tfrac{1}{2})$，上边一块最远的顶点在 $(0,y+1)$。让 $x$ 增大，第一个距离上升，第二个下降。交点之前增大 $x$ 能缩小圆，过了交点再增大 $x$ 就适得其反。'),
    "R=\\sqrt{(x+h)^2+\\tfrac14}=3-\\frac{x}{2h}"],
   [t('Solve and check the root','解出半径，再检查根'),
    t('Write $x= 2h(3-R)$ and substitute. Since $h^{2}=\\tfrac{3}{4}$, the square of $x+h$ is $3(7-2R)^{2}/4$. Expand, collect powers of $R$ and discard the root above three, which would put $x$ below zero.','用 $x= 2h(3-R)$ 代入。由 $h^{2}=\\tfrac{3}{4}$，得到 $(x+h)^{2}= 3(7-2R)^{2}/4$。展开、合并 $R$ 的同次项。大于三的根会让 $x$ 变成负数，必须舍去。'),
    ["2R^2-21R+37=0","H_4=\\frac{21-\\sqrt{145}}{4}"],
    t('This constructs a packing. From now on consider any packing in a disk of radius at most $H_{4}$, with no assumption of parallel sides.','这样得到一个放得下的构型。接下来研究半径至多 $H_{4}$ 的任意摆法，允许每块朝向不同。')]
  ],
  t('Replace $x$ and $y$ by the same $d$. How far does the top vertex reach?','如果强制 $x$ 和 $y$ 都等于 $d$，最上面的尖角会到多远？'),
  t('The contact equation gives $d= 2h/(\\tfrac{1}{2}+h)\\approx 1.26795$. The top vertex needs 2.26795, about 0.02835 more than $H_{4}$.','相接条件给出 $d= 2h/(\\tfrac{1}{2}+h)\\approx 1.26795$。最上面的尖角需要半径 2.26795，比 $H_{4}$ 多约 0.02835。')
 ],
 [
  t('What exactly does the two-tile example refute?','两块的反例，究竟推翻了哪一步？'),
  [
   [t('Identify the tempting shortcut','把想走的捷径写清楚'),
    t('Four positive gaps around the circle add up to $360^\\circ$. If every pair of center rays had smaller angle at least $90^\\circ$, all four gaps would have to equal $90^\\circ$. Check that pairwise claim before trying to exploit equality.','四段周角合计 $360^\\circ$。如果任意两条中心射线的较小夹角都至少为 $90^\\circ$，四段就只能都是 $90^\\circ$。在分析等号前，先检查这个关于任意一对的断言。')],
   [t('Keep the contact and move both centers','让两块贴着同一条边一起移动'),
    t('Use horizontal touching sides with centers $(a,h)$ and $(a,-h)$, where $h=\\frac{\\sqrt{3}}{2}$. The first tile lies above the horizontal axis and the second below it. Their interiors cannot overlap. By reflection the center gap $\\theta$ is twice the angle at the origin in the upper triangle.','两块以水平边贴合，中心在 $(a,h)$ 和 $(a,-h)$，其中 $h=\\frac{\\sqrt{3}}{2}$。一块在横轴上方，另一块在下方，内部不可能重叠。上下对称，所以中心夹角 $\\theta$ 是上方直角三角形中原点处角度的两倍。'),
    "\\tan\\frac{\\theta}{2}=\\frac{h}{a}"],
   [t('Check both requirements','夹角和外圆都得检查'),
    t('Since $a= 0.91$ exceeds $h,\\theta$ is less than $90^\\circ$. The outer corner $(a+\\tfrac{1}{2},2h)$ is farther than the right tip $(a+1,h)$ because the difference of their squared distances is $1.5-a$. The other vertices are no farther by symmetry or direct comparison.','取 $a= 0.91$，大于 $h$，因此 $\\theta$ 小于 $90^\\circ$。外角 $(a+\\tfrac{1}{2},2h)$ 比右尖角 $(a+1,h)$ 更远，因为两者的距离平方之差是 $1.5-a$。利用对称性或逐点比较，其余顶点都不更远。'),
    "\\left(0.91+\\tfrac12\\right)^2+(2h)^2=4.9881 \\lt H_4^2",
    t('Both tiles therefore fit. The failed inequality used only the centers. A new direction will also depend on the orientation of the edges.','两块的确都放得下。失效的角度估计只用了中心。下一步要让新的方向同时记住边的朝向。')]
  ],
  t('At what value of $a$ is $\\theta$ exactly a right angle?','$a$ 取多少时，$\\theta$ 恰好是直角？'),
  t('At $a= h$, because $\\tan 45^\\circ= 1$. Moving farther to the right immediately makes the gap smaller.','$a= h$，因为 $\\tan 45^\\circ= 1$。继续向右平移，夹角就会小于直角。')
 ],
 [
  t('Derive the correction instead of guessing it','怎样反过来算出指针的修正角？'),
  [
   [t('Fix a local coordinate system','先固定局部坐标系'),
    t('Keep the disk center $O$ as the origin. Use a side normal as the horizontal axis and reflect if needed. The center $(x,y)$ then lies in the first $30^\\circ$ sector. The corner $(x+h,y+\\tfrac{1}{2})$ faces outward. Write $R= H_{4}$ and $D= 2h(3-R)$.','原点仍取圆心 $O$。选一条边法线当横轴，必要时翻转坐标系。中心 $(x,y)$ 就在第一段 $30^\\circ$ 扇区里，朝外的角是 $(x+h,y+\\tfrac{1}{2})$。记 $R= H_{4}$，$D= 2h(3-R)$。'),
    ["0\\le\\sqrt3\\,y\\le x","(x+h)^2+(y+\\tfrac12)^2\\le R^2"]],
   [t('Eliminate one coordinate','把一个变量消掉'),
    t('Hold $y$ fixed and increase $x$ to the largest possible value $A$. This is a one-tile estimate. We never require all the extended tiles to coexist. The point $(A,y)$ now runs along the green arc.','固定 $y$，把 $x$ 增大到允许的最大值 $A$。这是对一块作估计，无须把所有块一起推到那里。图中的点 $(A,y)$ 只沿绿色弧线移动。'),
    "A=\\sqrt{R^2-(y+\\tfrac12)^2}-h"],
   [t('Choose the place where equality is needed','先指定哪一种法线必须取等'),
    t('At a normal angle of $60^\\circ$ the extended tile has minimum projection $A/2+ hy- h$. Seek a bound that loses $K$ units of projection for each radian of angular error. Put $q= h- D/2$ and $K= 12q/\\pi$. We want equality along the whole arc at this normal.','法线角取 $60^\\circ$，延长后的六边形在这个方向上的最小投影是 $A/2+ hy- h$。希望角度每偏一弧度，允许的投影上界就少 $K$。令 $q= h- D/2$、$K= 12q/\\pi$，并要求这一法线沿整段弧取等。'),
    ["\\frac{A}{2}+hy-h+K\\left(\\frac{\\pi}{3}-f\\right)=3q","Kf=\\frac{A}{2}+hy-\\frac{D}{2}"],
    t('Use $K\\pi /3= 4q$ to pass from the first line to the second. The value $3q= K\\pi /4$ will give a $90^\\circ$ bound when two tiles are considered.','从第一行到第二行只用 $K\\pi /3= 4q$。之所以选 $3q= K\\pi /4$，是为了把两块的估计加起来时得到 $90^\\circ$。')],
   [t('Check the bottom endpoint','代入下端点做一次检查'),
    t('At $y= 0, A= D$, so $f= 0$. The upper endpoint gives $f=\\pi /6$. The paper bounds every intermediate value between these endpoints using the tangent line to the arc. All products with $K$ use radians.','当 $y= 0$ 时，$A= D$，于是 $f= 0$。上端点给出 $f=\\pi /6$。论文利用弧的切线把中间所有 $f$ 都夹在这两个值之间。与 $K$ 相乘的角全部用弧度。')]
  ],
  t('Why do six possible side normals suffice to put the center within $30^\\circ$ of one of them?','只用六个边法线方向，为什么总能找到一个与中心射线相差不超过 $30^\\circ$ 的？'),
  t('The normals are spaced by $60^\\circ$. Any direction between two consecutive ones is within $30^\\circ$ of the nearer one. A tie can be broken either way.','相邻法线相隔 $60^\\circ$。任意方向落在相邻两根之间，到较近那根的角距至多 $30^\\circ$。一样近时任选一根即可。')
 ],


 [
  t('Why is a projection bound an inequality about angles?','为什么投影会限制角度？'),
  [
   [t('Read the nearest end of the shadow','先看影子的近端'),
    t('For a unit vector $u=(\\cos t,\\sin t)$, project a point $P$ to the signed number $P\\cdot u$. The six vertices project to six numbers. A point inside the hexagon is a convex combination of vertices, so the smallest of these numbers is the smallest projection $b(t)$ of the whole tile.','沿单位向量 $u=(\\cos t,\\sin t)$ 投影，就是把点 $P$ 变成一个有正负的数 $P\\cdot u$。六个顶点变成六个数。六边形内的每一点都是顶点的凸组合，因此这六个数的最小值就是整块的最小投影 $b(t)$。')],
   [t('Which normals do we need?','哪些法线才需要考虑？'),
    t('A vertex direction is always within $30^\\circ$ of the center ray. By the cosine rule a tile with center distance $d$ needs radius squared at least $d^{2}+ 2hd+ 1$, so $d\\le D$. The inscribed disk of radius $h$ gives $b\\le D-h$. For opposite normals of a separating line we have $b_{1}+b_{2}\\ge 0$. Each $b$ must therefore be at least $h-D$.','相对六边形中心，至少有一个顶点方向与中心射线相差不超过 $30^\\circ$。余弦定理给出所需半径平方至少为 $d^{2}+ 2hd+ 1$，其中 $d$ 是中心距，故 $d\\le D$。又由半径 $h$ 的内切圆知 $b\\le D-h$。分离线两侧满足 $b_{1}+b_{2}\\ge 0$，所以每一侧都必须有 $b\\ge h-D$。')],
   [t('Work through one full angular interval','完整算一段法线角'),
    t('Take $0\\le t\\le\\pi /3$. Project the vertex $(x-h,y-\\tfrac{1}{2})$ and use $x\\le A$. The minimum cannot exceed the projection of that vertex. This gives $b(t)\\le g(t)$. Differentiate and use Cauchy–Schwarz.','取 $0\\le t\\le\\pi /3$。投影顶点 $(x-h,y-\\tfrac{1}{2})$，再用 $x\\le A$。最小投影不会超过这个顶点的投影，于是 $b(t)\\le g(t)$。求导后用柯西不等式。'),
    ["g(t)=(A-h)\\cos t+(y-\\tfrac12)\\sin t","|g'(t)|\\le\\sqrt{(A-h)^2+(y-\\tfrac12)^2}","\\phantom{|g'(t)|}\\le\\sqrt{\\tfrac12}\\lt K"],
    t('Here $h=\\frac{\\sqrt{3}}{2}, 1.07\\lt A\\lt 1.32$ and $0\\le y\\lt 0.62$. Both squared terms are at most $\\tfrac{1}{4}$. On the left of $f$ the derivative of $g(t)+K|t-f|$ is negative. On the right it is positive. A maximum must be at one of the two ends.','这里 $h=\\frac{\\sqrt{3}}{2}$，$1.07\\lt A\\lt 1.32$，$0\\le y\\lt 0.62$，所以根号中的两项各不超过 $\\tfrac{1}{4}$。在 $f$ 左边，$g(t)+K|t-f|$ 的导数为负，在右边为正。最大值只能在两端出现。')],
   [t('Compare the two ends','比较两端的值'),
    t('At $\\pi /3$ the value is $3q$ by design. At zero the value is $3A/2+ hy- h- D/2$. Dot $(A+h,y+\\tfrac{1}{2})$ with the unit vector $(h,\\tfrac{1}{2})$. Its length is $R$, so the dot product is at most $R$. This gives $3A/2+ hy\\le 2h(R-1)$, exactly what we need at zero.','在 $\\pi /3$ 处，按设计值为 $3q$。在零处，值为 $3A/2+ hy- h- D/2$。将长度为 $R$ 的向量 $(A+h,y+\\tfrac{1}{2})$ 与单位向量 $(h,\\tfrac{1}{2})$ 点乘，结果至多为 $R$。整理得 $3A/2+ hy\\le 2h(R-1)$，恰好补上零处所需的界。'),
    "b(t)+K|t-f|\\le K\\frac{\\pi}{4}",
    t('The source treats the other angles separately as the supporting vertex changes. For the next step we use its bound on all relevant normals.','换到其余角度时，决定最小投影的顶点可能改变，原文逐段处理。下一步使用的是全部相关法线上的界。')]
  ],
  t('At $f$, does the auxiliary function have a peak or a valley?','辅助函数在 $f$ 那里是峰顶还是谷底？'),
  t('A valley. The one-sided slopes are $g^{\\prime}(f)-K$ and $g^{\\prime}(f)+K$. Their signs are opposite, in that order.','是谷底。左右导数分别为 $g^{\\prime}(f)-K$ 和 $g^{\\prime}(f)+K$，先负后正。')
 ],
 [
  t('Turn two shadows into a quarter turn','从两段投影推出四分之一圈'),
  [
   [t('Draw the separating line','画出分离线'),
    t('Two convex polygons with disjoint interiors can be put on opposite sides of a line. Sliding this line until it first touches a polygon gives a supporting line. Write the separator as $P\\cdot u= c$, with a unit normal $u$ pointing into the first tile’s half-plane.','两个内部不交的凸多边形总能放在一条直线的两侧。平移这条线直到刚好接触一个多边形，便得到支撑线。把分离线写成 $P\\cdot u= c$，单位法向量 $u$ 指向第一块所在的一侧。'),
    ["P_1\\cdot u\\ge c,\\quad P_2\\cdot u\\le c","b_1\\ge c,\\quad b_2\\ge -c"],
    t('The second tile uses $-u$, which explains the minus sign. Add the two inequalities and the unknown position $c$ disappears.','第二块沿 $-u$ 投影，所以有负号。两式相加，分离线的位置 $c$ 就消掉了。')],
   [t('Insert the one-tile bounds','代入单块估计'),
    t('Let $s_{i}$ be the smaller angle between the assigned ray of tile $i$ and its normal. The previous estimate bounds each $b_{i}$ by $K(\\pi /4-s_{i})$. Add the two bounds, then divide by the positive $K$.','记第 $i$ 块的指针和它那根法线之间的较小角为 $s_{i}$。上一步给出 $b_{i}\\le K(\\pi /4-s_{i})$。相加，再除以正数 $K$。'),
    ["0\\le b_1+b_2\\le K\\left(\\frac{\\pi}{2}-s_1-s_2\\right)","s_1+s_2\\le\\frac{\\pi}{2}"]],
   [t('Walk from one normal to the other','从一根法线走到另一根'),
    t('The normals are opposite. A route on the unit circle from the first normal to its assigned ray, then to the other ray, then to the opposite normal has length at least $\\pi$. If the gap between assigned rays is $\\delta$, this is the triangle inequality for angular distance.','两根法线方向相反。沿单位圆从第一根法线走到它的指针，再走到另一根指针，最后到反向法线，总路程至少是 $\\pi$。记两指针间的较小角为 $\\delta$，用的正是圆周角距离的三角不等式。'),
    "\\pi\\le s_1+\\delta+s_2\\implies\\delta\\ge\\frac{\\pi}{2}"]
  ],
  t('If one offset is $55^\\circ$ and the other is $31^\\circ$, how far apart must the assigned rays be?','如果两个偏角分别为 $55^\\circ$、$31^\\circ$，两根指针要至少相隔多少度？'),
  t('At least $94^\\circ$, since $180-55-31= 94$. Four such neighboring positions cannot include this strict gap because the three other gaps need at least $270^\\circ$.','至少 $94^\\circ$，因为 $180-55-31= 94$。四块等号构型里不能有这样的相邻间隔，其他三段至少还要 $270^\\circ$。')
 ],
 [
  t('Why do just two tile types survive?','为什么最后只剩两种朝向？'),
  [
   [t('Make every inequality tight','把每一个等号追回来'),
    t('Put the four assigned directions in order. Four gaps of at least $90^\\circ$ sum to $360^\\circ$, so they are all $90^\\circ$. For each neighboring pair both projection estimates must be exact. A positive loss in either would increase its gap.','把四根指针按圆周顺序排好。四段都至少 $90^\\circ$，相加却只有 $360^\\circ$，因此每段都是 $90^\\circ$。每一对邻居的两个投影估计都必须取等，只要哪一侧损失一点，间隔就会更大。'),
    "4\\times90^\\circ=360^\\circ",
    t('Equality requires $x= A$. Thus an outer vertex is on the candidate circle, proving that a smaller enclosing disk cannot work.','等号要求 $x= A$。于是必有顶点在候选外圆上，更小的圆盘就不可能容纳这组图形。')],
   [t('Use both neighbors of the same tile','同一块要同时照顾两侧'),
    t('At equality the three arcs used in the triangle inequality form a shortest route without backtracking. The neighbor clockwise from a given ray requires an offset of one sign. The counterclockwise neighbor requires the opposite sign. A reflection reverses both signs together.','角距离三角不等式取等，刚才走的三段弧必须组成一条不折返的最短路。顺时针的邻居要求法线偏向一侧，逆时针的邻居要求它偏向另一侧。翻转局部坐标系只会同时交换两个符号。'),
    "t_--f\\le0,\\qquad t_+-f\\ge0",
    t('These are two different normals. Since $0^\\circ\\le f\\le 30^\\circ$, the equality at $t= 60^\\circ$ alone cannot supply both signs.','这是针对两根不同的法线。因为 $0^\\circ\\le f\\le 30^\\circ$，仅靠 $t= 60^\\circ$ 的等号无法同时满足两种要求。')],
   [t('Read the endpoint cases','读出两个端点'),
    t('At the bottom of the limiting arc, $y= 0$ and $f= 0^\\circ$. The possible normals have $t=\\pm 60^\\circ$, giving a $60^\\circ$ offset. At the top, $f= 30^\\circ$ and $t$ is $0^\\circ$ or $60^\\circ$, so the offset is $30^\\circ$. The first type faces the rim with a side, the other with a vertex.','极限弧下端 $y= 0$，$f= 0^\\circ$。两根可用法线的 $t$ 为 $\\pm 60^\\circ$，偏角都是 $60^\\circ$。上端 $f= 30^\\circ$，可用的 $t$ 为 $0^\\circ$ 或 $60^\\circ$，偏角都是 $30^\\circ$。前一种以边朝外，后一种以顶点朝外。'),
    "60^\\circ+30^\\circ=90^\\circ",
    t('The types must alternate. Each center ray and its distance are now fixed relative to the first, and each tile’s orientation is fixed up to its own symmetries. A fifth ray would need $450^\\circ$.','故两种类型只能交替。相对第一块，其余各块的中心方向、中心距都确定了，每块的朝向也只差自身对称。若再多一根指针，就需要 $450^\\circ$。')]
  ],
  t('Could a rotated copy of the whole cross count as a second solution?','把整幅构型旋转一下，会得到第二个不同的最优解吗？'),
  t('The uniqueness statement allows a common rotation and permutation. The relative positions and orientations remain the same.','唯一性命题允许整体旋转和重新编号。各块之间的相对位置、相对朝向都没变。')
 ]
 ][step-1];

 return [
 [
  t('What fixes the size of the hole?','中心空洞的大小从哪里来？'),
  [
   [t('Start with the edge facing the hole','先盯住朝向空洞的那条边'),
    t('Give each hexagon side length one. Try to make its inner edge a side of a regular pentagon. Draw radii to the two ends and bisect the angle between them. The resulting right triangle has opposite leg $\\tfrac{1}{2}$ and an angle of $36^\\circ$ at the origin. Let $A$ be the pentagon’s circumradius.','取正六边形边长为一。先试着让每块最靠里的边拼出一个正五边形。连接圆心到这条边的两端，再平分中间的角。所得直角三角形在圆心处的角为 $36^\\circ$，对边长为 $\\tfrac{1}{2}$。记五边形的外接圆半径为 $A$。'),
    ["A\\sin36^\\circ=\\tfrac12","D=A\\cos36^\\circ+h=\\tfrac12\\cot36^\\circ+h"],
    t('Here $h=\\frac{\\sqrt{3}}{2}$ is the height of an equilateral triangle of side one. Add it to the distance to the pentagon edge to reach the tile center at distance $D$.','这里 $h=\\frac{\\sqrt{3}}{2}$ 是单位等边三角形的高。从圆心到五边形的边，再走一个 $h$ 就到了这块的中心，总距离为 $D$。')],
   [t('Give each tile its own sector','给每一块划一个扇区'),
    t('Place one center at $(D,0)$. Its inner vertices $(D-h,\\pm\\tfrac{1}{2})$ are on the two boundary rays. Its outer vertices have the same heights and larger first coordinate. The two remaining vertices $(D,\\pm 1)$ fit because','把第一块的中心放在 $(D,0)$。内侧两顶点 $(D-h,\\pm\\tfrac{1}{2})$ 正好落在两条边界射线上，外侧两顶点高度相同且更靠右。最后两个顶点 $(D,\\pm 1)$ 也在扇区内，因为'),
    "D\\tan36^\\circ=h\\tan36^\\circ+\\tfrac12>1",
    t('The sector is convex, so the edges and interior fit too. Five copies rotated in steps of $72^\\circ$ have disjoint interiors.','扇区是凸的，六个顶点都进去了，边和内部也就都进去了。每转 $72^\\circ$ 放一份，五块的内部自然互不相交。')],
   [t('Pay for the farthest vertex','用最远顶点定半径'),
    t('Compare the squared distances of $(D+h,\\tfrac{1}{2})$ and $(D,1)$. Their difference is 2Dh because $h^{2}+\\tfrac{1}{4}= 1$. The first wins. A disk containing every vertex contains the entire convex polygon.','比较 $(D+h,\\tfrac{1}{2})$ 与 $(D,1)$ 到圆心的距离平方。利用 $h^{2}+\\tfrac{1}{4}= 1$，前者恰好多 2Dh。只要圆盘包住所有顶点，就包住了整个凸多边形。'),
    ["R^2=(D+h)^2+\\tfrac14","\\cot^2 36^\\circ=1+\\frac{2}{\\sqrt5}"],
    t('Substitution recovers the radical in the theorem. At this point we have an upper bound. We still have to rule out a tighter, asymmetric arrangement.','代入就能得到定理中的根式。目前只证了上界。接下来还得排除挤得更紧的不对称摆法。')]
  ],
  t('If the pentagon hole had side 0.9, could a whole unit edge still coincide with one side?','如果把五边形的边长改成 0.9，一条单位边还能完整贴在它的一边上吗？'),
  t('No. Its two ends could no longer both be the corners of that side. This spoils the construction, but alone says nothing about other packings.','不能。那条单位边的两端不可能同时是这一边的端点。这只说明原来的拼法失效了，还不能排除别的摆法。')
 ],
 [
  t('Why can a separating line turn at a contact?','为什么接触点不动，分离线却能转？'),
  [
   [t('Turn a line into a number','把一条直线变成一个数'),
    t('A unit vector $u$ chooses an axis. The signed coordinate of a point $X$ along it is $X\\cdot u$. For tile $H$ write $b(u)$ for the smallest coordinate of any of its points. A line $X\\cdot u= c$ keeps $H$ on its positive side exactly when $b(u)\\ge c$. The minimum occurs at a vertex, possibly along an entire edge.','选单位向量 $u$ 作投影轴，点 $X$ 在轴上的有向坐标是 $X\\cdot u$。把六边形 $H$ 上所有点的最小坐标记作 $b(u)$。整块落在直线 $X\\cdot u= c$ 的正侧，恰好等价于 $b(u)\\ge c$。最小值在某个顶点达到，有时整条边都达到。')],
   [t('Follow the same inner corner','追踪同一个内侧顶点'),
    t('Measure the normal angle $s$ from the radial direction of the first tile, choosing the sign so its lower inner vertex is nearest in projection. From $0^\\circ$ to $60^\\circ$ this vertex stays a minimizer. In the construction $D-h= A\\sin 54^\\circ$ and $\\tfrac{1}{2}= A\\cos 54^\\circ$.','从第一块的径向量起法线角 $s$，选好正向，让内侧下顶点的投影最小。从 $0^\\circ$ 转到 $60^\\circ$，该顶点一直是最小值点之一。利用构造中的 $D-h= A\\sin 54^\\circ$ 和 $\\tfrac{1}{2}= A\\cos 54^\\circ$，就有'),
    ["b(s)=(D-h)\\cos s-\\tfrac12\\sin s","\\phantom{b(s)}=A\\sin(54^\\circ-s)"]],
   [t('Now look from the other side','再从另一边看'),
    t('The adjacent radial axes are $72^\\circ$ apart. Opposite normals must span $180^\\circ$, leaving $108^\\circ$ to divide between offsets $s$ and $108^\\circ-s$. Each must lie between $0^\\circ$ and $60^\\circ$ to keep the shared vertex active.','相邻两块的径向相隔 $72^\\circ$。一对相反的法线相差 $180^\\circ$，剩下的 $108^\\circ$ 分给两边的偏角 $s$ 和 $108^\\circ-s$。要让公共顶点在两边都继续取到最小值，两个偏角都得在 $0^\\circ$ 到 $60^\\circ$ 之间。'),
    ["48^\\circ\\le s\\le60^\\circ","b(s)+b(108^\\circ-s)=0"],
    t('The sine arguments are opposites. Each such line passes through the same corner and separates the two interiors. This entire interval must survive in a sharp bound.','两项正弦的自变量互为相反数。整段角度里的直线都能穿过同一顶点，把两个内部隔开。因此精确的估计必须保留这一整段取等情形。')]
  ],
  t('Which line through the common corner also passes through the origin?','穿过公共顶点的分离线中，哪条也穿过圆心？'),
  t('Take $s= 54^\\circ$. Then $b(s)= 0$, so its equation is $X\\cdot u= 0$. For $s= 48^\\circ$ the two offsets are $48^\\circ$ and $60^\\circ$ and the signed distance is positive on the first axis.','取 $s= 54^\\circ$，这时 $b(s)= 0$，方程是 $X\\cdot u= 0$。若取 $s= 48^\\circ$，两边偏角分别为 $48^\\circ$ 与 $60^\\circ$，在第一根投影轴上读出的有向距离大于零。')
 ],
 [
  t('How do we choose an angle for a tilted tile?','斜着的六边形，该给它分配哪个角？'),
  [
   [t('Give the tile its own axes','让坐标轴跟着六边形转'),
    t('Choose the outward side normal closest to the ray from the origin to the center. Use it as the horizontal axis. Reflect the other axis if necessary, so the center lies between $0^\\circ$ and $30^\\circ$. Temporarily push the center outward along its ray until the farthest corner meets the wall. Call this new center $(x,y)$.','选最靠近中心射线的一根外法线做横轴。必要时把纵轴翻转，使中心方向落在 $0^\\circ$ 到 $30^\\circ$。沿这条射线暂时把中心往外推到最远的顶点触壁，把新中心叫作 $(x,y)$。'),
    "(x+h)^2+(y+\\tfrac12)^2=R^2",
    t('This gives one variable $y$ in place of two coordinates. We only compare projections for one tile at a time. The pushed copies need never fit together.','这样只剩下高度 $y$ 一个变量。我们每次只比较一块的投影，完全不要求推完之后的几块还能拼在一起。')],
   [t('Check the direction of the inequality','先确认往外推不会把不等号弄反'),
    t('The wall bounds every center distance by $D$. Each tile contains a disk of radius $h$, so the other tile’s minimum projection is at most $D-h$. Separation gives $b\\ge h-D$ on our side. The center $C$_H projects at least $h$ farther than that minimum.','圆壁把每个中心距离限制在 $D$ 以内。每块都含半径 $h$ 的内切圆盘，另一块沿相反法线的最小投影至多为 $D-h$。分离条件于是给出本块 $b\\ge h-D$。本块中心 $C$_H 的投影又至少比 $b$ 多 $h$。'),
    "C_{\\!H}\\cdot u\\ge 2h-D>0",
    t('Scaling that center by a factor greater than one increases all six vertex projections by the same positive amount. An upper bound after the push is safe before it.','把这个中心向量乘一个大于一的数，六个顶点的投影都会增加同一个正数。因此推出去之后的上界对原来的位置也有效。')],
   [t('Why the formula changes at $\\tfrac{1}{4}$','为什么公式在 $\\tfrac{1}{4}$ 处分段'),
    t('Call the assigned angle $f$. Extending the sine formula of the previous step to every offset would impose incompatible slopes at $y= 0$. The normal at $0^\\circ$ needs $f^{\\prime}(0)$ below 0.414, while the one at $60^\\circ$ needs it above 0.90, in radians per unit length. So the proof changes the bound outside the contact interval and chooses a small correction.','记分配的角为 $f$。如果把上一步的正弦公式照搬到所有偏角，在 $y= 0$ 处就会出现矛盾。$0^\\circ$ 法线要求 $f$ 的初始斜率小于 0.414，$60^\\circ$ 法线却要求它大于 0.90，单位是弧度每单位长度。于是论文在接触区间之外另做上界，再选一个小修正。'),
    ["f=2\\arctan \\rho","\\rho=\\begin{cases}0.454y& y\\le\\tfrac14,\\\\0.032+0.32y & y>\\tfrac14.\\end{cases}"],
    t('The initial slope is 0.908. Splitting at $\\tfrac{1}{4}$ gives two convenient rational formulas to check. Values on either side need not match because each tile is bounded separately at its own height.','初始斜率是 0.908。选 $\\tfrac{1}{4}$ 分段可以得到两条便于核验的有理公式。每块只按自己的高度做一次估计，两段不需要连续拼接。')]
  ],
  t('How does the half-angle substitution help with exact calculations?','换成半角正切，为什么方便精确计算？'),
  t('Use $\\cos f=(1-\\rho^{2})/(1+\\rho^{2})$ and $\\sin f= 2\\rho /(1+\\rho^{2})$. The denominator is positive. Multiplying an inequality by it leaves its direction unchanged.','利用 $\\cos f=(1-\\rho^{2})/(1+\\rho^{2})$、$\\sin f= 2\\rho /(1+\\rho^{2})$。分母始终为正，清分母时不等号方向不变。')
 ],
 [
  t('How does a projection become a gap of $72^\\circ$?','怎样从投影算出 $72^\\circ$ 的间隔？'),
  [
   [t('Design the upper bound backwards','从想要的结论倒推上界'),
    t('For a separating normal at local angle $t$, let $s$ be its angular distance from the assigned direction $f$. We want an upper bound $B(s)$ on the minimum projection $b$. It must decrease with $s$, and a pair of readings at offsets adding to $108^\\circ$ should cancel. The part from $48^\\circ$ to $60^\\circ$ is already fixed by the contact.','设分离法线的局部方向是 $t$，它与分配方向 $f$ 的夹角是 $s$。我们想给最小投影 $b$ 找一个关于 $s$ 的上界 $B$。它要随着 $s$ 增大而下降，还要让两个偏角之和为 $108^\\circ$ 时读数相消。中间 $48^\\circ$ 到 $60^\\circ$ 的一段，已经由接触情形决定了。'),
    ["q=A\\sin6^\\circ=h-\\frac{D}{2}","J(v)=q\\cos v+1.06\\sin v","B(108^\\circ-s)=-B(s)"],
    t('Before $48^\\circ$ use $J(48^\\circ-s)$. In the middle use $A\\sin(54^\\circ-s)$. After $60^\\circ$ use $-J(s-60^\\circ)$ up to $120^\\circ$. The next step explains the hard part, proving $b\\le B(s)$.','$48^\\circ$ 之前用 $J(48^\\circ-s)$，中间用 $A\\sin(54^\\circ-s)$，$60^\\circ$ 之后到 $120^\\circ$ 用 $-J(s-60^\\circ)$。最费力的是证明 $b\\le B(s)$，下一步专讲这件事。')],
   [t('Use the sign of the sum','看看两边相加的符号'),
    t('Call the two offsets $a$ and $b^{\\prime}$. Opposite projections of the separating line are $c$ and $-c$. The two tile minima sum to at least zero. An offset of $108^\\circ$ or larger is impossible because $B(108^\\circ)$ is already less than $h-D$, the lower limit from the previous step.','把两个偏角写成 $a$ 和 $b^{\\prime}$。一条分离线在相反两轴上的坐标是 $c$ 与 $-c$，两块的最小投影相加至少为零。单个偏角也不可能达到 $108^\\circ$，因为 $B(108^\\circ)$ 已经比上一步得到的下限 $h-D$ 更小。'),
    ["0\\le B(a)+B(b')","B(a)\\ge -B(b')=B(108^\\circ-b')","a+b'\\le108^\\circ"],
    t('In the last line the inequality reverses because $B$ strictly decreases.','最后一行不等号掉头，原因正是 $B$ 严格递减。')],
   [t('Walk from one normal to the other','沿着角度走一趟'),
    t('Start at one normal, turn to its assigned ray, turn through the shorter gap $\\delta$ to the other ray, and finally turn to the opposite normal. The total route cannot be shorter than a half-turn.','从第一根法线转到第一条分配射线，再沿短弧转过 $\\delta$ 到第二条射线，最后转到相反的法线。这趟路的总角度不可能少于半圈。'),
    ["180^\\circ\\le a+\\delta+b'","\\delta\\ge180^\\circ-108^\\circ=72^\\circ"]]
  ],
  t('Why is $J$ increasing from $0^\\circ$ to $60^\\circ$?','怎样知道 $J$ 在 $0^\\circ$ 到 $60^\\circ$ 上递增？'),
  t('Differentiate in radians. $J^{\\prime}(v)= 1.06\\cos v- q\\sin v\\ge 0.53- q\\gt 0$. The minus signs in the two outer pieces then make $B$ decrease.','用弧度求导，$J^{\\prime}(v)= 1.06\\cos v- q\\sin v\\ge 0.53- q\\gt 0$。再看两侧公式里的负号，就知道 $B$ 在两侧都是递减的。')
 ],
 [
  t('Can finitely many checks cover every angle and height?','有限次核验，怎么管住所有角度和高度？'),
  [
   [t('Freeze the height first','先把高度固定'),
    t('Let $G(t)$ be the least vertex projection after the radial extension. We need the difference $B(|t-f|)-G(t)$ to stay nonnegative. Cut the angle range wherever the minimizing vertex or the formula for $B$ changes, including $t= f$. On each piece the difference has the form','把推出去之后最小的顶点投影记作 $G(t)$。要证 $B(|t-f|)-G(t)$ 非负。每当最小顶点改变，或上界公式发生变化，就把角度范围切开，在 $t= f$ 也切一刀。每一段上的差都可以写成'),
    "F(t)=a\\cos t+b\\sin t",
    t('For example, between $0^\\circ$ and $60^\\circ$ the vertex giving $G$ is $(x-h, y-\\tfrac{1}{2})$. The addition formulas put the shifted sine and cosine in the same form.','例如在 $0^\\circ$ 到 $60^\\circ$ 上，给出 $G$ 的顶点是 $(x-h, y-\\tfrac{1}{2})$。带偏移量的正弦和余弦用和角公式展开，也就成了上面的形式。')],
   [t('Use both endpoints, with the right weights','两个端点怎么控制中间'),
    t('Suppose a piece $[\\alpha,\\beta]$ is shorter than $180^\\circ$. Expand the sines on the right to check this identity.','设这一段 $[\\alpha,\\beta]$ 短于半圈。把右端的差角正弦展开，就能核对这个恒等式。'),
    ["F(t)\\sin(\\beta-\\alpha)","{}=F(\\alpha)\\sin(\\beta-t)+F(\\beta)\\sin(t-\\alpha)"],
    t('The left multiplier is positive and both weights on the right are nonnegative. Thus two nonnegative endpoint values settle the entire interval. This argument would fail for an arbitrary function.','左边乘的数为正，右边两个权重都非负。于是只要两个端点非负，整段就非负。任意函数可没有这种保证。')],
   [t('Now let the height vary','再放开高度'),
    t('Some endpoint inequalities follow directly. For the others the paper replaces each expression by a rigorously smaller rational expression, clears positive denominators and saves a margin $y/10000$ in the polynomial test. After scaling a height interval to $0\\le u\\le 1$, the remaining polynomial is a weighted average of seven numbers.','有些端点直接就能估计。其余端点在论文中先用有理式给出严格可靠的下界，清去正分母，再在多项式检验中留出 $y/10000$ 的余量。把一段高度缩放到 $0\\le u\\le 1$，剩下的多项式就能写成七个数的加权平均。'),
    ["w_i=\\binom6i u^i(1-u)^{6-i}","\\sum_{i=0}^6 w_i=(u+1-u)^6=1","P(u)=\\sum_{i=0}^6 b_i w_i"],
    t('$\\binom{6}{i}$ counts choices of $i$ objects out of six. Each weight is nonnegative. The 17 rows give 119 rational coefficients, all nonnegative. A zero coefficient is allowed. The saved margin gives strictness for $y\\gt 0$ in those tests. Try the small degree-two version here.','$\\binom{6}{i}$ 表示从六个物件中选 $i$ 个的方法数。每个权重都非负。17 行共 119 个有理系数，全部非负。系数允许为零，在这些检验中，只要 $y\\gt 0$，预留的余量仍保证严格不等式。可以用旁边的二次算例试一试。')]
  ],
  t('Why would one negative Bernstein coefficient leave the test undecided?','如果有一个伯恩斯坦系数为负，为什么还不能断言多项式会取负值？'),
  t('The bound only puts the value between the smallest and largest coefficients. For instance $(2u-1)^{2}$ has quadratic coefficients $1,-1, 1$ in this basis and is always nonnegative.','加权平均只保证函数值介于最小和最大系数之间。例如 $(2u-1)^{2}$ 在这组二次基下的系数是 1、$-1$、1，函数却始终非负。')
 ],
 [
  t('Where did the assumed symmetry disappear?','开头猜的对称性，是怎么被迫出现的？'),
  [
   [t('Begin with five arbitrary tiles','从任意摆法重新出发'),
    t('Give each tile its assigned ray and list the rays around the circle. Each consecutive gap is at least $72^\\circ$. The gaps go around exactly once.','给任意摆下的五块各自分配一条射线，沿圆周排好序。每两条相邻射线之间的间隔至少是 $72^\\circ$，五段又恰好绕一周。'),
    ["\\delta_1+\\delta_2+\\delta_3+\\delta_4+\\delta_5=360^\\circ","5\\times72^\\circ=360^\\circ"],
    t('Even one larger gap would break the sum. Every neighboring pair must use the full $108^\\circ$ of normal offsets.','哪怕一个间隔多一点，总和就超了。每一对邻居都必须把法线偏角的 $108^\\circ$ 全部用完。')],
   [t('Read the inequalities in reverse','把那串不等式倒着读'),
    t('For one pair, $b$ is the original minimum, $G$ is the minimum after pushing to the wall and $B$ is the angle bound. At a combined offset of $108^\\circ$ the last sum vanishes.','对一对邻居，$b$ 代表原位置的最小投影，$G$ 代表推到触壁后的最小投影，$B$ 是关于偏角的上界。当偏角之和为 $108^\\circ$，末端的两项正好相消。'),
    "0\\le b_1+b_2\\allowbreak \\le G_1+G_2\\le B_1+B_2=0",
    t('A genuine push makes the first comparison between sums strict. A positive height makes the last comparison strict by the projection lemma. Neither is possible, so the original centers were on the wall constraint and every local $y$ was zero.','只要真往外推过，$b$ 的和就严格小于 $G$ 的和。只要有一块高度为正，投影引理就让 $G$ 的和严格小于 $B$ 的和。两件事都不可能，所以原来的位置已经触壁，而且每块在局部坐标里的 $y$ 都是零。')],
   [t('Recover the actual pieces','从射线还原六边形'),
    t('At $y= 0$ we get $x= D$ and $f= 0$. Each center is on its assigned ray, and one side is perpendicular to this ray. Reflecting across that axis gives the same hexagon. The five inward sides are exactly the pentagon of step one.','由 $y= 0$ 得 $x= D$、$f= 0$。每个中心就在分给它的射线上，还有一条边与射线垂直。关于这根轴反射，六边形本身不变。五条内侧边恰好拼回第一步的五边形。'),
    "R^2=(D+h)^2+\\tfrac14",
    t('The forced arrangement reaches the wall. A smaller disk cannot contain it. Once we ignore a common rotation and the labels, there is just one arrangement.','这套被迫出现的构型确实触壁，所以更小的圆盘装不下。忽略整体旋转与编号后，构型只有一种。')]
  ],
  t('Can a sixth tile fit in the middle if the other five are rearranged?','允许把原来五块都重新摆，还能在中间塞进第六块吗？'),
  t('No. The same argument applies to every pair. Six assigned directions would require at least $6\\times 72^\\circ= 432^\\circ$ on one circle.','不能。对任意一对都能作相同的估计。六条分配射线在一周里至少需要 $6\\times 72^\\circ= 432^\\circ$。')
 ]
 ][step-1];
}
