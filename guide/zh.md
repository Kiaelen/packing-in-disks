# 一个圆盘，最小能小到什么程度？

[English guide](README.md) · [论文和精确结果](../README.md) · [Lean 证明](https://github.com/Kiaelen/packing-in-disks-lean#choose-a-project) · [证书与公开收录](../VERIFICATION.md#certificates-and-records)

十块正方形装进最小圆盘以后，还有六个位置参数可调。到了十一块，只剩一块可以上下滑。再添一块，十二块的拼法就完全固定了。为什么圆盘恰好小到极限时，里面还可能有活动余地？又怎样证明，哪怕让每个正方形各自旋转一点，也挤不出更小的圆盘？

可以先读[一至九块的证明索引](#从一块到九块)和[研究历史](#几个历史节点)。想亲手试一试，就从[四块的短证明](#四块的完整短证明)和[九块的计算](#亲手算一遍九块的候选半径)开始。也可以直接看[本次研究的结果](#这次研究证明了什么)，比较[十块](#十块)、[十一块](#十一块)和[十二块](#十二块)的证明。最后还有[正六边形](#正六边形)、[一般块数](#一般块数)和[核验入口](#怎样核验证据)。

## 一张图能证明什么

记 $R_n$ 为容纳 $n$ 个单位正方形的最小圆盘半径。每个正方形都能独立平移和转动，边界可以接触，内部不能重叠。

给出一张摆法，核对每个顶点都在圆盘内、每对正方形内部不交，就得到了**上界**。证明**下界**要排除所有更小的圆盘。证明**取等分类**要找出半径最小时的所有摆法。证明**容量**还要回答给定半径最多能放多少块。这几件事各自需要论证。

[Friedman 的表](https://erich-friedman.github.io/packing/squincir/)把正方形边长定为一。[MinMax Arena](https://minmaxarena.com/en/problems/tilted-squares-in-circle/p05-n11-v2)把圆盘半径定为一，要求尽量增大所有正方形中最短的边。设某种摆法中最短的边为 $s$，在每块中内接同方向、同中心、边长为 $s$ 的正方形，再整体放大 $1/s$ 倍，就有 $R_n\le 1/s$。反过来，把最优单位正方形装填缩小到半径一，就能达到 $s=1/R_n$。这个换算本身还推不出每块边长都必须等于 $s$，后面会说明理由。

## 从一块到九块

![一到九块的代表构型。每个圆盘各自缩放至同样大小，六块和八块的图里能看见不平行的正方形。](one-to-nine.svg)

各圆盘分别缩放。绿色标出图中相对水平边倾斜的正方形。图按坐标绘制，精确数据和排除其他构型的证明见各行链接。

| 块数 | 最小半径 | 关键一步 | 证明原文 |
| --- | --- | --- | --- |
| 1 | $1/\sqrt{2}$ | 一对对角顶点相距 $\sqrt{2}$。 | [对角线](https://github.com/vltanh/lean4-squares-in-circles/blob/d330fa3256eaf0dd6149917b71b9d5561d7ca9c0/docs/proof/04-one.md) |
| 2 | $\sqrt{5}/2$ | 两中心必须在圆心两侧，相距一。取等时拼成二乘一的矩形。 | [中心与接触](https://github.com/vltanh/lean4-squares-in-circles/blob/d330fa3256eaf0dd6149917b71b9d5561d7ca9c0/docs/proof/05-two.md) |
| 3 | $5\sqrt{17}/16$ | 证明 T 形摆法被强制确定，单独处理有一块包含圆心的情况。 | [接触多边形](https://github.com/vltanh/lean4-squares-in-circles/blob/d330fa3256eaf0dd6149917b71b9d5561d7ca9c0/docs/proof/06-three.md) |
| 4 | $\sqrt{2}$ | 四块各占至少四分之一圆周，恰好拼成二乘二方阵。 | [四分之一圆弧](https://github.com/vltanh/lean4-squares-in-circles/blob/d330fa3256eaf0dd6149917b71b9d5561d7ca9c0/docs/proof/07-four.md) |
| 5 | $\sqrt{10}/2$ | 五块若全都偏心，所需角度就会超出整周。居中一块后，另四块只能贴着它的四条边。 | [中心块](https://github.com/vltanh/lean4-squares-in-circles/blob/d330fa3256eaf0dd6149917b71b9d5561d7ca9c0/docs/proof/08-five.md) |
| 6 | $\approx 1.688543$ | 其中一块转过 $45^\circ$。对接触不等式加权，迫使相对倾角取等。 | [方程和证明](https://github.com/vltanh/lean4-squares-in-circles/blob/d330fa3256eaf0dd6149917b71b9d5561d7ca9c0/docs/proof/09-six.md) |
| 7 | $\sqrt{13}/2$ | 六个角度标记确定外围次序，中间一列三块的高度可在间距限制下变化。 | [角度标记](https://github.com/vltanh/lean4-squares-in-circles/blob/d330fa3256eaf0dd6149917b71b9d5561d7ca9c0/docs/proof/10-seven.md) |
| 8 | $\approx 1.978771$ | 固定坐标系后，五块靠边的正方形固定，其余自由度形成五参数族，另计镜像。 | [驻点方程和证明](https://github.com/vltanh/lean4-squares-in-circles/blob/d330fa3256eaf0dd6149917b71b9d5561d7ca9c0/docs/proof/11-eight.md) |
| 9 | $\sqrt{1105}/16$ | 更小圆盘里的假想装填只能有少数几种循环次序，逐一排除。 | [几何论证](https://github.com/RoySadaka/nine-squares-in-a-circle/blob/3d97d2ef4e7db7b63194371c9c8bd8015a507ea3/article/geometry.md) · [Lean 定理](https://github.com/RoySadaka/nine-squares-in-a-circle/blob/3d97d2ef4e7db7b63194371c9c8bd8015a507ea3/proof/Proof.lean#L1915-L1925) |

六块和八块的数值只作近似展示。六块的接触方程能化为 $\mathbb Q(\sqrt{2})$ 上的二次方程。八块的做法是量出最后一个角会突出圆周多少。在临界构型里，突出量及其对两个参数的一阶导数同时为零。还要靠全局论证，才能说明为什么恰好是这组方程决定最小半径。

### 几个历史节点

* **1997 至 2002 年。** 一块和两块是初等结果。[Friedman 的目录](https://erich-friedman.github.io/packing/squincir/)可以追溯到 1997 年。他在那年给出六块的摆法。2002 年 3 月，David W. Cantrell 找到八块的摆法。两种构型都等了二十多年，才有了下面的最优性证明。
* **2019 年。** [Montanher、Neumaier、Markót、Domes 与 Schichl](https://doi.org/10.1007/s10898-018-0711-5) 用区间分支定界严格包围了三块的最小半径以及可能的最优构型。[论文](https://pmc.ncbi.nlm.nih.gov/articles/PMC6394747/)给出的半径区间为 $[1.28847050800547,1.28847050800553]$。区间包含后来证明的精确值 $5\sqrt{17}/16$。
* **2023 年。** 据 [Vu-Le 的历史札记](https://github.com/vltanh/lean4-squares-in-circles/blob/d330fa3256eaf0dd6149917b71b9d5561d7ca9c0/docs/prior-work.md)，David Ellsworth 算出了 Friedman 六块构型的精确半径。到这一步，我们知道这种摆法的圆盘能缩到多小。换个倾角，甚至把各块的接触关系全部打乱，还能不能做得更好？这个问题当时仍然悬而未决。
* **2026 年 7 月。** 四块出现在 [IMSC 第六题，见第二页](https://artofproblemsolving.com/downloads/printable_post_collections/4943087#page=2)，题目把圆盘半径定为一。[Friedman](https://erich-friedman.github.io/packing/squincir/)将半径证明记在夏令营名下。[Vu-Le 的文献说明](https://github.com/vltanh/lean4-squares-in-circles/blob/d330fa3256eaf0dd6149917b71b9d5561d7ca9c0/docs/prior-work.md)还提到 Wei Zhao 的一份讨论唯一性的未发表证明。表中链接给出了可直接阅读的公开证明。
* **2026 年 9 至 10 月。** [The-Anh Vu-Le](https://vltanh.me/projects/lean4-squares-in-circles/) 用 Lean 证明了一至八块的精确半径和所有取等情形。这是[两条不同的主定理](https://github.com/vltanh/lean4-squares-in-circles/blob/d330fa3256eaf0dd6149917b71b9d5561d7ca9c0/SquaresInCircles.lean#L61-L75)。前六题在规定的对称变换下唯一，七块和八块已经出现连续的最优解族。另见[该项目的 Palomar 登记](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-02-000002&version=1)。
* **2026 年 12 月 23 日。** [Roy Sadaka 与 Astra](https://doi.org/10.5281/zenodo.25568852) 发布[九块的证明和交互讲解](https://roysadaka.github.io/nine-squares-in-a-circle/)。定理证明最小半径可达，范围见[核验说明](https://github.com/RoySadaka/nine-squares-in-a-circle/blob/3d97d2ef4e7db7b63194371c9c8bd8015a507ea3/article/verification.md)。其中的[射线计数](https://github.com/RoySadaka/nine-squares-in-a-circle/blob/3d97d2ef4e7db7b63194371c9c8bd8015a507ea3/article/rays.md)和十一块有很直接的联系。沿着圆周转一圈，数一数相邻两条内块方向之间夹了几个外块。

这些链接指向原作者的工作。本项目没有逐一重放全部前作。公开记录的日期也不足以确定优先权。

### 辅助圆的半径是怎样想到的

有用的圆往往比外面的大圆小得多。先盯住猜想中的最优摆法，试试看能不能让每块恰好分到一样长的圆弧。在[三块的 T 形构型](https://github.com/vltanh/lean4-squares-in-circles/blob/d330fa3256eaf0dd6149917b71b9d5561d7ca9c0/docs/proof/06-three.md)里，水平接缝在圆心上方 $3/16$ 处。若上面一块要分到 $120^\circ$，这条弦到圆心的距离就该是 $u\cos 60^\circ$。令它等于 $3/16$，便得到辅助圆半径 $u=3/8$。剩下的弧由左右两块平分。这样找到了一个值得试的圆，接下来要证明**换成别的摆法**，每一块也得占够这么多。

![左图的 T 形把辅助圆三等分，中图的二乘二方阵把辅助圆四等分。右图中从 P 到 Q 的橙色弧恰为四分之一圆，绿色是这块正方形多占的一小段。](quarter-arcs.svg)

### 四块的完整短证明

下面用坐标重述[四分之一圆弧的论证](https://github.com/vltanh/lean4-squares-in-circles/blob/d330fa3256eaf0dd6149917b71b9d5561d7ca9c0/docs/proof/07-four.md)。设四块正方形装进了以 $O$ 为圆心、半径不超过 $\sqrt{2}$ 的圆盘。画一个半径为 $1/2$ 的同心圆。只要能说明每块至少占去四分之一圆周，而且只有一个顶点落在 $O$ 时才能恰好占这么多，就能确定整个摆法。

任取一块，以 $O$ 为原点，沿这块的边取坐标轴。适当调换坐标轴和正方向，可以让中心 $(a,b)$ 满足 $a\ge b\ge0$。最远顶点给出 $(a+1/2)^2+(b+1/2)^2\le 2$。由柯西不等式得 $a+b\le1$，且只有 $a=b=1/2$ 才能取等。

* **若 $a\le1/2$**，这块包含第一象限的整段圆弧。若 $b<1/2$，还会多包含从 $(1/2,0)$ 往下的一小段。要恰好占四分之一，只能有 $a=b=1/2$。
* **若 $a>1/2$**，令 $p=a-1/2$ 和 $q=1/2-b$，则 $q>p>0$。小圆上的点只要满足 $x\ge p$ 和 $y\ge-q$ 就在正方形内。由最远顶点的限制可得 $2p\le\sqrt{7}-2<1/\sqrt{2}$，于是 $s=\sqrt{1/4-p^2}>p$。如右图所示，将 $P=(p,s)$ 绕原点顺时针转过直角就得到 $Q=(s,-p)$。这段短弧上始终有 $x\ge p$ 和 $y\ge-p$。到了 $Q$，正方形的两个限制都还有余量，所以还能走完图中绿色的那一小段。

两块内部不交，边又是直线段，在小圆上至多共享有限个点。四个直角已经用完整周，谁也不能多占。四块因而必须各有一个顶点落在 $O$，四个直角刚好拼成二乘二方阵。它的最远顶点离 $O$ 恰为 $\sqrt{2}$。最小半径和旋转、重编号意义下的唯一性就一起证完了。到了[十块](#十块)，还会用到同一个想法，只是这次要先找出哪两块可以例外，再让另外八块平分圆周。

### 亲手算一遍九块的候选半径

从下到上分别排三块、四块、两块，每排水平居中。中排的中心高度为 $h$，另两排分别是 $h-1$ 和 $h+1$。**无论 $h$ 取多少**，中排的右上角和底排的右下角都得在圆盘里。它们到圆心的距离平方分别为

$$
A(h)=4+(h+1/2)^2,\qquad B(h)=9/4+(3/2-h)^2.
$$

两式之差为 $A-B=4h-1/4$。让两角一样远，得到 $h=1/16$。为什么把中排抬高这么一点就最好？在这个高度，两式的斜率分别为 $9/8$ 和 $-23/8$。把第一式乘 23，第二式乘 9，两项的一阶变化恰好抵消。加权平均后配方就有

$$
\max\{A(h),B(h)\}\ge\frac{23A(h)+9B(h)}{32}
=\frac{1105}{256}+\left(h-\frac1{16}\right)^2.
$$

当 $h=1/16$ 时，选出的两个角也恰好是各自那排的最远顶点。顶排只需要 $1+(25/16)^2=881/256$。因此保持这三排的相对位置，只上下平移，能做到的最好半径就是 $\sqrt{1105}/16$。加权平均证明到这里为止。要排除九块各自移动和旋转以后摆得更紧，还要靠[全局证明](https://github.com/RoySadaka/nine-squares-in-a-circle/blob/3d97d2ef4e7db7b63194371c9c8bd8015a507ea3/article/endings.md)。

## 这次研究证明了什么

十块和十二块的构造由 Friedman 在 1997 年记录，十一块的构造由 Milan Kovacic 在 2006 年发现，见[原始目录](https://erich-friedman.github.io/packing/squincir/)。本项目研究的是**匹配构造的全局下界，以及达到这个下界时所有可能的摆法**。公开顺序是 [2026 年 12 月 27 日的十二块](https://github.com/Kiaelen/packing-in-disks/releases/tag/twelve-squares-v1.0.0)和 [12 月 28 日的十块、十一块](https://github.com/Kiaelen/packing-in-disks/releases/tag/disk-squares-2026-12-28)。修订后的十一块论文区分了原来的计算机辅助证明和另一套完整的 Lean 证明。

| 块数 | 最小半径 | 固定坐标系以后还能怎样动 | 容量 |
| --- | --- | --- | --- |
| [10](../ten-squares/paper/main.pdf) | $3/\sqrt{2}$ | 六个受约束的实参数 | 最小半径处恰为 10 |
| [11](../eleven-squares/papers/eleven/main.pdf) | $2.21386684613328644884\ldots$ | 一个闭区间里的高度，不同高度给出不同构型 | 恰在 $R_{11}\le r<\sqrt{5}$ 时为 11 |
| [12](../twelve-squares/paper/main.pdf) | $\sqrt{5}$ | 除整体旋转和重编号外，只有十字形 | 最小半径处恰为 12 |

三题也都解决了允许边长不同的单位圆盘问题。达到最优时每块边长都等于 $1/R_n$，构型就是上表中取等构型的缩放。十一块还给出了定量稳定性估计。

![左图的八段圆弧正好占满整周。中图的三条射线把八个外块中心分成二、三、三组。右图的橙色圆周位于十字形覆盖的绿色虚线圆周之内。](three-arguments.svg)

### 共同的几何工具

把坐标轴转到和某块正方形的边平行，在这组坐标里记它的中心为 $(a,b)$。最远顶点直接给出精确的圆盘约束

$$
(|a|+1/2)^2+(|b|+1/2)^2\le r^2.
$$

估计**一块**时，这一步消掉了整体方向。研究**两块**是否重叠时，分别往两块的四个边方向投影。只要有一个方向上的两个投影区间内部不交，两个正方形的内部就不交，反过来也成立。这是分离轴判据。区间端点可以重合。选择方法时，关键是决定何时必须保留相对角度。

记 $A_u(Q)$ 为正方形 $Q$ 在半径 $u$ 的同心圆上占据的弧所对应的弧度。每条直边与正半径的圆至多交于两点，边界接触不占角度。因此 $\sum_i A_u(Q_i)\le 2\pi$。用非负权重把多个圆周上的不等式加起来，再利用每种类型的正方形数量都是整数，就能排除许多组合。相关前作有 [Vu-Le 的圆弧论证](https://github.com/vltanh/lean4-squares-in-circles/blob/d330fa3256eaf0dd6149917b71b9d5561d7ca9c0/docs/proof/03-tools.md)和 [ShaneZhang 对 68 块使用的加权环带](https://github.com/chromoany/r68-square-packing/blob/1fed59015ca9c74ce8b61a34990677d008fcac74/README.en.md)。

比如，单靠上面的顶点公式就能很快解决两块。写 $d=\sqrt{a^2+b^2}$，则 $r^2\ge d^2+|a|+|b|+1/2\ge d^2+d+1/2$。每块都含有半径 $1/2$ 的开圆盘，两个中心至少相距一。因此至少有一个中心离圆心不小于 $1/2$，代入便有 $r^2\ge5/4$。第一张图里的矩形正好达到这个界。

### 从单块到两块

可以用一个统一的办法理解这些证明。把所有可能的姿态划分成若干类 $C_j$，记第 $j$ 类的块数为 $N_j$。取若干个非负有限测度 $\mu_i$，要求每条线段的测度为零。只要对各类证明可靠的下界 $a_{ij}\le\inf_{Q\in C_j}\mu_i(Q)$，从内部互不重叠就能推出

$$
\sum_j a_{ij}N_j\le\mu_i(\mathbb R^2),\qquad
\sum_j N_j=n,\qquad N_j\in\mathbb Z_{\ge0}.
$$

如果两个不同的类不能共存，对应块数就不能同时为正。如果同一类中的任意两块都会重叠，这一类至多放一块。还有一种更隐蔽的困难。每一对单独看都可以摆出来，但同一块在两对里可能必须占据两个不同的位置。沿一整圈追踪同一组变量，就能保留这种约束。十块说明整数计数能走多远，十一块说明共享的几何信息为什么重要。这是一种理解证明的框架，尚不能靠一个程序解决任意 $n$。

### 十块

[论文](../ten-squares/paper/main.pdf) · [Lean 题面](https://github.com/Kiaelen/packing-in-disks-lean/blob/023ff11e537d44df9e47e0c500cb7f7f792ffcdf/ten/Challenge.lean) · [证明导图](https://github.com/Kiaelen/packing-in-disks-lean/blob/023ff11e537d44df9e47e0c500cb7f7f792ffcdf/ten/README.md) · [中文复核记录](../ten-squares/VERIFICATION.md) · [英文版](ten-evidence.md)

**为什么选这个测试圆？** 在候选构型中，直线 $y=1/2$ 分开了横轴上的一块和角上的一块。希望正右方那段圆弧恰好张开 $45^\circ$，上端点就应处于极角 $\pi/8$。它的纵坐标是 $1/2$，于是半径自然取为

$$
u=\frac{1}{2\sin(\pi/8)}=\sqrt{1+1/\sqrt{2}}.
$$

[Vu-Le 的十块札记](https://github.com/vltanh/lean4-squares-in-circles/blob/9885fcbfa8b006a29f27f4af3bc70c8cb4d23a60/research/ten/CENTER_RADIUS_REDUCTION.md)已经用了这个圆。他也给出了[预先固定四角时的分类](https://github.com/vltanh/lean4-squares-in-circles/blob/9885fcbfa8b006a29f27f4af3bc70c8cb4d23a60/research/ten/ANCHORED_EQUALITY_CLASSIFICATION.md)。本题的难点是怎样从任意摆法推出四角必定出现。

令 $I$ 为中心到圆心距离严格小于一的块数。其中另外满足 $\max(|a|,|b|)<0.80657$ 的称为窄块，数量记作 $K$。当半径不超过 $3/\sqrt{2}$ 时，Lean 证明里的两个估计是

$$
n-K\le8,\qquad 67000n+66300I+21600K\le999999.
$$

第一个估计来自每个非窄块至少占 $45^\circ$ 的圆弧。第二个来自 [Lean 中的十一圆加权估计](https://github.com/Kiaelen/packing-in-disks-lean/blob/023ff11e537d44df9e47e0c500cb7f7f792ffcdf/ten/AutoCert.lean#L347)。取 $n=10$，第一个估计迫使 $K\ge2$。如果 $K\ge3$ 且 $I\ge4$，取三个窄块、第四个内块和其余六块分别估计，就有下表。两套证明使用了不同的已验证下界。

| 算法 | 至少需要 | 总预算 |
| --- | --- | --- |
| [Lean](https://github.com/Kiaelen/packing-in-disks-lean/blob/023ff11e537d44df9e47e0c500cb7f7f792ffcdf/ten/AutoCert.lean#L877) | $3(154900)+133300+6(67000)=1000000$ | $999999$ |
| [论文第三节](../ten-squares/checks/measure.py) | $3(155200)+133300+6(67000)=1000900$ | $999999$ |

因为每项都是严格核实过的界，超出一就够了。再用 $K\le I$，只剩两种情况。

* $K=2$ 时，八段圆弧正好占满整周，如左图所示。逐段取等迫使四角出现，其余各块也被迫与它们平行。
* $I=K=3$ 时，必须记住圆周次序。对两个内块方向之间正、反两条路径分别估计，就能证明它们需要的角度无法同时塞进一周。[Lean 的这一步](https://github.com/Kiaelen/packing-in-disks-lean/blob/023ff11e537d44df9e47e0c500cb7f7f792ffcdf/ten/THREE.md)用角度标记和经核验的覆盖来排除各分支。[论文程序](ten-evidence.md)划分有限情形的方式不同。

角块有顶点在 $(3/2,3/2)$，半径不能再小。剩下的自由度可以直接算。横轴上的中心 $(t,0)$ 由最远顶点约束得到 $|t|\le L=(\sqrt{17}-1)/2$。上、下两块离圆心的距离分别可取 $[1,L]$ 中任意值。中排四个横坐标在 $[-L,L]$ 中依次排列，相邻差至少为一。所有这样的选择都可行。若改放 $n=11$ 块，两条不等式合起来至少需要 $1{,}000{,}700$ 的预算，于是半径 $R_{10}$ 下的容量也确定了。

### 十一块

[论文](../eleven-squares/papers/eleven/main.pdf) · [精确模型](https://github.com/Kiaelen/packing-in-disks-lean/blob/c7582e67144fba5b44701ab2a544cbd68bf09f8c/eleven/ElevenModel.lean) · [十条 Lean 题面](https://github.com/Kiaelen/packing-in-disks-lean/blob/c7582e67144fba5b44701ab2a544cbd68bf09f8c/eleven/Challenge.lean) · [论文和 Lean 的对照](../eleven-squares/comparison/README.md)

要求所有块平行时，[平行装填论文](../eleven-squares/papers/parallel/main.pdf)给出的最小半径约为 $2.2156494$。允许倾斜就能进一步缩小。[Vu-Le 的十月札记](https://github.com/vltanh/lean4-squares-in-circles/blob/e418e326b5c14bc17d913d120d3cb4bb80acd449/research/eleven/HANDOFF.md)已给出接触方程的根、滑动构型族和局部结论，也明确指出一般情形的下界尚未完成。本文起步时使用了 [Yanis Gomes 的坐标](https://github.com/Darkstorme697/PackingArena-Verify/blob/5b9f3a58bb93c87f344bbee1ffcfce59f6cd5ced/data/records/squincir/11.json)，许可为 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。

**先看局部。** 固定第七块的方向。[形式化模型](https://github.com/Kiaelen/packing-in-disks-lean/blob/c7582e67144fba5b44701ab2a544cbd68bf09f8c/eleven/ElevenModel.lean)在一个有理盒内隔离出 26 个方程的唯一解，最后一个坐标就是 $R_{11}$。24 个接触条件和两个方向归一化条件固定了刚性部分。第七块的横坐标固定，纵坐标可从约 $-0.39753$ 滑到约 $-0.31932$，两个端点也可行。即使允许整体旋转、镜像和重编号，不同高度仍不等价。

**再看全局。** 为什么任何可能更好的摆法都得靠近这个模型？在相关半径范围内，先证明恰有三个中心在单位圆内部。向它们各画一条从圆心出发的射线。沿圆周数相邻射线之间的外块中心，忽略对称性后只剩 $(2,2,4)$ 和 $(2,3,3)$。中图展示的是后者。这三个整数记住了单块测度求和时丢掉的次序信息。

* 在 [(2,2,4)](https://github.com/Kiaelen/packing-in-disks-lean/blob/c7582e67144fba5b44701ab2a544cbd68bf09f8c/eleven/Proof224.md) 中，两条路径共用四块正方形。分别把每条路径优化到最好，可能会让这四块出现在互不相容的位置。要求两边使用同一组位置再比较，就能排除这个分支。
* 在 [(2,3,3)](https://github.com/Kiaelen/packing-in-disks-lean/blob/c7582e67144fba5b44701ab2a544cbd68bf09f8c/eleven/Proof233.md) 中，横向坐标和角间隔的界给出有限覆盖，最后把可行区域压到接触模型附近。论文使用 [31 个窗口的搜索](../eleven-squares/233-supplement/README.md)，随后还要在窗口内部作几何论证。搜索结束时没有剩余盒，只能说明窗口外已被排除。Lean 采用了另一套细分。

**圆盘稍微放大以后呢？** 令 $\Delta=(r^2-R_{11}^2)/(2R_{11})$。在 $R_{11}\le r\le2.21386685$ 内，[把形式化定理换到论文坐标](../eleven-squares/papers/eleven/formal.tex)可得 31 个受约束的坐标和角度误差分别不超过 $201\Delta$，自由高度超出合法区间的距离不超过 $402\Delta$。半径取等时，受约束的误差全归零，自由高度仍保留一整个区间。

### 十二块

[论文](../twelve-squares/paper/main.pdf) · [Lean 题面](https://github.com/Kiaelen/packing-in-disks-lean/blob/c7582e67144fba5b44701ab2a544cbd68bf09f8c/Challenge.lean) · [证明路线](https://github.com/Kiaelen/packing-in-disks-lean/blob/main/TwelvePort/README.md)

四乘四方阵去掉四角，最远顶点的两个坐标绝对值是二和一，所以十字形能放进半径 $\sqrt{5}$ 的圆盘。为了证明它是唯一可能的摆法，用到两种不同的测度。

1. 这里把中心距离**不超过**一的算作内块，边界约定和十块不同。第一组圆弧加权不等式迫使内块至少有四个。
2. 把圆弧和圆盘面积组合成非负测度 $G$。虽然面积系数有正有负，但叠加后的密度非负。内块至少占用 $\alpha$，外块至少占用 $\beta$，且 $\alpha>\beta$。在各块自己的坐标系里，中心坐标绝对值分别只有 $(1/2,1/2)$ 和 $(3/2,1/2)$ 才能取等，允许交换坐标轴。

为什么总预算恰为 $4\alpha+8\beta$？十字形完整覆盖半径 $\sqrt{2}$ 的圆盘。这个圆盘里的点两个坐标绝对值都不超过二，至少一个不超过一。第二组测度的支撑最远只到半径 $1.32$，也就是右图绿色虚线圆以内的橙色圆周。整个支撑都在十字形中。

记内块数为 $k\ge4$，就有

$$
4\alpha+8\beta\ \ge\ \sum_i G(Q_i)
\ \ge\ k\alpha+(12-k)\beta
=4\alpha+8\beta+(k-4)(\alpha-\beta).
$$

每一步都必须取等，故 $k=4$，而且每块都要单独达到最低分。四个内块围圆心拼成二乘二方阵，每个边中点恰好容许两个外块位置，八个位置全部用上。若还能放十三块，随便删去哪一块都必须恰好剩四个内块。删内块和删外块显然不可能同时满足这一点。

### 既然能滑动，为什么还是不能放大

三个分类结论有一个共同的几何后果。假设单位圆盘中的最优摆法里，某块的边长严格大于最优的最短边。整体放大后，在这块里面放一个同方向的单位正方形。其他内接正方形保持不动时，这一块可以沿**平面上任意方向平移一小段**。

固定它的方向。每种分类中它能扮演的角色有限，每个角色在标准构型中的方向也固定。因此能把它的方向对齐的整体旋转和镜像只有有限种。对每种选择，它的中心都只能在一个点或一条线段上。有限个点和线段不可能覆盖一个开圆盘，矛盾。[十一块的形式化证明](https://github.com/Kiaelen/packing-in-disks-lean/blob/c7582e67144fba5b44701ab2a544cbd68bf09f8c/eleven/VariableSides.md)采用了具体的横向位移，再用局部刚性得到同样结论。

### 正六边形

[四块论文](../four-hexagons/paper/main.pdf) · [五块论文](../five-hexagons/paper/main.pdf) · [六条 Lean 题面](https://github.com/Kiaelen/packing-in-disks-lean/blob/c7582e67144fba5b44701ab2a544cbd68bf09f8c/hexagons/Challenge.lean)

Maurizio Morandi 的[两种构造](https://erich-friedman.github.io/packing/hexincir/)都记录于 2026 年 3 月。证明为每块选一个方向，再往分离直线的法向量上投影，得到方向之间的间隔下界。四块的下界是 $90^\circ$，五块是 $72^\circ$。把下界加起来已经是整周，所以每个间隔都必须取等。四块时形成两对相对的六边形，五块时五个**中心**组成正五边形。两题的拼块都是正六边形。[五块的计算](../five-hexagons/checks/check_five.py)用到十七份多项式证书。两题都证明了旋转和重编号意义下的唯一性，以及最优半径处的精确容量。

## 一般块数

块数大时，可以把问题从精确的接触图换成边界附近浪费了多少面积。记 $M(r)$ 为容量，空隙面积就是从圆盘面积中减去所有正方形的面积。

$$
W(r)=\pi r^2-M(r).
$$

[网格论文](../eleven-squares/papers/grid/main.pdf)和 [Lean 网格定理](https://github.com/Kiaelen/packing-in-disks-lean/blob/c7582e67144fba5b44701ab2a544cbd68bf09f8c/dyadic/README.md)给出有限规模的界。[渐近研究草稿](../general-n-asymptotics/README.md)研究 $W(r)$ 随半径增长的规律，也研究增加朝向的作用，见[中文小结](../general-n-asymptotics/SUMMARY-zh.md)。自由旋转时的精确首项系数尚未确定。早期札记另见[偏心弦](../general-n-probes/01-waste.md)和[分排装填](../general-n-probes/02-rows.md)。

**早期札记勘误。** 重新运行[分排脚本](../general-n-probes/probe.py)，在 $R=160$ 时得到 $I(R)/R=1.032867$，保留三位小数应为 $1.033$。原表写作 $1.032$。[英文表](rows.md#sample-calculations)采用复算值。块数和论证均不受影响。

## 怎样核验证据

* 十块的[前作检索](../ten-squares/PRIOR.md)和[复核记录](../ten-squares/VERIFICATION.md)对应最早的计算机辅助版。[后来的 Lean 版本](https://github.com/Kiaelen/packing-in-disks-lean/releases/tag/ten-squares-lean-v1.0.0)已经包括下界和分类。
* [十一块复现说明](../eleven-squares/README.md#reproduction-guide)解释怎样重跑两大分支。[形式化对照](../eleven-squares/comparison/README.md)解释坐标转换和两套证明的范围。
* [核验记录](../VERIFICATION.md#certificates-and-records)把机器核验、签名证书、题库收录和公开审稿分开列出。[文献说明](../PRIOR-WORK.md)交代了检索限制。

[Kiaelen](https://github.com/Kiaelen) 发起并维护这个项目。OpenAI Codex agents 完成数学论证、实现和文稿，Gemini agents 参与研究、部分文稿、核验和证明工程。各篇论文分别说明贡献。项目不主张优先权或已经通过人类同行评审。
