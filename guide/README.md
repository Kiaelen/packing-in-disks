# How small a disk can hold the squares?

[中文导读](zh.md) · [Papers and results](../README.md) · [Lean projects](https://github.com/Kiaelen/packing-in-disks-lean#choose-a-project) · [Certificates and public records](../VERIFICATION.md#certificates-and-records)

In a smallest disk for ten squares, four tiles are fixed once we choose a frame. The other six can slide. With eleven squares one height remains free. Add a twelfth and the arrangement becomes rigid. Why does the amount of freedom change so sharply?

Start with the [proofs for one through nine](#one-through-nine) and [their history](#how-the-record-developed). To see how the method works, try the [four-square proof](#a-complete-proof-for-four-squares) and the [nine-square calculation](#a-short-calculation-for-nine-squares). Then compare [our results](#what-the-present-project-proves) for [ten](#ten-squares), [eleven](#eleven-squares) and [twelve](#twelve-squares). The last sections cover [regular hexagons](#regular-hexagons), [large numbers of squares](#what-changes-for-large-n) and [how to check the evidence](#reading-the-evidence).

## What counts as a solution?

Let $R_n$ be the least radius of a closed disk containing $n$ closed squares of side one. Each square chooses its own center and orientation. Boundaries can meet. Interiors must be disjoint.

A picture gives an **upper bound** once we check the vertices and all pairs. A **lower bound** must cover every possible choice of centers and angles. A **classification** describes all packings at the minimum, including any continuous motion left over. A **capacity** theorem asks how many pieces fit at a specified radius. Each question needs its own argument.

There is a useful way to read the historical tables. [Friedman](https://erich-friedman.github.io/packing/squincir/) fixes the side at one. [MinMax Arena](https://minmaxarena.com/en/problems/tilted-squares-in-circle/p05-n11-v2) fixes the radius at one and asks how large the shortest side can be. If its value is $s$, inscribe a concentric square of side $s$ in each tile and scale by $1/s$. This gives $R_n\le 1/s$. Conversely, shrinking an optimal unit-square packing by $1/R_n$ attains $s=1/R_n$. Proving that **every** side is equal at an optimum requires more work. A longer side could conceivably fit in spare space.

## One through nine

![Representatives for one through nine squares, with the disk drawn at a common size. The sixth and eighth layouts include tilted tiles.](one-to-nine.svg)

The disks are rescaled separately. Green distinguishes the tilted squares in the displayed frames. These are coordinate drawings. Follow each proof link for the exact data and the treatment of all other placements.

| Count | Minimum radius | What the proof explains | Read the proof |
| --- | --- | --- | --- |
| 1 | $1/\sqrt{2}$ | An opposite pair of vertices already has distance $\sqrt{2}$. | [Diagonal](https://github.com/vltanh/lean4-squares-in-circles/blob/d330fa3256eaf0dd6149917b71b9d5561d7ca9c0/docs/proof/04-one.md) |
| 2 | $\sqrt{5}/2$ | The centers must be opposite at distance one. Equality gives a two-by-one rectangle. | [Centers and contact](https://github.com/vltanh/lean4-squares-in-circles/blob/d330fa3256eaf0dd6149917b71b9d5561d7ca9c0/docs/proof/05-two.md) |
| 3 | $5\sqrt{17}/16$ | The T is forced. A tile containing the disk center needs a separate argument. | [Contact polygon](https://github.com/vltanh/lean4-squares-in-circles/blob/d330fa3256eaf0dd6149917b71b9d5561d7ca9c0/docs/proof/06-three.md) |
| 4 | $\sqrt{2}$ | Four quarter-circle bounds leave precisely the two-by-two block. | [Quarter circles](https://github.com/vltanh/lean4-squares-in-circles/blob/d330fa3256eaf0dd6149917b71b9d5561d7ca9c0/docs/proof/07-four.md) |
| 5 | $\sqrt{10}/2$ | Five off-center tiles would use too much angle. A central tile forces four side neighbors. | [Central tile](https://github.com/vltanh/lean4-squares-in-circles/blob/d330fa3256eaf0dd6149917b71b9d5561d7ca9c0/docs/proof/08-five.md) |
| 6 | $\approx 1.688543$ | One tile turns through $45^\circ$. Weighted contact inequalities force the tilt. | [Six-square equations and proof](https://github.com/vltanh/lean4-squares-in-circles/blob/d330fa3256eaf0dd6149917b71b9d5561d7ca9c0/docs/proof/09-six.md) |
| 7 | $\sqrt{13}/2$ | Six angular markers force the outer order. Three middle heights may vary subject to spacing. | [Markers](https://github.com/vltanh/lean4-squares-in-circles/blob/d330fa3256eaf0dd6149917b71b9d5561d7ca9c0/docs/proof/10-seven.md) |
| 8 | $\approx 1.978771$ | Five boundary squares are fixed in a chosen frame. The others give five parameters and the reflected family. | [Stationary system and proof](https://github.com/vltanh/lean4-squares-in-circles/blob/d330fa3256eaf0dd6149917b71b9d5561d7ca9c0/docs/proof/11-eight.md) |
| 9 | $\sqrt{1105}/16$ | A packing with a smaller radius would have one of a short list of cyclic orders. All are excluded. | [Geometric argument](https://github.com/RoySadaka/nine-squares-in-a-circle/blob/3d97d2ef4e7db7b63194371c9c8bd8015a507ea3/article/geometry.md) · [Lean theorem](https://github.com/RoySadaka/nine-squares-in-a-circle/blob/3d97d2ef4e7db7b63194371c9c8bd8015a507ea3/proof/Proof.lean#L1915-L1925) |

The decimals for six and eight are rounded. The linked chapters give exact definitions. For six, a contact equation reduces to a quadratic over $\mathbb Q(\sqrt{2})$. For eight, an excess function measures how far the last corner would project beyond the circle. Its value and two first derivatives vanish at the critical configuration. The global argument explains why this particular system determines the optimum.

### How the record developed

* **1997–2002.** One and two squares are elementary cases. [Friedman’s catalogue](https://erich-friedman.github.io/packing/squincir/) goes back to 1997. His six-square layout dates to that year. David W. Cantrell found the arrangement for eight in March 2002. Both configurations waited more than two decades for the proofs below.
* **2019.** [Montanher, Neumaier, Markót, Domes and Schichl](https://doi.org/10.1007/s10898-018-0711-5) used interval branch and bound to enclose the three-square minimum and the possible optimizers. Their [paper](https://pmc.ncbi.nlm.nih.gov/articles/PMC6394747/) gives the interval $[1.28847050800547,1.28847050800553]$, which contains the later exact value $5\sqrt{17}/16$.
* **2023.** According to [Vu-Le’s historical notes](https://github.com/vltanh/lean4-squares-in-circles/blob/d330fa3256eaf0dd6149917b71b9d5561d7ca9c0/docs/prior-work.md), David Ellsworth calculated the exact radius of Friedman’s six-square arrangement. The calculation tells us how small a disk works for those particular positions. It leaves open whether changing the tilt or even the whole contact pattern can improve the radius.
* **July 2026.** Four squares appeared as [IMSC problem 6, page 2](https://artofproblemsolving.com/downloads/printable_post_collections/4943087#page=2) in the unit-disk normalization. [Friedman](https://erich-friedman.github.io/packing/squincir/) credits the camp for the radius. [Vu-Le's account](https://github.com/vltanh/lean4-squares-in-circles/blob/d330fa3256eaf0dd6149917b71b9d5561d7ca9c0/docs/prior-work.md) records a separate unpublished argument by Wei Zhao including uniqueness. The public four-square proof is linked in the table.
* **September and October 2026.** [The-Anh Vu-Le](https://vltanh.me/projects/lean4-squares-in-circles/) gave Lean proofs of the radii and equality cases through eight. The [two main theorems](https://github.com/vltanh/lean4-squares-in-circles/blob/d330fa3256eaf0dd6149917b71b9d5561d7ca9c0/SquaresInCircles.lean#L61-L75) distinguish these conclusions. The first six optima are rigid up to the specified symmetries. The seventh and eighth already have continuous families. See also the [Palomar entry for that project](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-02-000002&version=1).
* **23 December 2026.** [Roy Sadaka and Astra](https://doi.org/10.5281/zenodo.25568852) published the [nine-square proof](https://roysadaka.github.io/nine-squares-in-a-circle/). Their theorem establishes an attained minimum. Their [verification guide](https://github.com/RoySadaka/nine-squares-in-a-circle/blob/3d97d2ef4e7db7b63194371c9c8bd8015a507ea3/article/verification.md) explains its scope. The [ray argument](https://github.com/RoySadaka/nine-squares-in-a-circle/blob/3d97d2ef4e7db7b63194371c9c8bd8015a507ea3/article/rays.md) illustrates a step that becomes important again for eleven squares, counting exterior centers between successive interior directions.

These are links to the authors' work. The present project does not claim to have replayed every earlier proof. The dates describe public records and do not settle priority.

### How to choose a test circle

The useful circle is often much smaller than the disk. Look for a radius at which the proposed layout shares a full turn equally. In the [three-square T](https://github.com/vltanh/lean4-squares-in-circles/blob/d330fa3256eaf0dd6149917b71b9d5561d7ca9c0/docs/proof/06-three.md), the horizontal seam is $3/16$ above the center. To give the top tile a $120^\circ$ arc, the seam must be a chord at distance $u\cos 60^\circ$ from the center. This gives $u=3/8$. Reflection splits the remaining arc equally. This calculation finds a promising circle. The hard part is bounding what a tile can occupy in **other** layouts.

![At left, the T divides a circle into thirds. In the middle, the two-by-two square divides a circle into quarters. At right, the orange quarter-circle from P to Q continues inside the tile along the green arc.](quarter-arcs.svg)

### A complete proof for four squares

Here is a coordinate version of the [quarter-circle argument](https://github.com/vltanh/lean4-squares-in-circles/blob/d330fa3256eaf0dd6149917b71b9d5561d7ca9c0/docs/proof/07-four.md). Assume four squares fit in a disk of radius at most $\sqrt{2}$ with center $O$. Draw the circle of radius $1/2$ about $O$. We will show that each tile covers at least a quarter of this circle, with equality only when $O$ is a vertex.

For one tile, put the origin at $O$, choose axes along its sides and arrange the signs and order so that its center is $(a,b)$ with $a\ge b\ge0$. Its farthest vertex gives $(a+1/2)^2+(b+1/2)^2\le 2$. By Cauchy–Schwarz, $a+b\le1$, with equality only at $a=b=1/2$.

* **If $a\le1/2$**, the tile contains the first-quadrant arc. If $b<1/2$, it also contains a short arc just below $(1/2,0)$. Equality therefore requires $a=b=1/2$.
* **If $a>1/2$**, put $p=a-1/2$ and $q=1/2-b$. Then $q>p>0$. On the small circle the only restrictions are $x\ge p$ and $y\ge-q$. The vertex bound gives $2p\le\sqrt{7}-2<1/\sqrt{2}$, so $s=\sqrt{1/4-p^2}>p$. The points $P=(p,s)$ and $Q=(s,-p)$ are a quarter turn apart. The short arc from $P$ to $Q$ stays in $x\ge p$ and $y\ge-p$. Both tile restrictions are strict at $Q$, so the tile covers a little more than a quarter.

Two tiles can share only finitely many points of the circle, since their interiors are disjoint and their edges are straight. Four quarters use up the circle. Every tile must therefore have a vertex at $O$, and the four right angles fit together into a two-by-two block. Its farthest corners have distance $\sqrt{2}$ from $O$. This proves the minimum and uniqueness up to rotation and relabelling. At [ten squares](#ten-squares), the same idea returns with eight arcs and two exceptionally placed tiles.

### A short calculation for nine squares

Take rows of three, four and two unit squares from bottom to top, centered horizontally. Let the middle row have centers at height $h$, with the other rows at $h-1$ and $h+1$. For **every** $h$, the disk must contain the upper right corner of the middle row and the lower right corner of the bottom row. Their squared distances from the origin are

$$
A(h)=4+(h+1/2)^2,\qquad B(h)=9/4+(3/2-h)^2.
$$

The difference $A-B=4h-1/4$ suggests balancing them at $h=1/16$. Why is this the best vertical shift? At that height the slopes are $9/8$ and $-23/8$. Weight the first by 23 and the second by 9 to cancel the linear terms. Completing the square gives

$$
\max\{A(h),B(h)\}\ge\frac{23A(h)+9B(h)}{32}
=\frac{1105}{256}+\left(h-\frac1{16}\right)^2.
$$

At $h=1/16$ both chosen corners are farthest in their rows. The top row needs only $1+(25/16)^2=881/256$. Thus $\sqrt{1105}/16$ is best among these vertical translates. The weighted average proves exactly that restricted claim. Ruling out all better packings with nine independently rotating squares requires the [global proof](https://github.com/RoySadaka/nine-squares-in-a-circle/blob/3d97d2ef4e7db7b63194371c9c8bd8015a507ea3/article/endings.md).

## What the present project proves

The dates on the [earlier arrangements](https://erich-friedman.github.io/packing/squincir/) are important. Friedman recorded the ten- and twelve-square constructions in 1997. Milan Kovacic found the eleven-square arrangement in 2006. The results here concern **global lower bounds and what equality forces**. The project released [twelve squares on 27 December](https://github.com/Kiaelen/packing-in-disks/releases/tag/twelve-squares-v1.0.0) and [ten and eleven on 28 December 2026](https://github.com/Kiaelen/packing-in-disks/releases/tag/disk-squares-2026-12-28). The revised eleven-square paper separates the computational proof from a second proof in Lean.

| Case | Minimum | Motion after fixing the frame | Capacity |
| --- | --- | --- | --- |
| [10](../ten-squares/paper/main.pdf) | $3/\sqrt{2}$ | Six constrained scalar parameters | 10 at the minimum |
| [11](../eleven-squares/papers/eleven/main.pdf) | $2.21386684613328644884\ldots$ | A closed interval of inequivalent heights | 11 exactly for $R_{11}\le r<\sqrt{5}$ |
| [12](../twelve-squares/paper/main.pdf) | $\sqrt{5}$ | Unique cross up to rotation and relabelling | 12 at the minimum |

All three also settle the unit-disk problem with variable side lengths. Each optimal tile has side $1/R_n$, and the configurations are the scaled equality families. Eleven squares additionally have a quantitative stability theorem.

![At ten, eight arcs exhaust a circle. At eleven, three rays separate the other eight centers into groups of two, three and three. At twelve, the solid orange circle lies inside the dashed green circle covered by the cross.](three-arguments.svg)

### The common geometry

Use the square's own axes and call the center coordinates relative to the disk center $(a,b)$. The farthest corner gives exactly

$$
(|a|+1/2)^2+(|b|+1/2)^2\le r^2.
$$

This removes the absolute direction from a **one-square** estimate. For a **pair**, project onto the two side directions of each square. Disjoint interiors are equivalent to the existence of one of those axes on which the projection intervals have disjoint interiors. Equality in the projection test allows contact. The crucial choice is when to keep the relative angles.

For a circle of radius $u$, let $A_u(Q)$ be the angle, in radians, occupied by square $Q$. A straight edge intersects a circle of positive radius in at most two points. Touching boundaries cost no angular measure. Thus $\sum_i A_u(Q_i)\le 2\pi$. We can add several such inequalities with nonnegative weights. Counting makes them stronger because the number of squares of each type is an integer. Related precedents include [Vu-Le's arc arguments](https://github.com/vltanh/lean4-squares-in-circles/blob/d330fa3256eaf0dd6149917b71b9d5561d7ca9c0/docs/proof/03-tools.md) and [ShaneZhang's weighted annuli for 68 squares](https://github.com/chromoany/r68-square-packing/blob/1fed59015ca9c74ce8b61a34990677d008fcac74/README.en.md).

For instance, this corner formula gives a short proof for two tiles. If $d=\sqrt{a^2+b^2}$, then $r^2\ge d^2+|a|+|b|+1/2\ge d^2+d+1/2$. Two disjoint open inscribed disks of radius $1/2$ force the centers to be at least one apart. One center is therefore at least $1/2$ from the disk center, giving $r^2\ge5/4$. The rectangle in the first figure attains the bound.

### From individual tiles to pairs

One way to organize these arguments is to partition the possible poses into classes $C_j$. Write $N_j$ for the number of tiles of type $j$. For each nonnegative finite measure $\mu_i$ that assigns zero mass to line segments, find certified lower bounds $a_{ij}\le\inf_{Q\in C_j}\mu_i(Q)$. Disjoint interiors give

$$
\sum_j a_{ij}N_j\le\mu_i(\mathbb R^2),\qquad
\sum_j N_j=n,\qquad N_j\in\mathbb Z_{\ge0}.
$$

If two distinct classes cannot coexist, the two counts cannot both be positive. If a class cannot hold a disjoint pair, its count is at most one. Even when each pair works in isolation, a shared tile might need incompatible positions in two different pairs. Tracking the same variables around a cycle addresses this loss of information. Ten squares show how far the integer bounds can go. Eleven illustrate why the shared geometry matters. This is a way of reading the proofs, with no claim that one program settles arbitrary $n$.

### Ten squares

[Paper](../ten-squares/paper/main.pdf) · [Lean statements](https://github.com/Kiaelen/packing-in-disks-lean/blob/023ff11e537d44df9e47e0c500cb7f7f792ffcdf/ten/Challenge.lean) · [Proof map](https://github.com/Kiaelen/packing-in-disks-lean/blob/023ff11e537d44df9e47e0c500cb7f7f792ffcdf/ten/README.md) · [Earlier work and replay](ten-evidence.md)

**Why this test circle?** In the candidate, the line $y=1/2$ divides an axial tile from a corner tile. For a $45^\circ$ arc centered on the horizontal direction, the endpoint angle must be $\pi/8$. The circle therefore needs radius

$$
u=\frac{1}{2\sin(\pi/8)}=\sqrt{1+1/\sqrt{2}}.
$$

[Vu-Le's ten-square notes](https://github.com/vltanh/lean4-squares-in-circles/blob/9885fcbfa8b006a29f27f4af3bc70c8cb4d23a60/research/ten/CENTER_RADIUS_REDUCTION.md) already use this circle. His [anchored classification](https://github.com/vltanh/lean4-squares-in-circles/blob/9885fcbfa8b006a29f27f4af3bc70c8cb4d23a60/research/ten/ANCHORED_EQUALITY_CLASSIFICATION.md) explains what follows once four corners are known. The task is to force those corners without imposing them.

Let $I$ count centers at distance strictly below one. Among them let $K$ count the tiles with $\max(|a|,|b|)<0.80657$. At radius at most $3/\sqrt{2}$, two estimates in the proof are

$$
n-K\le8,\qquad 67000n+66300I+21600K\le999999.
$$

The first uses an arc of at least $45^\circ$ for every tile outside the narrow class. The second uses [eleven weighted circles in Lean](https://github.com/Kiaelen/packing-in-disks-lean/blob/023ff11e537d44df9e47e0c500cb7f7f792ffcdf/ten/AutoCert.lean#L347). At $n=10$ the first inequality forces $K\ge2$. What if $K\ge3$ and $I\ge4$? Charge three narrow tiles, a fourth inner tile and the other six. The two calculations use different certified lower bounds.

| Calculation | Minimum total | Available |
| --- | --- | --- |
| [Lean](https://github.com/Kiaelen/packing-in-disks-lean/blob/023ff11e537d44df9e47e0c500cb7f7f792ffcdf/ten/AutoCert.lean#L877) | $3(154900)+133300+6(67000)=1000000$ | $999999$ |
| [Paper, Section 3](../ten-squares/checks/measure.py) | $3(155200)+133300+6(67000)=1000900$ | $999999$ |

Even a margin of one suffices because the inequalities are rigorous. Since $K\le I$, either $K=2$ or $I=K=3$.

* For $K=2$, the eight arcs fill the entire circle, as on the left of the diagram. Equality forces four corners, and the other tiles must be parallel to them.
* For $I=K=3$, one must retain angular order. Bounding the two paths between a pair of inner directions gives incompatible requirements on a full turn. The [Lean proof of this step](https://github.com/Kiaelen/packing-in-disks-lean/blob/023ff11e537d44df9e47e0c500cb7f7f792ffcdf/ten/THREE.md) uses checked covers and marker counts. The [paper programs](ten-evidence.md) organize the finite cases differently.

A corner reaches $(3/2,3/2)$, so the radius cannot decrease. The remaining freedom can be read off without a search. For an axial center at $(t,0)$ the corner condition gives $|t|\le L=(\sqrt{17}-1)/2$. The top and bottom distances lie independently in $[1,L]$. Four ordered horizontal centers in $[-L,L]$ need successive gaps of at least one. Every such choice works. At $n=11$, the two inequalities above already require a total of at least $1{,}000{,}700$, which proves the capacity claim at $R_{10}$.

### Eleven squares

[Paper](../eleven-squares/papers/eleven/main.pdf) · [Exact model](https://github.com/Kiaelen/packing-in-disks-lean/blob/c7582e67144fba5b44701ab2a544cbd68bf09f8c/eleven/ElevenModel.lean) · [Ten statements](https://github.com/Kiaelen/packing-in-disks-lean/blob/c7582e67144fba5b44701ab2a544cbd68bf09f8c/eleven/Challenge.lean) · [Paper and Lean comparison](../eleven-squares/comparison/README.md)

Here the best [parallel packing](../eleven-squares/papers/parallel/main.pdf) needs radius about $2.2156494$. Allowing turns improves it. [Vu-Le's October notes](https://github.com/vltanh/lean4-squares-in-circles/blob/e418e326b5c14bc17d913d120d3cb4bb80acd449/research/eleven/HANDOFF.md) already give a contact root, a sliding family and a local result. They explicitly leave the unrestricted lower bound open. The starting coordinates in the present paper are credited to [Yanis Gomes](https://github.com/Darkstorme697/PackingArena-Verify/blob/5b9f3a58bb93c87f344bbee1ffcfce59f6cd5ced/data/records/squincir/11.json) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

**Local question.** Fix the frame of square seven. The [formal model](https://github.com/Kiaelen/packing-in-disks-lean/blob/c7582e67144fba5b44701ab2a544cbd68bf09f8c/eleven/ElevenModel.lean) isolates a unique solution of 26 equations in a rational box. The last coordinate is $R_{11}$. Twenty-four contacts and two direction normalizations fix the rigid part. The seventh tile has a fixed horizontal coordinate and slides vertically from about $-0.39753$ to $-0.31932$. The endpoints are included. The proof distinguishes the heights even after common rotations, reflections and relabelling.

**Global question.** Why must an arbitrary competitor come near that model? At the relevant radius the reduction forces three centers inside the unit circle. Draw their rays from the disk center. Counting the other eight centers in order leaves only $(2,2,4)$ and $(2,3,3)$ up to symmetry. The middle diagram shows the latter. The integer triple remembers information that a sum of single-square scores loses.

* In [(2,2,4)](https://github.com/Kiaelen/packing-in-disks-lean/blob/c7582e67144fba5b44701ab2a544cbd68bf09f8c/eleven/Proof224.md), two paths share four squares. Comparing the paths with those four kept in common rules out the case. Optimizing each path independently would allow different placements of the shared squares.
* In [(2,3,3)](https://github.com/Kiaelen/packing-in-disks-lean/blob/c7582e67144fba5b44701ab2a544cbd68bf09f8c/eleven/Proof233.md), bounded transverse coordinates and angular gaps give a finite cover. The remaining feasible region lies near the contact model. The paper reaches this conclusion using a [31-window search](../eleven-squares/233-supplement/README.md) and further geometric arguments inside the windows. The Lean proof uses different subdivisions. An empty search frontier alone would only show coverage by the windows.

**What happens just above the minimum?** Put $\Delta=(r^2-R_{11}^2)/(2R_{11})$. For $R_{11}\le r\le 2.21386685$, the [formal result in the paper's coordinates](../eleven-squares/papers/eleven/formal.tex) bounds each of the 31 constrained coordinate and angle errors by $201\Delta$ and the distance of the free height to its allowed interval by $402\Delta$. At equality the constrained errors vanish. The height still ranges over the entire interval.

### Twelve squares

[Paper](../twelve-squares/paper/main.pdf) · [Lean statements](https://github.com/Kiaelen/packing-in-disks-lean/blob/c7582e67144fba5b44701ab2a544cbd68bf09f8c/Challenge.lean) · [Proof map](https://github.com/Kiaelen/packing-in-disks-lean/blob/main/TwelvePort/README.md)

Remove the four corner cells of a four-by-four array. The farthest vertices have coordinate magnitudes 2 and 1, so the cross fits at radius $\sqrt{5}$. To force this arrangement the proof uses **two different measures**.

1. Count a square as inner when its center distance is **at most** one. This boundary convention differs from the ten-square test. A weighted arc inequality forces at least four inner squares.
2. Combine arc lengths and disk areas to obtain a nonnegative measure $G$. The signed area coefficients give a nonnegative total density. An inner square costs at least $\alpha$ and an outer one at least $\beta$, with $\alpha>\beta$. In the frame of the tile, equality occurs only at coordinate magnitudes $(1/2,1/2)$ and $(3/2,1/2)$, allowing the axes to be interchanged.

Why is the total budget exactly $4\alpha+8\beta$? The cross contains the disk of radius $\sqrt{2}$. A point there has both coordinate magnitudes at most two and at least one at most one. The second measure reaches only radius $1.32$, shown in orange inside the dashed circle. The cross covers its support.

If $k\ge4$ squares are inner, then

$$
4\alpha+8\beta\ \ge\ \sum_i G(Q_i)
\ \ge\ k\alpha+(12-k)\beta
=4\alpha+8\beta+(k-4)(\alpha-\beta).
$$

Every inequality must be tight. Hence $k=4$, and every tile is at its own minimum. The four inner tiles form a two-by-two block. Each of its four side midpoints admits two outer positions. All eight must be used. If thirteen tiles fitted, deleting any one would always leave exactly four inner tiles. Deleting an inner tile and deleting an outer tile cannot both have that effect.

### Why a sliding tile still cannot be enlarged

There is a short geometric way to see the force of all three classifications. Suppose a tile in an optimal unit-disk layout has side strictly larger than the optimal minimum. After scaling, inscribe a unit square in it with the same orientation. That square could move by **every sufficiently small translation in the plane** while all other inscribed squares stay fixed.

Keep its orientation fixed. In each classification the tile has finitely many possible roles, and each role has a fixed orientation relative to the model. Matching its orientation therefore leaves only finitely many common rotations and reflections. In each resulting frame its center lies on a point or a line segment. A finite union of such sets cannot contain an open disk. This contradicts the proposed freedom to translate. The [formal argument for eleven](https://github.com/Kiaelen/packing-in-disks-lean/blob/c7582e67144fba5b44701ab2a544cbd68bf09f8c/eleven/VariableSides.md) uses a specific transverse displacement and local rigidity to obtain the same conclusion.

### Regular hexagons

[Four tiles](../four-hexagons/paper/main.pdf) · [Five tiles](../five-hexagons/paper/main.pdf) · [Six Lean statements](https://github.com/Kiaelen/packing-in-disks-lean/blob/c7582e67144fba5b44701ab2a544cbd68bf09f8c/hexagons/Challenge.lean)

Maurizio Morandi's two [constructions](https://erich-friedman.github.io/packing/hexincir/) date to March 2026. The proofs associate a direction to each tile and bound the separation of directions by projecting onto a separating normal. Four tiles require gaps of at least $90^\circ$, five at least $72^\circ$. The gaps already add up to a full turn. Equality forces alternating opposite pairs for four and a regular pentagon of **centers** for five. The pieces in both problems are regular hexagons. The [five-tile calculation](../five-hexagons/checks/check_five.py) uses seventeen polynomial certificates. Each optimum is unique up to common rotation and relabelling and has capacity equal to its count.

## What changes for large n

For large counts the question can change from the exact contact pattern to how much area is lost near the boundary. Write $M(r)$ for the maximum count. The disk area left over after placing that many unit squares is

$$
W(r)=\pi r^2-M(r).
$$

The [grid paper](../eleven-squares/papers/grid/main.pdf) and [Lean grid results](https://github.com/Kiaelen/packing-in-disks-lean/blob/c7582e67144fba5b44701ab2a544cbd68bf09f8c/dyadic/README.md) give finite bounds. The [asymptotic drafts](../general-n-asymptotics/README.md) study growth of $W(r)$, including the effect of allowing more orientations. The sharp unrestricted coefficient remains open in that work. See also the English exploratory notes on [off-center chords](waste.md) and [row packings](rows.md).

## Reading the evidence

* [Ten-square search history and verification](ten-evidence.md) covers the earlier computer-assisted argument and its limitations. The [later Lean version](https://github.com/Kiaelen/packing-in-disks-lean/releases/tag/ten-squares-lean-v1.0.0) includes the lower bound and classification.
* [Eleven-square reproduction](../eleven-squares/README.md#reproduction-guide) explains how to replay the two original computations. The [formal comparison](../eleven-squares/comparison/README.md) explains the change of coordinates and proof boundaries.
* [Verification record](../VERIFICATION.md#certificates-and-records) separates machine checks, signed results, catalogue entries and public reviews. [Prior work](../PRIOR-WORK.md) describes the search limits.

[Kiaelen](https://github.com/Kiaelen) directed and maintains the project. OpenAI Codex agents developed the arguments, implementations and manuscripts. Gemini agents contributed research, manuscript sections, verification and proof engineering. The papers give case-specific credits. No claim of priority or human peer review is made.
