# Off-center chords and wasted area in a disk

[Original note in Chinese](../general-n-probes/01-waste.md) · [Row construction](rows.md) · [Later large-scale drafts](../general-n-asymptotics/README.md) · [Reading guide](README.md)

This English version preserves an early exploratory argument. The constants were chosen to simplify the estimates. The argument has not received independent review. Its finite examples supply no proof of an asymptotic claim.

## Proposed bound

Pack closed unit squares of arbitrary orientations with disjoint interiors in a closed disk of radius $R$. Write $M(R)$ for the maximum count and $W(R)=\pi R^2-M(R)$. The argument below gives

$$
W(R)\ge R/81000\qquad(R\ge1/\sqrt{2}).
$$

The [row construction](rows.md) gives $W(R)\le3R+o(R)$. Together these would give $W(R)=\Theta(R)$. For the least radius $R_n$ accommodating $n\ge1$ tiles, the corresponding conclusions are

$$
R_n-\sqrt{n/\pi}\ge \frac1{162000\pi},\qquad
\limsup_{n\to\infty}(R_n-\sqrt{n/\pi})\le\frac3{2\pi}.
$$

The first follows from $\pi(R_n-\sqrt{n/\pi})(R_n+\sqrt{n/\pi})\ge R_n/81000$. For the second take $R=\sqrt{n/\pi}+3/(2\pi)+\varepsilon$ for fixed $\varepsilon>0$, then let $\varepsilon$ decrease to zero. This leaves the optimal constant and the individual radii undetermined.

## Turning costs area

Measure directions modulo a quarter turn by $d(\alpha,\beta)=\min_{k\in\mathbb Z}|\alpha-\beta-k\pi/2|$. An edge and its normal then represent the same direction. Let $E(P)$ be the uncovered area of a region $P$.

There is a precedent for the slicing step. [Wasted area in a square packed with unit squares, Section 2.2, Lemma 5](https://hexagonmath.org/pdf/2611.01452v1#page=7) treats a straight wall and traces a local tilt estimate to Roth and Vaughan. Here the calculation sums all slice intervals, handles the curved boundary and combines the estimates across a disk.

### A rectangle between two tiles

Join the centers of two tiles by a rectangle $P$ of width one, whose length is their separation. Each short side lies in one of the two inscribed disks of radius $1/2$. Convexity places the whole rectangle in the container. If at most $m$ squares meet $P$, their two endpoint orientations satisfy

$$
E(P)\ge\frac{d(\theta_1,\theta_2)}{2(4m+1)}.
$$

Choose the long direction as the $x$ axis. Project all vertices of the meeting tiles onto the transverse coordinate $t\in(-1/2,1/2)$. There are at most $4m+1$ open subintervals. Within each the list of tiles crossed by a horizontal slice and their order are fixed. A section can appear, vanish or change its bounding edge only at a projected vertex. The interiors of the short sides belong to the endpoint tiles, so no other section can pass them. Two sections of positive length cannot exchange order. Tangencies and zero-width gaps are allowed.

Each intermediate gap has a nonnegative affine width $g(t)$. On an interval of length $w$, suppose the two bounding edges have equations $x=a+bt$ and $x=a'+b't$. Then

$$
\int g(t)\,dt\ge\tfrac12 w^2|b'-b|\ge\tfrac12 w^2 d(\theta,\theta').
$$

The first inequality keeps the triangular part of a nonnegative trapezoid. The second uses the 1-Lipschitz property of arctangent. Add the disjoint gaps along a slice and use the triangle inequality for directions. Then sum the intervals, using $\sum w^2\ge1/(4m+1)$.

### The end region next to the wall

Start with the vertical unit segment centered at $(x_0,y_0)$ in the first tile. Extend horizontally toward the nearer side of the disk, choosing either side when $x_0=0$. Stop at the circular wall. The open starting segment lies in the inscribed disk of the tile, so $|y|<R$ and $|x_0|<\sqrt{R^2-y^2}$ there. No other section can pass through the open starting segment. For the set $A$ of normal directions on the end arc, the estimate becomes

$$
E(P)\ge\frac{\operatorname{dist}(\theta_1,A)}{4(4m+1)}.
$$

The last gap is now a nonnegative concave function. The right wall $x=\sqrt{R^2-y^2}$ is concave and the left wall is convex. Subtract the adjacent affine edge in the appropriate order. Containment prevents any section from crossing the wall. Write $t_0$ for the midpoint of a subinterval of length $w$. The tangent at $t_0$ lies above the graph, so it is nonnegative at the endpoints and $g(t_0)\ge w|g'(t_0)|/2$. The two chords joining the midpoint to the endpoints give

$$
\int g(t)\,dt\ge w g(t_0)/2\ge w^2|g'(t_0)|/4.
$$

Even when $|y_0|+1/2=R$, the midpoint lies strictly between the extreme heights of the disk. The derivative exists there and concavity extends to the endpoints by continuity. Its absolute value bounds the direction mismatch between the last tile and the wall normal at the midpoint. Combine this with the internal gaps, decreasing their coefficient from $1/2$ to $1/4$. If there are no intermediate tiles the corresponding sum is empty. Taking the distance to $A$ allows different subintervals to use different wall tangents.

## Adding the local estimates

Take $R\ge18$ and choose $h\in[R/4,2R/5]$. Consider the strip $|y-h|\le3/2$. Throughout the strip, $1/6\le y/R\le29/60<1/2$. The normal directions at the two ends are $-\arcsin(y/R)$ and $\arcsin(y/R)$ modulo a quarter turn. Even at different heights, the sum of their absolute angles lies between $1/3$ and $\pi/3$. Their distance modulo $\pi/2$ is therefore at least $1/3$ radian.

Let $a=\sqrt{R^2-h^2}$. Then $a\ge R\sqrt{21}/5>0.9R>16$. On the chord at height $h$ place equally spaced marks from $-a+3$ to $a-3$, including the endpoints. Divide this length $L=2a-6>26$ into $\lfloor L/4\rfloor$ equal parts. The spacing lies between four and eight because $u/2<\lfloor u\rfloor\le u$ for $u\ge1$. A disk of radius $1/4$ around each mark lies inside the container, since

$$
(a-3)^2+h^2=R^2-6a+9\le R^2-R/2+1/16=(R-1/4)^2.
$$

Indeed $6a-R/2>4.9\cdot18>143/16$. If one neighborhood misses all squares, the strip already wastes at least $\pi/16$. Otherwise choose for each mark a meeting square. Its center is at most $1/4+\sqrt{2}/2<1$ from the mark, and distinct marks choose distinct tiles. Join successive centers by the rectangles above and connect each end to the corresponding wall.

* All these regions lie in the strip. Each intermediate rectangle projects horizontally at most $3/2$ beyond either of its marks, so its span is at most eleven. The end regions also have span at most eleven because $|d\sqrt{R^2-y^2}/dy|<1$ throughout the strip. The wall thus moves horizontally by at most $3/2$ from its position at height $h$.
* Each region fits in an axis-parallel rectangle of size $11\times3$. Every tile it meets lies in the rectangle enlarged by $3/2$ in each direction, since its diameter is $\sqrt{2}<3/2$. Comparing areas gives at most $14\cdot6=84$ tiles, hence $4m+1\le337$.
* Nonconsecutive regions have disjoint horizontal projections because mark spacing is at least four, exceeding $2\cdot3/2$. The left end region extends at most one past the first mark toward the right, and likewise at the other end. Each part of the waste is counted at most twice.

The sequence of directions from the left normal set through the chosen tiles to the right normal set has total angular change at least $1/3$. Thus the strip wastes at least

$$
\frac1{2\cdot4\cdot337\cdot3}=\frac1{8088}.
$$

The empty-neighborhood case gives more. Take $h=R/4+3j\le2R/5$ for nonnegative integers $j$ and reflect the strips in the horizontal axis. There are at least $R/10$ strips with disjoint interiors. This gives waste at least $R/80880$.

## Smaller radii

For $1/\sqrt{2}\le R\le18$, take $n=M(R)\ge1$ tiles and form the convex hull $H$ of their vertices. It has $3\le v\le4n$ vertices. If the disk center lies outside the interior of $H$, a half disk is already wasted, giving $\pi R/2\ge\pi/(2\sqrt{2})>1/81000$ after division by $R$.

Otherwise triangulate from the disk center. Each central angle is less than $\pi$, and $0<\pi/(2n)\le2\pi/v<\pi$. Concavity of sine bounds the area by $vR^2\sin(2\pi/v)/2$. Since $\sin x/x$ decreases on $(0,\pi)$, this is at most $2nR^2\sin(\pi/(2n))$.

For $x=\pi/(2n)$ use $\sin x\le x-x^3/6+x^5/120$ on $[0,\pi/2]$. Thus $1-\sin x/x\ge x^2/7$. Since $n\le\pi R^2$,

$$
\frac{\pi R^2-n}{R}\ge\frac{\pi^3 R}{28n^2}
\ge\frac{\pi}{28R^3}\ge\frac{\pi}{28\cdot18^3}>\frac1{81000}.
$$

## A possible extension

The same approach suggests looking for a family of parallel chords in a large dilate of a fixed convex body. The left and right boundaries should have uniformly bounded one-sided slopes as functions $x=f_\pm(y)$, and their supporting normal sets in each strip should stay a positive distance apart modulo a quarter turn. Convexity keeps the internal rectangles inside the container and the wall gaps concave. At a nonsmooth point a supporting line can replace the tangent. Rectangles are a useful comparison because all four edges have the same orientation modulo a quarter turn.

This early argument leaves the general classification and the sharp disk coefficient for separate investigation. The [subsequent drafts](../general-n-asymptotics/README.md) treat these questions with different estimates.
