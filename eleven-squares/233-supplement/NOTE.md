# A single eight-square exclusion for the previous 233 frontier

A research note for the eleven-square problem. This note concerns a local exclusion and the terminal stage of a computer-assisted reduction. The local result requires no assumptions about the other three squares. The full reduction and the Lean upper bound have separate scopes.

## What the experiment found

At the original depth limit, 5,111,876 ordered triples of three inner boxes remained. A triple represents a set of possible placements. The boxes for eight selected squares in the direct labeling admit a common enclosure across all those triples. This suggests spending computation on a dual inequality valid on the entire enclosure. The cycle and the general linear test already occur in the two older shifted windows in the draft. The new contribution here is the third window, its small multipliers, the coverage observation and a simpler verification.

The new local statement excludes the specified eight sites in a disk of radius at most \(1107/500=2.214\). The graph reduction works only up to \(221386685/10^8=2.21386685\). Nothing here raises the radius of that reduction. The claim of global optimality would also require all other steps of the manuscript.

## Statement in local coordinates

Put \(J(x,y)=(-y,x)\), let \(R_\delta w=(\cos\delta)w+(\sin\delta)Jw\) be counterclockwise rotation by \(\delta\), and set \(u(t)=((1-t^2),2t)/(1+t^2)\), \(u_i=u(t_i)\) and \(v_i=Ju_i\). Given center coordinates \((a_i,b_i)\) in square \(i\)'s own recorded axis frame, let \((x_i,y_i)=J^{q_i}(a_i,b_i)\) and \(Y_i=x_i u_i+y_i v_i\). After a common half turn and local quarter turns \(J^{-q_i}\), square \(i\) has center \(R_{\delta_i}Y_i\), axes \(R_{\delta_i}(u_i,v_i)\), and \(|\delta_i|\le\arctan D_i\) (with \(0\le D_i<1/2\)). All sides have length one and the disk is centered at zero. In the direct labeling of the graph the recorded direction is \(\theta_i=180^\circ+90^\circ q_i+2\arctan(t_i)+\delta_i\) (angles in matching units) and the recorded global center is \(R_{\theta_i}(a_i,b_i)\).

Bounds and tangent radii in the next table are in thousandths. The frame parameters are \(A=-27/100\) and \(B=-28/100\).

| Site | \(1000a_i\) | \(1000b_i\) | \(1000D_i\) | \(q_i\) | \(t_i\) |
|---:|---:|---:|---:|---:|---:|
|1|1441…1463|−562…−526|13|0|0|
|2|572…590|441…457|8|−1|0|
|3|1482…1508|435…474|14|0|0|
|4|1623…1643|−18…18|14|2|B|
|5|1617…1635|60…143|32|1|A|
|7|543…559|314…350|0|−2|0|
|10|1542…1559|318…347|11|2|0|
|11|1116…1156|−1013…−969|14|2|B|

There is no packing of these eight squares with disjoint interiors in the stated disk. Boundary contact is allowed.

## A direct rational certificate

Use \(\tau_i=\tan\delta_i\). For any ordered pair put \(d=\tau_j-\tau_i\), \(S=D_i+D_j\), \(T=\max(D_i,D_j)\), and \(\phi=\delta_j-\delta_i\). Then
\[
 \sin\phi=\frac{d}{\sqrt{(1+\tau_i^2)(1+\tau_j^2)}},
 \qquad |\sin\phi|\le S,\qquad 1-S^2/2\le\cos\phi\le1.
\]
For an axis code \(k=\pm1,\pm2\) take \(n\) to be respectively the signed \(u_i,v_i\) and put \(m=Jn\). Lower and upper bounds on affine expressions are denoted by underlines and overlines. All the side tests below are strict rational comparisons made by taking interval bounds in these projection formulas.

**Four disk inequalities.** For signs \(a,b\) let \(c_i=(a u_i+b v_i)/2\). Let \(p\) be the midpoint of the box for \(Y_i+c_i\) and \(z=p+eJp/100\). The inequality
\[
  (R^2+\|z\|^2)/2 - z\cdot(Y_i+c_i)\ge0
\]
follows by expanding \(\|Y_i+c_i-z\|^2\ge0\) and using the disk. For \( (i,a,b,e)\) take \((1,1,-1,0),(3,1,1,0),(10,-1,-1,1),(11,-1,1,-1)\) with weights \(75,35,72,47\).

**Ten parallel-frame inequalities.** Each row below has \(t_i=t_j\) (so \(u_i=u_j\) and \(v_i=v_j\)); put \(X_r=n\cdot Y_r,\ P_r=m\cdot Y_r,\ B_i=-X_i-1/2,\ B_j=X_j-1/2\). Projection of the center difference in either local frame rules out reverse separation and both transverse directions. The required separation on a side normal is \((1+\cos\phi+|\sin\phi|)/2\ge1\). Thus one of the two forward normals works. Its inequality is
\[
 X_j-X_i-1\ge |\sin\phi|/2+P_r\sin\phi+B_r(1-\cos\phi)
\]
with \(r=j\) for the normal of \(i\), and \(r=i\) for that of \(j\). Set \(g=T\), improved to \(T/2\) for pairs containing the fixed site 7. Indeed \(|\tan(\phi/2)|\le g\) in either case. For \(s=\pm1\) define
\[
 a_s=\min_{r=i,j}\left(1/2+\underline{sP_r}+g\min(0,\underline{B_r})\right),
 \qquad p_s=\min(a_s,a_s/(1+T^2)).
\]
Since \(1-\cos\phi=|\sin\phi||\tan(\phi/2)|\), the sign of \(d\) gives a lower bound \(p_s|d|\) with \(s=\operatorname{sgn}(d)\). The two bounds agree at zero. Each row satisfies \(p_++p_-\ge0\), so both slacks \(X_j-X_i-1-p_+ d\) and \(X_j-X_i-1+p_- d\) must be nonnegative.

| \(i\) | \(j\) | \(k\) | first weight | second weight |
|---:|---:|---:|---:|---:|
|2|1|1|43|104|
|3|1|−2|35|43|
|7|2|1|12|135|
|10|7|1|20|127|
|11|4|−2|25|44|

**Three corner inequalities.** For a corner of \(j\) put \(X=n\cdot(Y_j+c_j)\), \(P=m\cdot(Y_j+c_j)\), \(U=\overline P\), and \(M=\max(|\underline P|,|U|)\). In the frame of \(i\), the relative position of the corner has transverse coordinate strictly between \(-1/2\) and \(1/2\) and forward coordinate strictly above \(-1/2\). It must therefore have forward coordinate at least \(1/2\). Each row has \(\underline X>0\). It follows that
\[
 X-n\cdot Y_i-1/2
 \ge P\sin\phi+X(1-\cos\phi)
 \ge P d-S T^2M
 \ge S(P-U)+Ud-S T^2M .
\]
The middle step uses \(|\sin\phi-d|\le T^2|d|\), the last uses \((S-d)(U-P)\ge0\). Use the left side minus the last expression as the slack. The rows \((i,j,k,a,b)\) are \((5,3,1,-1,1),(10,4,2,1,-1),(5,11,-1,1,1)\) with weights \(82,80,76\).

**Contradiction.** The 17 positive weights add to 1055. Their weighted sum of slacks is affine on the box of local coordinates and tangents. Choose each endpoint that increases the sum. The resulting upper bound from short.py is
\[
  -453809073/10^{10} < 0.
\]
All slacks would be nonnegative in a packing. This proves the local assertion without subdividing a single angle interval. The pre-existing library uses tighter wall supports, the factor \(1-T^2/2\) in place of \(1/(1+T^2)\) on pairs containing site 7, and quadratic bounds, giving the stronger upper bound \(-0.10553\) for its own weighted sum. These are distinct certificates for the same box.

## Checks and scope

See [README.md](README.md) for the replay commands (`short.py`, `candidate/side_extended.py --header`, and `fresh.py`). `cycle.json` records the same third window and 17 `(row, weight)` pairs used in `candidate/side_extended.cert`. The earlier 5,111,876-triple count belongs to the pre-patch frontier (discovery only); the fresh replay reads no checkpoints or group enclosures and tests 1,414,400 triples at level 13, retaining zero.

