# The 224 cover and its necessary inequalities

The branch examined in [README.md](README.md) has three inner centers. A box in this argument is a closed rectangle of local center coordinates. A product consists of one such box per inner square. A candidate state for an outer square specifies one box of the outer cover. We retain a product unless a necessary inequality fails for the whole product, or a verified stress bound excludes its whole remaining domain.

## Inputs and conventions

For a positively oriented orthonormal frame parallel to the square's edges, let \(u=(x,y)\) be its center in that frame. Choose a quarter-turn representative with \(x\ge |y|\). Use coordinate denominator \(N=8192\), angle unit \(1/1024\) degree, quarter turn \(Q=92160\) units and full turn \(D=4Q\). Let \(\theta\) be a lift of the polar angle of the center and \(\beta=\arg(x,y)\). The frame angle is \(\alpha=\theta-\beta\). Each principal choice satisfies \(|\beta|\le Q/2\).

The open radius-\(1/2\) disks inscribed in different squares are disjoint. Thus two centers are at least one unit apart and none of the three inner centers can be the origin. For two inner centers of squared radii \(p,q\), the cosine of their angular separation is at most
\[
              (p+q-1)/(2\sqrt{pq}).
\]
This is increasing in both variables for \(0<p,q\le 1\). Replacing them by upper bounds capped at 1 yields a lower bound \(g\) on either directed center gap, always at least \(60^\circ\). In the inverse cosine, clamping a ratio below \(-1\) to \(-1\) is safe because such a pair is infeasible.

For \(R\le2.214\), the three checks in the parent directory establish the following bounds.

* [Radial reduction](../reduct.py) gives \(x<0.84\) for each of the three inner centers.
* [Outer pair check](../outer_gap.cpp) gives a minimum directed outer center gap \(T=38328\) angle units.
* [Arc check](../arc224.cpp) gives a lower bound \(M=40730\) angle units for the component width defined below.

A square is contained in the disk precisely when
\[
         (x+1/2)^2+(|y|+1/2)^2\le R^2 .
\]
In particular its center radius \(d\) satisfies \(d^2+d+1/2\le R^2\), hence \(d<1.657\). In `clip` the scaled squared wall is rounded up. Square roots for lower endpoints round down and those for upper endpoints round up. Both signs of the transverse coordinate are covered. The outer root is \([0,2]^2\) with a reflected copy, and recursive subdivision is always applied to the original untrimmed boxes.

## Angles and separation

For a path from square \(i\) to square \(j\), lift the center angles in increasing order, breaking ties arbitrarily. Write \(\Delta=\theta_j-\theta_i\) and \(\delta=\alpha_j-\alpha_i=\Delta+\beta_i-\beta_j\). We retain signed lower bounds for \(\delta\), keeping the frame as the reference. A cycle going around once telescopes to exactly \(4Q\). If \(L\) bounds \(\beta_i-\beta_j\) from below, it suffices to test \(g+L\le\delta\le2Q+L\), since \(2Q+L\) is the initial candidate lower bound. For inner-to-outer tests take \(g=0\).

Write \(\delta=zQ+u\) with \(-1\le z\le2\) and \(0\le u\le Q\). In a box scaled by \(N=8192\), write \(w=(b,d,-a,-c)\) for component maxima in the four coordinate directions, where \(Nx\in[a,b]\) and \(Ny\in[c,d]\). For each possible normal \(k\) of square \(i\) pointing towards \(j\), let \(p=k-z\bmod4\). A necessary condition for separation on this normal is
\[
(w_{j,p}-N/2)\cos u+(w_{j,p-1}-N/2)\sin u\ \ge N/2-w_{i,k+2}.
\]
For a normal of \(j\) pointing towards \(i\), interchange the two squares, put \(p=k+z\), and replace \(p-1\) by \(p+1\). These eight comparisons cover every separating axis. `first` bounds the first possible angle in the current interval by checking endpoints and a possible interior maximum. Such a maximum for a nonconstant \(a\cos u+b\sin u\) requires both coefficients positive and a zero derivative. The derivative test is only used to conservatively retain a possibility.

Here and below the subscripts of the four normal directions are taken modulo four. To see the projection formula, the source half-width is \(N/2\) and the projected target half-width is \(N(\cos u+\sin u)/2\). Move their sum to the right side of the separation inequality and replace each signed center projection by its maximum on its box. Both trigonometric factors are nonnegative. Every retained choice is a relaxation of the true signed projection.

The routine `gap` may take an independent lower bound on the frame difference as a second constraint. The routine `jump` checks any interval on the full signed lift by using the same eight tests in quadrants \(-1\) through \(5\). They cover every possible lift because \(\Delta\in[0,D]\) and \(|\beta_i-\beta_j|\le Q\).

The sine table in [angles.hpp](../angles.hpp) uses \(3.141592653<\pi<3.141592654\). These bounds follow from the alternating arctangent series in \(16\arctan(1/5)-4\arctan(1/239)\). On \([0,\pi/2]\) the Taylor partial sums of degrees 19 and 17 enclose the sine from below and above respectively. Positive term magnitudes are rounded outwards before adding or subtracting. The [independent checker](audit224_angles.py) instead uses integer arithmetic with a common denominator and degrees 23 and 21.

## Outer arc bounds

On the circle \(r=1333/1000\), the point on the outer center ray is strictly inside its square since \(|r-d|<1/2\). Use the connected arc component containing this point. With angles relative to \(\alpha\), its upper end is the minimum of
\[
 \arccos((x-1/2)/r),\qquad \arcsin((y+1/2)/r),
\]
and also \(-\arccos((x+1/2)/r)\) when \(y<0,\ x+1/2<r\). Clamp the arguments to \([-1,1]\). These terms correspond to the near vertical edge, upper horizontal edge and possible far vertical edge, respectively. The lower end is minus the upper end for the reflected box. Each component lies on the right semicircle in this frame. The arc check covers \(y\ge0\) and the reflected box for each width sum. The arguments in [brgeo.hpp](../brgeo.hpp) use upper and lower coordinate endpoints as appropriate to bound the first endpoint from below. When a far-side cut may occur in a box, including the extra minimum over the entire box can only weaken that lower bound.

Let \(F_0(i,p)\) bound the directed frame difference from inner \(i\) to a first outer candidate \(p\). If the lower bound for the upper arc endpoint in the frame of \(p\) is \(e_p\), set
\[
 C_i^+=\min_p (F_0(i,p)+\beta_p^-),\qquad
 E_i^+=\min_p (F_0(i,p)+e_p).
\]
The reverse estimates \(C_i^-,E_i^-\) are obtained by reflecting the inner box. With \(m\ge2\) intervening outer squares, there are two lower bounds on the frame difference from \(i\) to \(j\),
\[
 C_i^++C_j^-+(m-1)T,\qquad E_i^++E_j^-+(m-2)M.
\]
The last bound uses the far end of the first arc and the near end of the last. Between them lie \(m-2\) full intervening arcs. Their interiors cannot overlap on a nontrivial interval because each square boundary meets the circle only finitely many times. Additional inner centers on this path have no effect on the bounds.

## Chains and frame bounds

Label the three inner squares \(A,B,C\) so the successive numbers of outer centers are \(2,2,4\). Reflection exchanges \(A,C\) and allows \(y_B\ge0\). In a tie either order between inner and outer rays may be used. A frame difference is always on the lift induced by this cyclic order, so it may be negative. The three inner frame gaps sum to \(D\).

For outer boxes \(p,q\), let \(G_{pq}\) be a lower bound for \(\alpha_q-\alpha_p\). Use the nonoverlap of their radius-\(1.333\) arcs, center separation \(T\) and the direct separating-axis test. With inner box \(i\) and outer box \(p\), let \(F_s(i,p)\) bound \(\alpha_p-\alpha_i\) from below when there are \(s\) intervening outer centers. Initialize by direct separation and propagate by
\[
 F_s(i,p)=\min_q \big(F_{s-1}(i,q)+G_{qp}\big).
\]
A bound for smaller \(s\) can also be retained by discarding intervening squares. Additional direct separation tests use center difference at least \(sT\). Reflection gives the reverse lower bound \(F_s(\bar i,\bar p)\).

For an \(i\)-to-\(j\) path with \(m\) outer centers, every choice of split \(0\le s<m\) gives the necessary lower bound
\[
 L_{ij}(m)\ \ge\ \min_p \left(F_s(i,p)+F_{m-1-s}(\bar j,\bar p)\right),
\]
where \(L\) denotes the actual required frame difference. Combine these estimates with the endpoint bounds above using \(T,M\), then direct separation. Each lower bound must be compatible with the reverse path through \(8-m\) outer centers, and the three successive bounds must sum to at most \(D\). The program only computes ordered pairs used by a candidate or its reflection.

## Endpoint profiles

Fix a gap from \(i\) to \(j\) containing \(m\) outer centers with upper bound \(U\) on \(\alpha_j-\alpha_i\). An outgoing first state \(p\) must satisfy
\[
 b_p=F_0(i,p)+F_{m-1}(\bar j,\bar p)\le U.
\]
For every radius in \(\{1.160,1.240,1.300,1.333,1.390,1.498\}\), the corresponding point of each outer center ray is strictly inside its square because all outer radii are between 1 and 1.657. If \(e_r(\bar p)\) bounds the reflected upper endpoint from below, then
\(F_{m-1}(\bar j,\bar p)+e_r(\bar p)\) bounds the distance from the beginning of the first arc to \(\alpha_j\) from below. Minimize this over \(b_p\le U\), a prefix of the states sorted by \(b_p\). The reflected incoming path gives a bound from the previous inner frame to the end of the last arc. Adding these two bounds for the same radius is valid since the arcs cannot overlap. A seventh bound splits the center separation requirement \(T\) equally between both paths. The maximum over these seven choices tightens the sum of the two adjacent inner gaps. Its complement tightens the upper bound of the third gap.

## Eight outer slots

The ordered slots \(0,\ldots,7\) belong to the inner gaps \(0,0,1,1,2,2,2,2\). Their first indices are \(0,2,4\). For a slot in the gap from \(i\) to \(j\), write \(k\) for the third inner square and \(x,y,z\) for the three successive inner frame differences starting at \(i\). For a proposed state \(p\), let \(P_a,R_a\) be the forward lower bounds from inner \(a\) to this slot and from this slot to \(a\) via the respective chains. For the former, use \(s\) equal to the difference of slot index and the first index of the gap starting at \(a\), reduced modulo eight. For the latter use the reverse of the reflected chain with \(7-s\) intervening outer centers.

Every \(P_a+R_a\) is at most \(D\), and adding paths through the slot gives
\[
 \begin{aligned}
 P_i+R_j &\le x \le 2D-P_j-R_i,\\
 P_j+R_k-D &\le y \le D-P_k-R_j,\\
 P_k+R_i-D &\le z \le D-P_i-R_k.
 \end{aligned}
\]
Intersect with the current gap intervals and \(x+y+z=D\). If \(\ell_x,u_x\) are the resulting endpoints and similarly for the others, the two parts of the slot's own gap have lower bounds
\[
 L=\max(P_i,P_k-u_z,P_j+\ell_x-D),\quad
 H=\max(R_j,R_k-u_y,R_i+\ell_x-D).
\]
Direct separation can strengthen these values, and \(L+H\le u_x\) is necessary. Take the interval hull over surviving states. The inner separation tests work in both directions, with the reverse bound tightening the opposite endpoint.

For transfer to the next outer slot, shift its frame by any fixed potential \(v_p=-v_{\bar p}\), replacing \(L,H\) by \(L+v_p,H-v_p\) and \(G_{pq}\) by \(G_{pq}-v_p+v_q\). This change cancels exactly along paths. In these shifted coordinates, for each target state \(q\) let
\(B_q=\min_p (L_p+G_{pq})\)
over the remaining source states. If this step crosses an inner square, one may replace \(G_{pq}\) by \(\max(G_{pq},H_p+L_q)\). Then \(B_q+H_q\) bounds the total of the traversed inner gaps from below, and \(L_q\) can be raised to \(B_q\) less the upper bound for the crossed gap, or to \(B_q\) within one gap. Apply the same rule in reverse by reflection. Replacing \(G\) by minima over groups of states only weakens the bounds. Floating point values used to select groups do not enter the inequalities. Each state belongs to a group and all matrix entries are covered.

Only a strict contradiction removes a product. Reaching an iteration limit leaves it active. Each pass processes the whole surviving cover, either at the same grid or by testing all children of each active product.


## Two-level outer grids

The four stages use a fine cover grouped into a coarser cover. A state can be reflected in either cover, and a reflected group consists precisely of the reflections of its fine states. The radius and trigonometric bounds remain unchanged.

Let \(e_a\) be an antisymmetric offset of a fine state \(a\) in group \(p\). Work temporarily with \(\phi_a=\alpha_a+e_a\), whose center correction is \(\beta_a-e_a\). The coarse edge cost is
\[
 \widehat G_{pq}=\min_{a\in p,\ b\in q}(G_{ab}-e_a+e_b).
\]
The direct inner-to-outer cost is \(\min_{a\in p}(F_0(i,a)+e_a)\). The arc endpoint and center correction bounds are adjusted by the same offsets before taking minima. In a direct separation check for a group whose offsets are in \([e_-,e_+]\), an incoming shifted angle interval \([l,h]\) corresponds to an unshifted interval contained in \([l-e_+,h-e_-]\). After a lower bound on this latter interval is found, add \(e_-\). A reverse check uses the opposite offsets. Different steps may use different fine representatives of a group. This relaxation can retain extra products.

For the packed matrix, choose another antisymmetric integer \(b_a\) and store
\[
  \min(65535,\ G_{ab}-b_a+b_b-20^\circ).
\]
The code checks nonnegativity before conversion. Restoring the offsets and the constant gives either the original lower bound or a weaker one. During subsequent min-plus products, choose any antisymmetric vector \(v\) on the groups. Set
\[
 c_q=\min_p(\widehat G_{pq}-v_p),\qquad
 H_{pq}=\widehat G_{pq}-v_p-c_q\ge0 .
\]
The code checks all entries for nonnegativity. A source with current cost \(d_p+v_p\) cannot decrease any target whose reduced minimum is already at most this cost. The blocked transition uses this fact, and adds \(c_q\) back on completion. The endpoint profile can also use \(\widehat G_{pq}\ge v_p+c_q\) and its reflection. For a path encoded by its outgoing first group \(k\), store \(-v_k\) and \(c_k\), then combine the two columns in both opposite pairings at the crossed inner square.

## Common frame intervals and further refinement

A surviving outer state stores intervals for its shifted frame relative to all three inner frames. Represent the inner frames on one lift beginning with inner zero. If slot \(m\) lies in gap \(f\), let \(d\) be the difference of \(m\) and the first slot of the gap starting at inner \(j\), modulo eight. The initial lower and upper bounds relative to inner \(j\) are
\[
 F_d(j,p)+v_p-D[f<j],\qquad D[f\ge j]+v_p-F_{7-d}(\bar j,\bar p).
\]
The earlier slot propagation can only tighten these. For each neighboring pair of slots the shifted edge lower bound is imposed on all three intervals simultaneously, subtracting \(D\) on the final step back to slot zero. If no source is compatible, discard the target. Otherwise take the interval hull over the compatible sources. Repeat in reverse and intersect with the current three inner frame differences, updating these differences by the corresponding interval hulls. Direct separating-axis checks can tighten either end at the six outer slots adjacent to an inner square. When a group is expanded, each of its fine states inherits the shifted intervals with total offset \(v_p+e_a\), and subsequent propagation uses the fine graph.

An iteration limit, a size threshold or a failed sufficient test for exclusion always leaves a possibility active. Grouping the parents of a level into batches only partitions the search. Cached rows of \(F\) are reused solely for identical raw boxes with an unchanged outer graph and radius.


## Additional separable lower bounds

For any nonempty set of witness columns \(W\) and potential \(v\), define
\[
 A_p=\min_{q\in W}(\widehat G_{pq}+v_q),
 \qquad B_q=\min_p(\widehat G_{pq}-A_p).
\]
Then \(\widehat G_{pq}\ge A_p+B_q\) for **every** pair, including columns outside \(W\). The two profile columns for a first state \(k\) are \(A_{\bar k}\) and \(B_k\). As before, one takes the maximum of the two cross-pairings of the incoming and outgoing profiles. The witness sets use coarse center-angle bands. Their membership has no special geometric meaning.

When propagating the fine graph one can absorb the final frame potential into the graph entries and saturate the resulting nonnegative entries above at 65535. Nonnegativity is checked before conversion. For each destination, store the minimum of each 32-column block. For each currently available source block, take the minimum over its candidates for each of the three relative-angle lower bounds. Adding the block minima gives simultaneous lower bounds on every transfer from that block. A block can be skipped if a component already exceeds the corresponding admissible upper limit, or if no component can improve the existing candidate minima after intersection with the target's prior lower bounds. The reverse transfer uses exactly this calculation on reflected states and negated upper bounds.

## Adaptive rectangular subdivision

An active inner rectangle may be bisected in just one coordinate, with the other range retained in full. In particular the parallel and tilted stresses both leave the second coordinate of the first inner center with zero or very small net coefficient. For the parallel stress the horizontal coordinate of the third inner center has the same feature, with a quarter turn in the input frame for the reflected near-diagonal branch. These heuristics select a subdivision direction only. Stage 4 stops after this partial subdivision because the resulting cover is empty. The algorithm takes every indicated Cartesian product of daughters. A search ending at any of these passes certifies exclusion only if every product has been rejected.


## Caching previous supporting states

For a fixed destination of a fine transfer, the procedure may try before the block scan up to three source states that previously supplied the three best relative-angle bounds for this destination. It can also try the corresponding states of the immediately preceding destination. These are only search hints. Each source index is checked against the current source list, and each value is recomputed using the current intervals and current graph entry. When all three minima are already at most the corresponding prior lower bounds of the destination, further improvement has no effect. Otherwise the full block test proceeds with the new minima. No search decision uses an unchecked cached value.

At the earlier single-gap transfer, the exact minimum may similarly be replaced by a very weak lower bound once the scanned source realizes a value that cannot raise either a target endpoint or the two-gap sum. All that is used in this case is a lower bound. The program uses the reflected transpose of the graph when reading a column, from the identity \(G_{pq}=G_{\bar q,\bar p}\).

## Finite conclusion

For a putative packing, fix its weak center order and one admissible principal frame for each square. Reflect once if required for the sign of \(y_B\). At the root its three centers belong to some enumerated product. On subdivision, at least one child still contains each actual center. The true outer states obey the directed bounds, since all uses of a minimum range over a set containing the true choice. Every interval update retains the actual lift if it was present before that update. A domain size cutoff leaves a product active and never rules it out.

At a stress test the projected centers and the true signed angles lie in the input enclosures. The [section argument](STRESS.md), [tilted argument](TIE224.md) and [relative-angle refinements](SLOPE224.md) establish the necessary nonnegative weighted sums. The tests discard a product only for a strictly negative upper estimate on such a sum. Hence any packing in this branch must survive all four stages in some final product. The verified empty cover excludes that possibility.
