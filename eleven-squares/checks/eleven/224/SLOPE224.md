# Relative-angle bounds for the two 224 contact graphs

The optional tests in `slope224.hpp` and `skew224.hpp` strengthen the contact inequalities of [STRESS.md](STRESS.md) and [TIE224.md](TIE224.md). The arguments below use the same directed rows and force weights. A contact inequality is used only when the separating-axis checks have verified that it applies.

## Using relative intervals

The three common anchors give three bounds on each difference of frame angles. Intersect these with the difference of the two absolute intervals. For the skew graph subtract the difference of the nominal angles as well. Each angular term now has upper bounds \(p t\) for \(t\ge0\) and \(q t\) for \(t\le0\), where \(t=\delta_i-\delta_j\in[-M,P]\) with \(M,P\ge0\). The two slope estimates can use different maximum deviations \(P\) and \(M\). The separating-axis tests use the interval before it is enlarged to contain zero.

For every real \(c\) the angular term is bounded above by
\[
 c t + D(c),\qquad
 D(c)=\max\{0,\ P(p-c),\ M(c-q)\}.
\]
Indeed, on either half-interval subtract \(ct\) from the linear estimate and maximize at an endpoint. There is no requirement that \(p\le q\). A sign which cannot occur may use any slope, since then its factor \(P\) or \(M\) is zero.

Choose \(c_e\) so that the outgoing and incoming sums agree at every vertex. Then \(\sum_e c_e(\delta_i-\delta_j)=0\). It suffices to add the sum of the costs \(D_e(c_e)\) to the angle-independent part of the stress. The code minimizes this addition over a bounded integer family of such choices. Any member of the family gives a valid bound, so no claim about the unrestricted optimum is needed.

## Evaluating the costs

For \(p\le q\) the breakpoints of \(D\) are \(p,q\). For \(p>q\) and \(P+M>0\) there is a single breakpoint at \((Pp+Mq)/(P+M)\). On the integer grid, include the two neighboring integers in this latter case. A reversed edge uses \(D(-c)\). The sum along a path with a common coefficient therefore has nondecreasing integer forward differences which are constant on a short list of runs. For a sum with the same argument, add the differences point by point. For
\[
 (A\mathbin\Box B)(s)=\min_{u+v=s}\bigl(A(u)+B(v)\bigr),
\]
merge the two sorted lists of differences. Starting at the sum of the left endpoints, each unit increase of \(s\) takes the next cheapest increment of either list. Because the increments in each list are nondecreasing, all the increments chosen from each list are a prefix. Hence these sums attain the stated minimum. The final pointwise sum stops decreasing at its first nonnegative difference.

For the parallel graph use the letters of [STRESS.md](STRESS.md). The three expressions with common argument \(s\) are

* The infimal convolution of paths \(BHG\) and \(BDCG\).
* The infimal convolution of paths \(GAJE\) and \(GIE\).
* The path \(EKFB\).

The first four path coefficients lie in \([-B,B]\) with \(B=100000\), and the last is \(s\in[-2B,2B]\). These are three successive directed stages \(B\to G\to E\to B\), with conservation at all vertices.

For the skew graph use site indices of [TIE224.md](TIE224.md) and \(B=500000\). The successive stages are \(10\to3\to7\to10\).

* The first stage splits its coefficient between \(10,0,3\) and \(10,1,2,3\).
* The second splits between \(3,4,5,7\) and \(3,6,7\). On the latter path, the coefficient from 3 to 6 splits between the flat row from 6 to 7 and the reversed angular order row from 7 to 6.
* The final stage takes the path \(7,8,9,10\).

The two coefficients after either main split lie in \([-B,B]\). The additional split between the two 6-to-7 rows uses \([-B/2,B/2]\) for each. Thus all three stages have the same domain \([-2B,2B]\).

## Supports restricted by the local boxes

To bound \(g\cdot u\), change the signs of the two center coordinates to match \(g\), and add \(1/2\) to each. The resulting point \((X,Y)\) is a corner in a reflected frame, so \(X^2+Y^2\le R^2\). With \(a=|g_x|,b=|g_y|\), maximize \(aX+b\sqrt{R^2-X^2}\) on the known interval for \(X\). When the tangent point \(Ra/\sqrt{a^2+b^2}\) is outside this interval, the nearer endpoint suffices by concavity. Repeat with the coordinates interchanged. Subtract \((a+b)/2\) and take the smallest of these upper bounds, the prior wall bound and the box bound. Zero force uses zero directly. The integer table for the square root uses upward rounding with an extra denominator 4096. The tangent comparison uses only squares and signs.

## Sharing one support among flat rows

For a vertex \(i\) of the parallel graph put \(d_i\) equal to its degree. Allocate \(1/d_i\) of \(g_i\cdot u_i\) and its support bound \(H_i\) to each incident row. For one row let \(m\) be its transverse unit vector, \(w\) its weight. Either admissible separating axis uses a transverse term from one endpoint, say \(i\). For that endpoint use the combined expression
\[
 d_i^{-1}g_i\cdot u_i+w\big((m\cdot u_i)\sin t-\tfrac12|\sin t|\big).
\]
For the other endpoint retain its ordinary share of the support bound. For either sign use the chord construction of [TIE224.md](TIE224.md), now on the support of \(g_i+d_i w\eta m\) minus \(d_iw|\eta|/2\). The two trial values of \(\eta\) have that sign and magnitudes given by the lower bound on the sine at the interval end and the upper bound on its radian measure. On each fixed sign the absolute-value term is linear, so the endpoint estimate follows by convexity. The code rounds the coefficient of \(m\) down to an integer and charges the nonnegative remainder at the upper transverse coordinate. Add the chord bound on the cosine loss before dividing by the endpoint angle and restoring the factor \(1/d_i\). Maximize over the two possible separating axes and take the better of this result and the ordinary interval estimate. Both use the same constant \(H_i/d_i\), so the resulting inequality can be summed over all rows.
