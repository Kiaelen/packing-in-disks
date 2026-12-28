# A cross-section bound for enclosures of tilted squares

Each of the eleven squares is supplied with its own coordinate and angle enclosure. The integer weights and initial section locations are fixed numerical choices. The check only needs the stated inequalities and makes no assumption of parallel orientations.

## Input and sign convention

Use [brgeo.hpp](../brgeo.hpp) with denominator \(N=8192\), [angles.hpp](../angles.hpp) and [stress.hpp](stress.hpp). Initialize the angle enclosures by `cert::init_trig()` in [driver.hpp](driver.hpp). The following example describes the calling convention.

```cpp
const cert::sections::Stress stress(221400000);
cert::sections::Pattern z;
for (int i=0; i<11; ++i) {
    for (const auto& v : candidates[i]) {
        z[i].add(v.localBox, v.angleLower, v.angleUpper);
    }
}
bool impossible = stress(z);
```

A positive return certifies exclusion. The radius supplied to the constructor is in units of \(10^{-8}\). Angles are in units of \(1/1024\) degree. A box describes the center in the square's own frame, and the two angles bound this frame relative to the same reference direction for every square. Each frame can be shifted by a whole number of quarter turns when its local coordinates are rotated oppositely. This operation preserves both the square and its center. The code chooses such representatives and takes interval hulls.

In the \(224\) application the reference direction is \(\alpha_A+\pi\) for the first inner frame angle \(\alpha_A\). The three inner frames are numbered \(0,1,2\), and the eight outer frames \(0,\ldots,7\) in cyclic order starting immediately after inner frame zero. The stress labels \(A,\ldots,K\) correspond respectively to outer \(2,7,1,0,4,6\), inner \(1,0,2\), and outer \(3,5\). These labels only assign the trial inequalities. The code checks their hypotheses separately for every product.

## One section

In a common frame let \(n\) be a positive coordinate axis and \(m\) its counterclockwise quarter turn. On a directed step \(i\to j\), choose a line \(m\cdot z=p\). Write \(z_i=Q_{\theta_i}u_i\), where \(u_i\) is the center in its own square frame, and \(Q_\theta\) denotes rotation by \(\theta\). Write \(h_i=\sec\theta_i,\ \tau_i=\tan\theta_i\).

The line meets the two opposite faces with normals \(\pm Q_{\theta_i}n\) whenever
\[
 |p-m\cdot z_i|\le (\cos\theta_i-|\sin\theta_i|)/2 .
\]
On this line the section has midpoint coordinate \(h_i n\cdot u_i-\tau_i p\) and half-length \(h_i/2\). The midpoint is also \(n\cdot z_i-\tau_i(p-m\cdot z_i)\). The test uses \(|\theta_i|\le12^\circ\), verifies \(|\tau_i|<1/4\), and requires \(n\cdot (z_j-z_i)\ge 1/4\). Hence the two section midpoints are strictly ordered. For a zero angle the integer trigonometric lower bound for the cosine at zero is strictly below one, so the checked section is off the parallel boundary. For a nonzero angle its relative interior lies inside the square, including the case of a section through a vertex. Disjoint interiors imply
\[
 h_j(n\cdot u_j-1/2)-h_i(n\cdot u_i+1/2)
       +p(\tau_i-\tau_j)\ge0. \tag{1}
\]

## Summing with integer weights

The following weights apply to each step of its path. Different steps may have different section lines.

| Axis | Path | Weight |
|---|---|---:|
| \(x\) | \(B,H,G,A\) | 19048 |
| \(x\) | \(D,C\) | 4050 |
| \(x\) | \(F,K,E\) | 16324 |
| \(y\) | \(D,B\) | 4993 |
| \(y\) | \(B,F\) | 11545 |
| \(y\) | \(A,J,E\) | 11317 |
| \(y\) | \(C,G,I,E\) | 14291 |

Let \(g_i\) be the sum of incoming \(w n\) minus the sum of outgoing \(w n\). Let \(m_i\) be the total incident weight, and \(\mu_i\) the sum of outgoing \(w p\) minus the sum of incoming \(w p\). In the square's own frame, the corner with signs matching \(g_i\) lies in the disk of radius \(R\). Cauchy–Schwarz therefore gives
\[
 g_i\cdot u_i\le R\|g_i\|_2-\tfrac12\|g_i\|_1 .
\]
One can also bound \(g_i\cdot u_i\) directly using the input box, and take the smaller bound. If \(C_i\) denotes this bound minus \(m_i/2\), the sum of (1) necessarily satisfies
\[
 0\ \le\ \sum_{i=1}^{11}\big(C_i\sec\theta_i+\mu_i\tan\theta_i\big). \tag{2}
\]
The code bounds the right side from above on the given angle intervals. A strictly negative upper bound excludes the entire product.

The possible values of \(p\) are intersected over both endpoint boxes. The initial choices are clipped to these intervals. The bound depends piecewise linearly on each \(p\) through the two affected coefficients \(\mu_i,\mu_j\). Trying the interval ends and the two torque zeros, rounded to neighboring grid points, can improve the certificate. Any choices in the intervals are valid. A common rotation of all reference axes changes the admissible intervals and may improve the bound as well.

All section positions and centers have denominator \(N\). The code rounds the length term \(NR\|g_i\|_2\) upwards by squaring integer bounds in 128-bit arithmetic. Trigonometric values have denominator \(10^9\), and the secants and tangents have denominator \(10^6\) with directed rounding. The integer weights need no algebraic identities or optimization guarantee.


## Refinement by angle layers

`pressure.hpp` uses the same section equations, but picks the line on each edge according to the sign of \(\tau_i-\tau_j\). With common admissible interval \([L,U]\), the upper estimate on the sum uses \(L\) when the difference is nonnegative and \(U\) otherwise. For a given placement the sign is fixed, so that particular line can be used.

Sometimes a common admissible interval is unnecessary. Write \(\Delta_n,\Delta_m\) for the two center-difference components in the common frame. If
\[
 |\Delta_m|+|\Delta_n|\max_s|\sin\theta_s|<1
\]
for the endpoints \(s=i,j\), neither transverse edge normal can separate the two inscribed radius-\(1/2\) disks. Both forward projections have positive sign because \(\Delta_n\ge1/4\) and \(|\tan\theta_s|<1/4\). Thus some facing side supports the other square on its far side. If the source side is such a support, the left hand side of (1) is nonnegative when \(p\) is the transverse coordinate of either endpoint of the target facing side. If the target side supports instead, the same is true for either endpoint of the source facing side. The transverse coordinates of those two segments are
\[
 m\cdot z_i+\tfrac12\sin\theta_i\ \pm\tfrac12\cos\theta_i,
 \qquad
 m\cdot z_j-\tfrac12\sin\theta_j\ \pm\tfrac12\cos\theta_j.
\]
Take \(L\) an upper bound for both lower coordinates and \(U\) a lower bound for both upper coordinates. When \(\tau_i-\tau_j\ge0\), substituting \(p=L\) in (1) dominates the value at the relevant lower endpoint. For a negative slope difference \(p=U\) dominates the value at the relevant upper endpoint. In this case \(L\le U\) is unnecessary.

For each node bound \(C_i\sec\theta_i=C_i\sqrt{1+\tau_i^2}\) above by an affine function of \(\tau_i\). When \(C_i\ge0\), choose any slope and maximize the residual at the two endpoints by convexity. When \(C_i<0\), the inequality \(\sqrt{1+\tau_i^2}\ge \cos t+\tau_i\sin t\) gives the desired affine majorant after multiplication by \(C_i\). The code takes \(t\) near the center of the interval. It charges the error from integer rounding of the slope using \(|\tau_i|<1/4\).

The sum of the signed edge terms and the linear node terms is bounded by the height-layer calculation described in [TIE224.md](TIE224.md), now with tangents as heights. In each layer the selected nodes contribute their respective linear coefficients. The smallest layer endpoint times the sum of these coefficients is added separately.

## Refinement using the local separating axes

`flat224.hpp` uses the flat-row bounds of [TIE224.md](TIE224.md) with all nominal angles zero, the same thirteen directed edges as above, and a direct bound on their weighted sum of local coordinate differences. For each slope pair \(p_e,q_e\), if \(p_e\le q_e\), any single slope in \([p_e,q_e]\) is an upper bound for both signs. Should one find a selection with zero total incidence at every node, the angular sum is at most zero. Write \(u,v,w,x,y\) for the selected weighted slopes on the paths \(BHG, GAJE, DCG, BFKE, GIE\), and use \(-w\) for \(DB\). Conservation is equivalent to \(u+w=-x=v+y\). After intersecting the slope intervals along each path this is a test for a common point of three intervals.

If this test is inconclusive the program uses the full layer bound. Once membership of \(B,G,E\) is chosen, the five chains \(BHG, BDCG, GAJE, GIE, BFKE\) have disjoint internal vertices. For each chain a two-state dynamic program computes its maximum layer weight for fixed endpoint bits and the forced internal bits. Trying the eight endpoint choices thus gives the same upper bound as trying all subsets of the eleven vertices. A looser first check permits every subset over the full height range.


For the local-axis version there is an additional way to bound an angle difference. A candidate frame can be measured relative to any of the three inner frames. Store all three relative intervals, using the same quarter-turn representative for a given candidate in all three. For each directed pair, subtract the two intervals relative to each common inner frame and intersect these bounds. They enclose the same angle difference. The resulting smaller interval may be used for the separating-axis tests and the separate positive and negative slope estimates. A sign which the interval excludes may be assigned any slope, since its contribution is never used at an actual placement. For a zero angle difference both contributions are zero.
