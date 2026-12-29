## Independent verifier

Run the following from this directory.

~~~text
python -I -B annulus-independent.py
~~~

No module or precomputed node from the primary method is used. This verifier replaces the logarithmic moment recurrence by a 24-point Gauss–Legendre rule, regenerates all angular root brackets and uses a different adaptive subdivision. It verifies the same analytic continuation inequalities, the endpoint scaled boxes, and the base cone. The printed decimal labels are truncated diagnostics. Integer inequalities determine all acceptances.

The original run gave 3420 intervals and 267 step reductions. The second run accepted 2801 intervals with 120 step reductions. Its smallest strict margin among the seven continuation inequalities was greater than \(1.47\cdot10^{-11}\). At the base the two roots were bracketed around \(0.40601726257829374\) and \(0.42474828516385729\). Both results lie strictly inside the paper's brackets.

### Quadrature bound

For \(.869\le r<.96\), set \(h=-\log r\). For \(x\in[0,.786]\) use the complex disk
\[
 |z-x|\le \rho_x=\tfrac34\sqrt{x^2+.04^2}.
\]
Both factors of \(d(r,z)^2=(1-e^{-h+iz})(1-e^{-h-iz})\) are nonzero on this disk. Indeed for \(\xi=-h\pm iz\) one has
\[
 |\Re\xi|<.75,\qquad |\Im\xi|<1.4,\qquad
 |\xi|\ge\sqrt{x^2+h^2}-\rho_x\ge.01 .
\]
The identity
\[
 |1-e^\xi|
 =2e^{\Re\xi/2}\sqrt{\sinh^2(\Re\xi/2)+\sin^2(\Im\xi/2)}
 \ge (2/\pi)e^{-.375}|\xi|>.4|\xi|
\]
gives \(.004<|d|<3\) for the analytic square root agreeing with the real positive one. Thus \(d,\ (r-\cos z)/d,\ 1/d\) are bounded in modulus by 1000. Cauchy's inequalities apply at the real abscissae.

For a panel of length \(W\) starting at \(a_0\), the breakpoints ensure \(W\le(5/8)\sqrt{a_0^2+.04^2}\). Consequently \(W/(2\rho_x)\le5/12\) throughout the panel. The Gauss error is at most
\[
 1000W\frac{2^{2n}(n!)^4}{(2n+1)((2n)!)^2}
 \left(\frac5{12}\right)^{2n}<10^{-29} W,\qquad n=24 .
\]
For a direct derivation, subtract the Hermite polynomial interpolating values and derivatives at the \(n\) nodes. The interpolation error is bounded by the maximum \(2n\)-th derivative divided by \((2n)!\), times the squared monic nodal polynomial. The polynomial part is integrated exactly by Gauss quadrature. On \([-1,1]\) the monic polynomial is \(2^nP_n/\binom{2n}{n}\) and its squared norm is \(2^{2n+1}(n!)^4/((2n+1)((2n)!)^2)\) by Legendre orthogonality. Scaling to a panel and applying Cauchy's inequality gives the displayed estimate.

### Integer rounding and guards

Use \(S=10^{48}\). Positive roots of \(P_{24}\) are enclosed by exact sign changes at consecutive ticks of \(1/S\). Twelve positive disjoint brackets and their reflections account for all roots by degree. Interval Horner bounds the exact weights
\[
 w_i=\frac{2(1-x_i^2)}{24^2 P_{23}(x_i)^2}
\]
within \(10^{-35}\) of the retained lower endpoints, with the bound tested in integers. This weight formula follows from the standard Gauss–Legendre formula and \((1-x^2)P_n'=n(P_{n-1}-xP_n)\).

The Machin sum bounds the stored value of \(\pi\) within \(1000/S\), allowing all 40 truncations per series. Sines and cosines use degree 57 Taylor polynomials with remainder below \(1/S\) on \([-1.4,1.4]\). In each term recurrence the initial factor is at most \(1.4^2/2<1\), and subsequent factors are less than \(1/5\). The sum of the individual rounding errors is less than \(60/S\). A mapped node moves by at most \(2/S\). The evaluation from \(d^2=(1-r)^2+2r(1-\cos t)\), using \(d>.04\), then gives errors below \(2000/S,\ 10^5/S,\ 2\cdot10^6/S\) for \(d,b,1/d\) respectively. Together the abscissa, weight and summation errors are below \(10^{-30}\) per integral. Thus \(2\cdot10^{-29}\) covers each integral including quadrature and the rounded upper angle \(a=\pi/4\).

The two signs bracketing the median have a guard \(10^{-28}\). The resulting midpoint is within \(5\cdot10^{-27}\) of \(u\). In \(I(u),m,H\) this contributes at most \(2\cdot10^{-26}\) by the Lipschitz bounds in the radius. The node sign and continuation guards are \(10^{-25}\) apart from the explicitly budgeted width of the \(T\) bracket. The high and low node half-widths are \(10^{-20}\) and \(10^{-12}\). For the mass sign at the latter bracket, the former bracket costs at most \(4\cdot10^{-20}\) since \(|G_t|=|F_w-H|<4\). The elementary expressions compared at the continuation corners have rounding errors orders of magnitude below \(10^{-25}\). Radii and tested angular bracket endpoints are exact ticks. The base cone uses monotonicity of \(F_v,d,\sin,\cos\) on their respective short brackets.

### Independent median endpoint bounds

The second derivative at \(u\) is evaluated from the same integration-by-parts identity as the paper, using the new quadrature. The function \(\int_0^a1/d\,dt-\sin a/(r d(r,a))\) has derivative of magnitude less than 2000 on the tip interval by \(d>.04,\ d(r,a)>.7\). Its error from midpoint rounding is below \(10^{-22}\). The test for \(|I'''|q<.00136\) leaves an extra \(10^{-12}\) allowance, sufficient also for the midpoint error in \(q=u-r_t\).

For \(F_g\), each partial derivative of \(F_{g,r}\) is bounded in magnitude by \(1/d+1\), and those of \(F_{g,t}\) by \(1/d+2\). This follows by differentiating the distance to a fixed point in polar coordinates, using that the Hessian of Euclidean distance has operator norm \(1/d\). On the high tip box \(d>.7\) by its angle and radius. The Manhattan radius of that box is less than \(1.58\cdot10^{-6}\), so the two derivative enclosures use center values enlarged by \(4.1\cdot10^{-6}\) and \(5.7\cdot10^{-6}\). On the left box \(d>.04\) and its Manhattan radius is less than \(1.313\cdot10^{-6}\). Both derivative enclosures there use \(45\cdot10^{-6}\). These margins include all midpoint and evaluation rounding. The final ratio tests are multiplied through by denominators of known sign. No value at an unverified radial mesh point is substituted for a whole interval.
