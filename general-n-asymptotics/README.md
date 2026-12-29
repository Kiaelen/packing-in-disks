# Unit squares at large scale

**Research drafts · 29 December 2026** · [中文摘要](SUMMARY-zh.md) · [Checks and reproduction](VERIFY.md) · [Literature and search limits](PRIOR.md)

How many closed unit squares with disjoint interiors fit into a disk of radius $R$? Write $M(R)$ for this number, $W(R)=\pi R^2-M(R)$ for the unused area, and $R_n$ for the smallest radius accommodating $n$ squares. Individual rotations are allowed unless specified.

## What the drafts report

| Setting | Result in this snapshot | Arguments and scope |
| --- | --- | --- |
| Free rotations | $0.40230088\le\liminf W(R)/R\le\limsup W(R)/R\le2.697665828$ | [Orientation lower bound](continuum/fourfold.pdf) and [packet construction](construction/packets.pdf) use finite integer computations. |
| All squares parallel, arbitrary translations | $W_\parallel(R)=3R+o(R)$ | [Parallel theorem](parallel/unified.pdf) uses directional counting, phase laws, a tangent half-plane and a projection inequality. This is a mathematical proof draft. |
| Any two different prescribed orientations | $\limsup W_\theta(R)/R\le3-10^{-6}\sin^6\theta$ for $0<\theta\le\pi/4$ | [Two angles](prescribed/pair.pdf) gives an elementary construction. Comparing to all translates uses the parallel theorem. |
| A fixed planar convex body $K$ | $W(tK)=o(t)$ exactly for rectangles. Otherwise $W(tK)=\Theta_K(t)$. | [Boundary directions](convex/boundary.pdf) gives geometric bounds in terms of the enclosing rectangle and boundary angles. |
| A strictly convex $K$ | For full projection widths $A,B$ along fixed axes, the parallel coefficient is $\min(A,B)+\max(A,B)/2$. | [Parallel theorem](parallel/unified.pdf). [Boundary replacement](resonance/second.pdf) shows that one additional direction, chosen from any dense set, improves the best single orientation. |
| Free rotations with horizontal cuts at integer spacing $H$ | A boundary integral gives the limit when $H\to\infty$ and $H=o(R)$. | Read [cell formula](construction/cells.pdf), [extension](construction/extension.pdf), then [finite boundary strips](construction/strips.pdf). Every square must stay between two successive cuts. |

These estimates imply

$$
 \frac{m}{6}\le\liminf_n(R_n-\sqrt{n/\pi})
 \le\limsup_n(R_n-\sqrt{n/\pi})\le\frac{2.697665828}{2\pi},
 \qquad m=0.38416904490174\ldots .
$$

The endpoints are about 0.06402817 and 0.42934685. The parallel correction tends to $3/(2\pi)$, about 0.47746483. The comparison implies that a free optimum has at least $(0.302334172-o(1))R$ squares outside any one orientation. The two-angle proof and this last conclusion do not require guessing the structure of a free optimum.

**Open in these drafts.** We do not know whether $W(R)/R$ converges for free rotations, what its sharp coefficient is, or whether the cut constraint can be removed without changing its limit. The large additive terms in the constructive bounds make them unsuitable for estimating small cases.

## What the continuum model computes

Measure an angular difference modulo a quarter-turn. Charge each interface its length times that difference, and charge the boundary for a mismatch with its normal. The [fourfold paper](continuum/fourfold.pdf) obtains $2\pi m=2.41380529839\ldots$ on the unit disk by joining four circular arcs to their geometric medians. The transfer to packings loses a factor of six. **The number 2.4138053 is the continuum infimum. It is not a packing coefficient.** The construction with a second direction changes only a bounded boundary layer for fixed angle. Thus sequences with the same limiting bulk orientation can have different first-order costs.

The preliminary [turning and transport note](transport/turning.pdf) recasts this continuum problem as transportation of boundary curvature with signed integer defects. It gives a reduction to at most ten unit defects, an ordered tree recursion for polygonal data and a regular pentagon requiring a negative defect. This last note has had less review than the main comparison.

## Additional structure and status

The [disk phase supplement](parallel/interface.pdf) studies the grid phase at optimal first-order parallel loss. The [general phase supplement](parallel/profiles.pdf) is **provisional**, with no independent mathematical review or dedicated general-profile test. Neither supplement is used in the main parallel theorem. Each PDF has a same-name TeX source in its directory. The source folders include the required local inputs.

Kiaelen is the project maintainer. OpenAI Codex agents carried out the mathematical development, computational checks and drafting under human direction. There are no individually named paper authors. These are working manuscripts. No external peer review, Lean verification, official certification or priority determination is claimed. Finite checks address only the stated computations. This snapshot concerns large-scale packing and does not revise the separate proofs for ten, eleven or twelve squares.
