# Packing in disks

[**English guide**](guide/README.md) · [**中文导读**](guide/zh.md) · [**Certificates and records**](VERIFICATION.md#certificates-and-records) · [**Lean proofs**](https://github.com/Kiaelen/packing-in-disks-lean#choose-a-project) · [**General n**](#arbitrary-numbers-of-pieces) · [**Reproduction**](VERIFICATION.md#reproducing-the-papers) · [**Prior work**](PRIOR-WORK.md)

How small can a disk be if it must hold a given number of unit squares or regular hexagons? Each piece may translate and rotate independently. Boundary contact is allowed. At the smallest radius, some packings still have room to move.

![Five optimal packings at the same scale. Gold marks the six movable squares in the ten-square case and the single slider in the eleven-square case. The other three arrangements are rigid.](.github/packings.svg)

Gold marks the squares whose centers can vary after fixing a common frame. On the right, the dashed pentagon connects the **centers** of five regular hexagons.

[**Interactive gallery · Five optimal packings**](https://kiaelen.github.io/packing-in-disks/) · [**全部构型 · 中文互动图解**](https://kiaelen.github.io/packing-in-disks/#zh/home)

Compare all five constructions at one scale. Play the sliding motions, mark the vertices on the rim, or [start with the area bound](https://kiaelen.github.io/packing-in-disks/#home/guide). The bilingual proof explorer has 27 worked steps, each with a question, a solution and links to the argument in the paper.

[Three geometric experiments](https://kiaelen.github.io/packing-in-disks/#home/tools) · [Papers and verification](https://kiaelen.github.io/packing-in-disks/#home/library) · [从面积下界开始](https://kiaelen.github.io/packing-in-disks/#zh/home/guide) · [三个几何小实验](https://kiaelen.github.io/packing-in-disks/#zh/home/tools) · [论文与核验](https://kiaelen.github.io/packing-in-disks/#zh/home/library)

| Shape | English stories | 中文故事 |
| --- | --- | --- |
| Regular hexagons | [Four · Sides and tips](https://kiaelen.github.io/packing-in-disks/#hexagons/4) · [Five · The hidden pentagon](https://kiaelen.github.io/packing-in-disks/#hexagons/5) | [四块 · 平边与尖角](https://kiaelen.github.io/packing-in-disks/#zh/hexagons/4) · [五块 · 藏起来的正五边形](https://kiaelen.github.io/packing-in-disks/#zh/hexagons/5) |
| Squares | [Ten · Six sliders](https://kiaelen.github.io/packing-in-disks/#story/10) · [Eleven · Four tilted tiles](https://kiaelen.github.io/packing-in-disks/#story/11) · [Twelve · A rigid cross](https://kiaelen.github.io/packing-in-disks/#story/12) | [十块 · 六块能动](https://kiaelen.github.io/packing-in-disks/#zh/story/10) · [十一块 · 四块微斜](https://kiaelen.github.io/packing-in-disks/#zh/story/11) · [十二块 · 唯一的十字](https://kiaelen.github.io/packing-in-disks/#zh/story/12) |

**Complete proof guides** · [Four hexagons](https://kiaelen.github.io/packing-in-disks/#hexagons/proof/4/guide) · [Five hexagons](https://kiaelen.github.io/packing-in-disks/#hexagons/proof/5/guide) · [Ten squares](https://kiaelen.github.io/packing-in-disks/#proof/10/guide) · [Eleven squares](https://kiaelen.github.io/packing-in-disks/#proof/11/guide) · [Twelve squares](https://kiaelen.github.io/packing-in-disks/#proof/12/guide)

**完整证明导读** · [四块正六边形](https://kiaelen.github.io/packing-in-disks/#zh/hexagons/proof/4/guide) · [五块正六边形](https://kiaelen.github.io/packing-in-disks/#zh/hexagons/proof/5/guide) · [十块正方形](https://kiaelen.github.io/packing-in-disks/#zh/proof/10/guide) · [十一块正方形](https://kiaelen.github.io/packing-in-disks/#zh/proof/11/guide) · [十二块正方形](https://kiaelen.github.io/packing-in-disks/#zh/proof/12/guide)

Why must exactly four of the twelve square centers lie within one unit of the disk center? See how [two measures force the count](https://kiaelen.github.io/packing-in-disks/#proof/12/guide/2) and [one calculation covers a whole box](https://kiaelen.github.io/packing-in-disks/#proof/12/guide/4/9). Use **TeX** beside a displayed equation to copy its LaTeX source. The formulas render locally.

十二块正方形中，为什么恰有四个中心离圆心不超过一？可以先看[两个测度怎样把数量夹住](https://kiaelen.github.io/packing-in-disks/#zh/proof/12/guide/2)，再看[怎样从圆弧算出面积](https://kiaelen.github.io/packing-in-disks/#zh/proof/12/guide/3/3)，动手试试[一次计算怎样覆盖一整盒位置](https://kiaelen.github.io/packing-in-disks/#zh/proof/12/guide/4/9)。点击公式旁的 **TeX** 即可复制 LaTeX 源码。

Rotate a [separating line](https://kiaelen.github.io/packing-in-disks/#hexagons/5/mechanism), [try a different packing](https://kiaelen.github.io/packing-in-disks/#play/11), or follow the proof guides for [four](https://kiaelen.github.io/packing-in-disks/#hexagons/proof/4/1) and [five hexagons](https://kiaelen.github.io/packing-in-disks/#hexagons/proof/5/1), [ten](https://kiaelen.github.io/packing-in-disks/#proof/10/1), [eleven](https://kiaelen.github.io/packing-in-disks/#proof/11/1) and [twelve squares](https://kiaelen.github.io/packing-in-disks/#proof/12/1).

For a first derivation, [find the circle that gives two equal 45° arcs](https://kiaelen.github.io/packing-in-disks/#proof/10/2/derive). Then see [why two paths must agree on their shared squares](https://kiaelen.github.io/packing-in-disks/#proof/11/3/derive).

第一次读证明，可以先看[十块里的测试圆为什么选这个半径](https://kiaelen.github.io/packing-in-disks/#zh/proof/10/2/derive)，再试试[十一块里的区间覆盖](https://kiaelen.github.io/packing-in-disks/#zh/proof/11/3/derive)。

## From one square to twelve

The [illustrated guide](guide/README.md#one-through-nine) links to a proof for each of the first nine cases. It traces the three-square interval bounds of [Montanher and coauthors](https://doi.org/10.1007/s10898-018-0711-5), the [classifications through eight](https://vltanh.me/projects/lean4-squares-in-circles/) by The-Anh Vu-Le, and the [nine-square minimum](https://doi.org/10.5281/zenodo.25568852) by Roy Sadaka and Astra.

Why can ten squares slide in six ways, eleven in just one, and twelve in none? Start with [the geometry of a single square](guide/README.md#the-common-geometry), then compare [eight arcs that fill a circle](guide/README.md#ten-squares), [two paths that share four tiles](guide/README.md#eleven-squares) and [two radial measures that force the cross](guide/README.md#twelve-squares). The same guide covers [four and five regular hexagons](guide/README.md#regular-hexagons).

## Optimal packings

Each row gives the least radius for pieces of side one. At that radius the stated number of pieces is also the maximum that fits. The last column links to the full Lean proofs at fixed revisions.

| Pieces | Least radius | Optimal arrangements | Paper | Lean |
| --- | --- | --- | --- | --- |
| [10 squares](ten-squares/README.md) | $3/\sqrt{2}$ | All sides are parallel. Four corners are fixed and six centers move within explicit bounds. | [PDF](ten-squares/paper/main.pdf) · [TeX](ten-squares/paper/main.tex) | [5 results](https://github.com/Kiaelen/packing-in-disks-lean/blob/023ff11e537d44df9e47e0c500cb7f7f792ffcdf/ten/Solution.lean) |
| [11 squares](eleven-squares/README.md) | $2.21386684613328644884\ldots$ | One square can slide. Different heights give inequivalent packings. | [PDF](eleven-squares/papers/eleven/main.pdf) · [TeX](eleven-squares/papers/eleven/main.tex) | [10 results](https://github.com/Kiaelen/packing-in-disks-lean/blob/c7582e67144fba5b44701ab2a544cbd68bf09f8c/eleven/Solution.lean) |
| [12 squares](twelve-squares/) | $\sqrt{5}$ | A rigid four-by-four array with the four corners removed. | [PDF](twelve-squares/paper/main.pdf) · [TeX](twelve-squares/paper/main.tex) | [6 results](https://github.com/Kiaelen/packing-in-disks-lean/blob/fe2d078675de09ffbb34d5d1882f7af195ad4f2e/Solution.lean) |
| [4 regular hexagons](four-hexagons/) | $(21-\sqrt{145})/4$ | Two opposite pairs, one with sides facing out and the other with vertices facing out. | [PDF](four-hexagons/paper/main.pdf) · [TeX](four-hexagons/paper/main.tex) | [3 results](https://github.com/Kiaelen/packing-in-disks-lean/blob/fe2d078675de09ffbb34d5d1882f7af195ad4f2e/hexagons/Solution.lean#L130) |
| [5 regular hexagons](five-hexagons/) | $\sqrt{7/2+\sqrt{5}/10+\sqrt{3+6/\sqrt{5}}}$ | The centers form a regular pentagon. Each tile has a side facing out. | [PDF](five-hexagons/paper/main.pdf) · [TeX](five-hexagons/paper/main.tex) | [3 results](https://github.com/Kiaelen/packing-in-disks-lean/blob/fe2d078675de09ffbb34d5d1882f7af195ad4f2e/hexagons/Solution.lean#L157) |
<!-- Append new exact cases here. Update certificates in VERIFICATION.md only. -->

The twelve-square and both hexagon arrangements are unique up to rotation and relabelling. For eleven squares the decimal is truncated. The [exact value](https://github.com/Kiaelen/packing-in-disks-lean/blob/c7582e67144fba5b44701ab2a544cbd68bf09f8c/eleven/ElevenModel.lean) is the last coordinate of the unique solution of 26 equations in a specified rational box. The [comparison notes](eleven-squares/comparison/) explain how the paper and the formal proof describe the same optimum using different finite checks.

**Parallel squares.** Requiring all eleven squares to be parallel raises the minimum to about $2.21564940329524$. See the [parallel paper](eleven-squares/papers/parallel/main.pdf) and [algebraic checks](eleven-squares/checks/parallel/).

## Reading and checking the proofs

* **Start with a paper** using the PDF column. See [ten-square prior work and verification](guide/ten-evidence.md) ([中文](ten-squares/README.zh.md)) and [eleven-square reproduction](eleven-squares/README.md#reproduction-guide) for the accompanying computations.
* **Check a theorem** in the [Lean 4.37.1 repository](https://github.com/Kiaelen/packing-in-disks-lean#choose-a-project). The older Lean 4.24.0 folders here cover [construction and auxiliary inequalities for ten](ten-squares/lean/) and [an upper bound for eleven and grid results](eleven-squares/lean/). This repository also contains the earlier full proofs for [twelve squares](twelve-squares/lean/Twelve.lean), [four hexagons](four-hexagons/lean/FourHexagons.lean) and [five hexagons](five-hexagons/lean/FiveHexagons.lean).
* **Check a certificate** in the [verification record](VERIFICATION.md#certificates-and-records). It distinguishes the scope of each formal statement, signed radius certificate and public listing.

## Arbitrary numbers of pieces

* [Large-scale packing, 29 December 2026](general-n-asymptotics/) collects research drafts on parallel squares, free rotations, convex bodies and a continuum orientation model. The [Chinese summary](general-n-asymptotics/SUMMARY-zh.md) and [reproduction guide](general-n-asymptotics/VERIFY.md) separate the finite checks from the mathematical arguments. The sharp unrestricted coefficient remains open.

* [Algebraic grid bounds for squares](eleven-squares/papers/grid/main.pdf) gives two-sided bounds with continuous rotations. The [Lean statements](eleven-squares/lean/README.md) include the integer minimum, radius bounds and coordinate cutoff. [Example calculations](eleven-squares/checks/cells.py) are available separately.
* [Exact disk packing for a fixed family of convex polygons](eleven-squares/papers/exact/main.pdf) gives a theoretical algorithm with $2^{O(n)}$ bit complexity for a fixed finite family of rational polygons. Its proof and complexity analysis are in the [manuscript](eleven-squares/papers/exact/main.tex).
* The early exploratory notes treat [boundary waste](guide/waste.md) ([中文](general-n-probes/01-waste.md)) and [row packings](guide/rows.md) ([中文](general-n-probes/02-rows.md)). Run [probe.py](general-n-probes/probe.py) to compare row counts with a lattice calculation. The finite experiment does not establish an asymptotic bound.

<!-- Add future general-n research here. Separate new draft claims from formally checked results. -->

## Constructions and provenance

[Erich Friedman's square catalogue](https://erich-friedman.github.io/packing/squincir/) credits the ten- and twelve-square arrangements to Friedman (1997) and the eleven-square arrangement to Milan Kovacic (2006). His [hexagon catalogue](https://erich-friedman.github.io/packing/hexincir/) credits both hexagon arrangements to Maurizio Morandi (March 2026). [T.-A. Vu-Le's notes](https://github.com/vltanh/lean4-squares-in-circles/pull/12) give earlier reductions for ten squares and the classification with four prescribed corners. The [starting coordinates for eleven squares](https://github.com/Darkstorme697/PackingArena-Verify/blob/5b9f3a58bb93c87f344bbee1ffcfce59f6cd5ced/data/records/squincir/11.json) are credited to Yanis Gomes under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [search limits](PRIOR-WORK.md) and [prior work on ten squares](ten-squares/PRIOR.md).

The project maintainer is [Kiaelen](https://github.com/Kiaelen). OpenAI Codex agents searched prior work, devised the arguments, generated the formal proofs and checks, and wrote the manuscripts. Gemini agents contributed exploratory arguments, drafted the angular network section for eleven squares and reviewed manuscripts and implementations. Each paper describes its own provenance. The papers have no personal byline and are shared for review. They have not been submitted to arXiv. No priority or independent peer review is claimed. Specific earlier proofs, related results, mismatches between the stated and intended problems, and reproducibility issues are welcome in [Issues](https://github.com/Kiaelen/packing-in-disks/issues).

[Release history](https://github.com/Kiaelen/packing-in-disks/releases) · [28 December archive](https://github.com/Kiaelen/packing-in-disks/releases/tag/disk-squares-2026-12-28) · [29 December large-scale drafts](https://github.com/Kiaelen/packing-in-disks/releases/tag/general-n-2026-12-29)
