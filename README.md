# Packing in disks

We study how small a disk can contain freely rotating unit squares or regular hexagons with disjoint interiors. The [28 December 2026 release](https://github.com/Kiaelen/packing-in-disks/releases/tag/disk-squares-2026-12-28) collects five papers, three reproducibility bundles and their checksums. The [verification record](VERIFICATION.md) separates the conclusions supported by Lean from the arguments that use external computation.

## Ten and eleven unit squares

| Case | Result reported in the manuscript | Reproduce |
| --- | --- | --- |
| [Ten squares](ten-squares/paper/main.pdf) | The minimum radius is $3/\sqrt{2}$. Four corners are forced and the other six squares can move subject to explicit constraints. The capacity at this radius is ten. | [Source and finite checks](ten-squares/) · [Prior work](ten-squares/PRIOR.md) |
| [Eleven squares](eleven-squares/papers/eleven/main.pdf) | The minimum radius is approximately $2.21386684613328644884$. The optimal family has one free height. The paper gives quantitative stability bounds. | [Source and instructions](eleven-squares/) · [31-window computation](eleven-squares/233-supplement/) |
| [Eleven parallel squares](eleven-squares/papers/parallel/main.pdf) | With a common orientation the minimum radius is approximately $2.21564940329524$. | [Interval and algebraic checks](eleven-squares/checks/parallel/) |

The earlier Lean packages in this repository cover the [ten-square construction and auxiliary inequalities](ten-squares/lean/) and the [eleven-square upper bound and grid theorems](eleven-squares/lean/). For the full proofs see the separate [ten-square release](https://github.com/Kiaelen/packing-in-disks-lean/releases/tag/ten-squares-lean-v1.0.0) and [eleven-square project](https://github.com/Kiaelen/packing-in-disks-lean/tree/c7582e67144fba5b44701ab2a544cbd68bf09f8c/eleven). The [eleven-square comparison](eleven-squares/comparison/) relates the two coordinate systems and the distinct finite verifications.

## Arbitrary numbers of pieces

* [Large-scale packing, 29 December 2026](general-n-asymptotics/) collects research drafts on parallel squares, free rotations, convex bodies and a continuum orientation model. The [Chinese summary](general-n-asymptotics/SUMMARY-zh.md) and [reproduction guide](general-n-asymptotics/VERIFY.md) separate the finite checks from the mathematical arguments. The sharp unrestricted coefficient remains open.

* [Algebraic grid bounds for squares](eleven-squares/papers/grid/main.pdf) gives two-sided bounds with continuous rotations. The [Lean statements](eleven-squares/lean/README.md) include the integer minimum, radius bounds and coordinate cutoff. [Example calculations](eleven-squares/checks/cells.py) are available separately.
* [Exact disk packing for a fixed family of convex polygons](eleven-squares/papers/exact/main.pdf) gives a theoretical algorithm with $2^{O(n)}$ bit complexity for a fixed finite family of rational polygons. Its proof and complexity analysis are in the [manuscript](eleven-squares/papers/exact/main.tex).
* [Boundary waste](general-n-probes/01-waste.md) and [row packings](general-n-probes/02-rows.md) are exploratory notes in Chinese. Run [probe.py](general-n-probes/probe.py) to compare row counts with a lattice calculation. The finite experiment does not establish an asymptotic bound.

Earlier releases remain available for [ten squares](https://github.com/Kiaelen/packing-in-disks/releases/tag/ten-squares-v1.0.0) and [twelve squares](https://github.com/Kiaelen/packing-in-disks/releases/tag/twelve-squares-v1.0.0).

## Three results with complete Lean proofs

Each piece has unit side length and can translate and rotate independently. Boundaries may touch. For the three cases in the table, each optimum is unique up to a common rotation about the disk center and a permutation of the pieces. In each case the indicated number of pieces is the maximum at the optimal radius.

| Pieces | Least radius | Paper | Lean statements |
| --- | --- | --- | --- |
| Twelve squares | $\sqrt5$ | [PDF](twelve-squares/paper/main.pdf) · [TeX](twelve-squares/paper/main.tex) | [Twelve.lean](twelve-squares/lean/Twelve.lean) |
| Four regular hexagons | $(21-\sqrt{145})/4$ | [PDF](four-hexagons/paper/main.pdf) · [TeX](four-hexagons/paper/main.tex) | [FourHexagons.lean](four-hexagons/lean/FourHexagons.lean) |
| Five regular hexagons | $\sqrt{7/2+\sqrt5/10+\sqrt{3+6/\sqrt5}}$ | [PDF](five-hexagons/paper/main.pdf) · [TeX](five-hexagons/paper/main.tex) | [FiveHexagons.lean](five-hexagons/lean/FiveHexagons.lean) |

Erich Friedman found the [twelve-square arrangement](https://erich-friedman.github.io/packing/squincir/) in 1997. His [hexagon catalogue](https://erich-friedman.github.io/packing/hexincir/) credits both hexagon arrangements to Maurizio Morandi in March 2026. The arguments here establish the matching lower bounds and classify equality. See [prior work and search limits](PRIOR-WORK.md).

### Twelve squares

The reference array is a four-by-four grid without the corner cells. One radial measure forces four centers into the unit disk. A second measure supported inside the array gives sharp, distinct score minima for the two classes of cells. The formal interval proof checks 6,130 leaves.

For the [unit-disk problem P05](https://minmaxarena.com/en/problems/tilted-squares-in-circle/p05-n12-v2) we allow **unequal** side lengths. The greatest possible minimum side length is $1/\sqrt5$. Every side length must equal this number at an optimum. [DiskScore.lean](twelve-squares/lean/DiskScore.lean) proves both assertions and identifies the scaled array, including its interiors, under one common rotation and a permutation. [An integer construction](twelve-squares/checks/circle_score.py) attains the bound on the site's decimal grid.

MinMax Arena [lists the case as proved](https://minmaxarena.com/problems/tilted-squares-in-circle/p05-n12-v2) and links to release v1.0.0. Its [27 December 2026 proof announcement](https://minmaxarena.com/en/news/proofs/2026-12-27) identifies P05, $n=12$.

### Regular hexagons

For four tiles a linear projection bound forces their assigned directions to be a quarter turn apart. Equality forces two alternating types. For five tiles the sharp projection bound has a whole interval of contact. A piecewise trigonometric majorant and seventeen rational polynomial checks give the pentagonal arrangement.

### Reproduce the three full Lean proofs

Each `lean` directory is a separate Lake project, pinned to Lean 4.24.0 and Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. With Elan, Git and Python 3.9 or later, enter **one** of the directories below and run the indicated commands. The first download needs a network connection. Large numeric proofs are resource intensive. Use one project at a time on a small machine.

| Directory | Commands |
| --- | --- |
| [twelve-squares/lean](twelve-squares/lean/) | `lake exe cache get` then `python check.py --batch 1 --replay` |
| [four-hexagons/lean](four-hexagons/lean/) | `lake exe cache get` then `python check.py --workers 1 --replay` |
| [five-hexagons/lean](five-hexagons/lean/) | `lake exe cache get` then `python check.py --workers 1 --replay` |

The Python drivers for these three projects invoke Lean. Those proofs do not depend on Python results. Each `verification.txt` records the checked theorem names, axiom sets and replay counts. The `--replay` option invokes the Lean kernel a second time. The [verification notes](VERIFICATION.md) describe what was checked, what was trusted and how to run the independent numerical checks.

Palomar ran its mechanical checks on the [Lean 4.37.1 projects](https://github.com/Kiaelen/packing-in-disks-lean/tree/fe2d078675de09ffbb34d5d1882f7af195ad4f2e). The [square run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/52090664229) checked six statements, including rigidity, capacity and the variable-size problem. The [hexagon run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/52087392804) checked the least radius, rigidity and capacity for each of the two cases. These runs establish machine verification of the formal statements. They do not establish priority or human peer review.

The [single-file ports](arena/) use the open sets and arbitrary Euclidean isometries of Packing Arena. They target that project's separate toolchain. The proofs of rigidity, capacity and the variable-size assertion are in the modular projects above.

Packing Arena [recorded all three minimum-radius results](https://github.com/Darkstorme697/PackingArena-Verify/commit/5b9f3a58bb93c87f344bbee1ffcfce59f6cd5ced) under the project account Kiaelen on 27 December 2026. See the [signed certificates, catalogue entries and verification instructions](arena/README.md#certificates).

## Papers and provenance

Run `pdflatex -no-shell-escape -halt-on-error main.tex` three times from the directory containing the relevant `main.tex` file. Each uses `amsart` with the references in the source, vector figures, and no custom class or external programs. The PDFs were checked using TeX Live 2025.

The project maintainer is [Kiaelen](https://github.com/Kiaelen). OpenAI Codex agents searched prior work, devised the arguments, generated the formal proofs and checks, and wrote the manuscripts. Gemini agents contributed exploratory arguments, drafted the angular network section for eleven squares and reviewed manuscripts and implementations. Each paper describes its own provenance. The papers have no personal byline and are shared for review. They have not been submitted to arXiv. No priority or independent peer review is claimed. Specific earlier proofs, related results, mismatches between the stated and intended problems, and reproducibility issues are welcome in [Issues](https://github.com/Kiaelen/packing-in-disks/issues).
