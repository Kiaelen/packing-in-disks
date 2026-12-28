# Packing in disks

The [twelve-square release v1.0.0](https://github.com/Kiaelen/packing-in-disks/releases/tag/twelve-squares-v1.0.0) includes the revised paper, Lean project, complete review bundle and SHA-256 checksums.

## Eleven unit squares

The [research snapshot](eleven-squares/) includes a Lean proof of $R_{11}<2.213866846134$, a [paper on local rigidity and global optimality](eleven-squares/papers/eleven/main.pdf), and companion papers on parallel squares and general packing bounds. The four-stage check excludes the (2,2,4) case. The [updated (2,3,3) verifier and proof supplement](eleven-squares/233-supplement/) report an empty frontier. Independent review is pending. Lean covers the upper bound only.

## Ten unit squares

The [ten-square paper](ten-squares/paper/main.pdf) gives a computer-assisted proof of the radius $3/\sqrt{2}$ for freely rotating squares and classifies a **continuous family of optima**. Four corners are forced. The remaining six squares can slide subject to explicit constraints. The capacity at this radius is ten.

[Source and instructions](ten-squares/) · [Release v1.0.0](https://github.com/Kiaelen/packing-in-disks/releases/tag/ten-squares-v1.0.0) · [Prior work](ten-squares/PRIOR.md)

From `ten-squares/` run `python -I -B verify.py --all` with Python 3.10+ and GCC. The proof combines geometric arguments with deterministic integer calculations in Python and C++. The [Lean modules](ten-squares/lean/) cover the construction and selected inequalities only. Independent review of the general lower bound is welcome.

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

Run `pdflatex -no-shell-escape -halt-on-error main.tex` three times from the relevant `paper` directory. Each uses `amsart` with the references in the source, vector figures, and no custom class or external programs. The PDFs were checked using TeX Live 2025.

The project maintainer is [Kiaelen](https://github.com/Kiaelen). OpenAI Codex agents searched prior work, devised the arguments, generated the formal proofs and checks, and wrote the manuscripts. A Gemini agent also contributed an exploratory angle test and reviewed the ten-square work. The papers have no personal byline and are shared for review. They have not been submitted to arXiv. No priority or independent peer review is claimed. Specific earlier proofs, related results, mismatches between the stated and intended problems, and reproducibility issues are welcome in [Issues](https://github.com/Kiaelen/packing-in-disks/issues).
