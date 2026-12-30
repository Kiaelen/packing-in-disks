# Ten squares · prior work and verification

[Reading guide](README.md#ten-squares) · [Paper](../ten-squares/paper/main.pdf) · [Original search notes in Chinese](../ten-squares/PRIOR.md) · [Original checks in Chinese](../ten-squares/VERIFICATION.md) · [Current certificates](../VERIFICATION.md#certificates-and-records)

**Which version are you reading?** This is the English companion to the 28 December 2026 research and verification notes. It keeps their date and scope. The statement in the [original package](../ten-squares/README.md#lean-scope) about the absence of a full Lean proof describes that snapshot. The [later Lean 4.37.1 release](https://github.com/Kiaelen/packing-in-disks-lean/releases/tag/ten-squares-lean-v1.0.0) proves all five [statements](https://github.com/Kiaelen/packing-in-disks-lean/blob/023ff11e537d44df9e47e0c500cb7f7f792ffcdf/ten/Challenge.lean), including necessity of the equality conditions, capacity and the variable-side results.

## Earlier work

The problem allows ten independently rotated unit squares. A feasible layout supplies an upper bound. Results restricted to parallel orientations or a prescribed contact pattern do not exclude a better unrestricted packing.

* [Erich Friedman](https://erich-friedman.github.io/packing/squincir/) recorded the configuration with radius $3/\sqrt{2}$ in 1997. The [MinMax Arena entry](https://minmaxarena.com/en/problems/tilted-squares-in-circle/p05-n10-v2) still had the question open when the original search was made. It has since been updated. See the [proof announcement](https://minmaxarena.com/en/news/proofs/2026-12-28).
* The closest earlier research identified in that search was [The-Anh Vu-Le's draft pull request 12](https://github.com/vltanh/lean4-squares-in-circles/pull/12). Its [31 October snapshot](https://github.com/vltanh/lean4-squares-in-circles/blob/9885fcbfa8b006a29f27f4af3bc70c8cb4d23a60/research/ten/HANDOFF.md) left the unrestricted lower bound open. Its count of 58 remaining branches is specific to that decomposition. Branch counts give little information about the amount of work left.
* Vu-Le's [center and arc reduction](https://github.com/vltanh/lean4-squares-in-circles/blob/9885fcbfa8b006a29f27f4af3bc70c8cb4d23a60/research/ten/CENTER_RADIUS_REDUCTION.md), [five-center argument](https://github.com/vltanh/lean4-squares-in-circles/blob/9885fcbfa8b006a29f27f4af3bc70c8cb4d23a60/research/ten/FIVE_CENTER_LARGE_TURNS.md) and [classification with four prescribed corners](https://github.com/vltanh/lean4-squares-in-circles/blob/9885fcbfa8b006a29f27f4af3bc70c8cb4d23a60/research/ten/ANCHORED_EQUALITY_CLASSIFICATION.md) are relevant precedents. The present proof reuses the test circle and proves the required corner conclusions.
* [Sadaka and Astra's work on nine squares](https://github.com/RoySadaka/nine-squares-in-a-circle/blob/3d97d2ef4e7db7b63194371c9c8bd8015a507ea3/article/rays.md) uses angular order and chains. The [twelve-square argument](../twelve-squares/paper/main.pdf) uses radial weights. Both influenced this approach.

The ten-square paper extends the $45^\circ$ arc bound to some centers at distance less than one. A second cutoff in local coordinates separates the equality family from the finite exclusion. A weighted sum on eleven circles rules out three narrow tiles together with a fourth inner tile. With three inner and seven outer tiles, the proof bounds the two ends of an exterior chain jointly, applies the bound in the reverse direction on the complementary path, and checks a finite cover of the remaining parameters. Equality on the test circle then forces the four corners. This differs from completing the 336 branches of the earlier decomposition one by one.

### Search limits

The 28 December search covered literature and preprint indexes, Zenodo and public GitHub repositories, code, commits, issues and research branches. It used terms including “ten unit squares”, “10 squares”, “disk”, “circle”, “optimality”, “squincir”, “n=10” and “圆内正方形”, with numerical variants.

The [search log](../ten-squares/logs/public-search.tsv) records 51 GitHub queries with dates, hit counts and incomplete flags. Of these, 19 searched code, 15 commits, 11 repositories and 6 issues or pull requests. Three commit searches returned incomplete flags. The date-restricted queries `n10more0/1` supplemented `n10rev6`. The queries `n10split0` and `n10last0` supplemented `n10more2` and related subintervals. Hits overlap. These searches found no earlier complete unrestricted lower bound in the material examined. They cannot exclude missed, differently indexed, concurrent or private work. No priority claim follows.

## The computer-assisted proof

The main theorem and its variable-side corollary are Theorem 1.1 and Corollary 1.2 of the [paper](../ten-squares/paper/main.pdf). Read the geometric arguments in Sections 2, 4 and 6 together with the finite verifications in Sections 3 and 5. The final program counts have meaning only in the context of that reduction.

From the [ten-squares directory](../ten-squares/) run

```sh
python -I -B verify.py --all
python -I -B verify.py --all --checked
```

The archived runs used x86-64 Windows, Python 3.14.8 and MSYS2 UCRT64 GCC 16.2.0. The first built from source at `-O3`. The second used `-O2`, `-D_GLIBCXX_ASSERTIONS`, `-fsanitize=undefined`, `-fsanitize-undefined-trap-on-error` and `-fno-sanitize-recover=all`. Both exited with code zero. The [ordinary transcript](../ten-squares/logs/finite.txt) and [checked transcript](../ten-squares/logs/finite-checked.txt) agreed line by line.

| Calculation | Scope | Recorded result |
| --- | --- | --- |
| [measure.py](../ten-squares/checks/measure.py) | Positive weights on eleven circles for three narrow tiles and one further inner tile | Required 1,000,900 against 999,999 available |
| [three.cpp](../ten-squares/checks/three.cpp), [angles.hpp](../ten-squares/checks/angles.hpp), [geometry.hpp](../ten-squares/checks/geometry.hpp) | Separating axes, arc lengths and complementary paths for the 3+7 case | 8 unordered allocations, 62,634,168 products tested, none left |
| [five.py](../ten-squares/checks/five.py) | Additional weighted measure on five circles | 635,000 exceeds 628,400 in thousandths of a weighted radian |
| [alternative.cpp](../ten-squares/checks/alternative.cpp) | Independent implementation using radial estimates, projections of vertices and full-turn angle intervals | 36 ordered allocations, 140,223,402 products tested, none left |
| [regression.cpp](../ten-squares/checks/regression.cpp) | Trigonometric, orientation and contact tests | 200,000 angles, 104,671 separated pairs in both orders and 192 contact boxes |

Counts sum products of three boxes across levels. They include repeated coverage at different levels and a single product can carry several allocations. The last three rows are cross-checks. The regression deliberately bypasses the narrow cutoff and uses artificial labels to test known contacts. It supplies no premise to the proof.

| Level | Main tested | Main retained | Alternative tested | Alternative retained |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 512 | 512 | 512 | 512 |
| 2 | 13,824 | 12,097 | 13,824 | 12,172 |
| 3 | 243,226 | 119,896 | 244,336 | 141,478 |
| 4 | 3,527,576 | 406,976 | 4,083,370 | 689,778 |
| 5 | 21,430,362 | 417,257 | 36,216,588 | 1,068,242 |
| 6 | 23,926,812 | 229,544 | 61,257,812 | 653,688 |
| 7 | 13,466,864 | 398 | 38,331,216 | 1,206 |
| 8 | 24,992 | 0 | 75,744 | 0 |

### Details to audit

1. The geometric tests for inner and narrow tiles are strict. The computation covers larger closed domains, with overlaps on subdivision boundaries. The angle enclosure for an outer tile must be valid throughout its position box. Eliminating a parent eliminates all its children.
2. Equal bearings are put in order in a single traversal. The two complementary gaps still sum to a full turn. The joint estimate for the first and last outer arcs applies only when at least two outer tiles occur. Ignoring another inner tile along a path yields a necessary condition.
3. The main implementation uses Taylor bounds for the sine and inequalities within a quadrant. The alternative uses an arctangent table, integer square roots and half-plane conditions. Both were written by Codex and share the geometric reduction. The second can expose implementation differences while leaving a common mathematical error undetected.
4. Gemini's review of an earlier alternative implementation found that even at supporting-line height zero, the central angle of the interval is subject to rounding. The half-width now includes the allowance `quarter+2*eps`. Two regression checks and integer checks of the bounds on $\pi$, $\pi/4$ and the squared test radius were added. The seventh-level retained count changed from 1,200 to 1,206. Both final transcripts use 1,206. The main program does not call this routine.
5. In `Outside::arm`, a direct lower bound uses `cut(z,false)`. Subtracting the angle from a right angle or negating it requires `cut(z,true)`. For fixed $z$ and $y>0$, $\operatorname{atan2}(y,z)$ increases with $y$ for $z>0$ and decreases for $z<0$. The sign and the requested bound determine how to round the squared radius and integer square root. At zero the angle is a right angle. The table error allowance remains in force.
6. Check the map from physical placements to boxes, the chain inequalities and the equality argument, as well as the compiler, integer ranges and correspondence between code and text. A sanitizer exercises only the paths taken in that run.

## Original Lean 4.24.0 project

From [ten-squares/lean](../ten-squares/lean/), with Elan and the pinned dependencies available, run

```sh
lake exe cache get
lake build
lake env lean -s32768 -j1 --run Audit.lean Construction
lake env lean -s32768 -j1 --run Audit.lean Geometry
```

The manifest pins Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The original test checked nine dependency commits and built a new copy with existing caches, local Lake `--packages` overrides and `--no-cache`. It did not redownload the dependencies on an empty machine. The same toolchain also compiled and replayed the modules directly. See the [Lake transcript](../ten-squares/logs/lean-lake.txt) and [direct replay](../ten-squares/logs/lean-standalone.txt).

* [Construction](../ten-squares/lean/Construction.lean) quantifies over all points for containment and disjoint interiors. `Ten.family` verifies every allowed parameter choice in the displayed frame. `Ten.example_packing` gives a witness.
* [Geometry](../ten-squares/lean/Geometry.lean) proves `Ten.near_edges`, `Ten.far_edges` and `Ten.two_vertices` under their stated hypotheses.
* [Audit](../ten-squares/lean/Audit.lean) replayed 26 and 6 declarations with the Lean kernel. None were skipped. Counts include auxiliary declarations. The five reported theorem dependencies use only `propext`, `Classical.choice` and `Quot.sound`.

This edition did not import the C++ or Python computations into Lean. For the unrestricted lower bound, necessity of the classification and capacity in Lean, use the [complete project](https://github.com/Kiaelen/packing-in-disks-lean/blob/023ff11e537d44df9e47e0c500cb7f7f792ffcdf/ten/README.md).

The [file manifest](../ten-squares/SHA256SUMS) covers the original delivery except for itself. From `ten-squares`, use `sha256sum -c SHA256SUMS` on a system with GNU coreutils. This checks file integrity.
