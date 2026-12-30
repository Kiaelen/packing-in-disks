# How to compare the paper with the eleven-square Lean proof

The paper has two proofs of the global result. Sections 2–9 use exact arithmetic, including C++ and Python checks. Section 10 explains how the ten results in the separate [Lean 4.37.1 project](https://github.com/Kiaelen/packing-in-disks-lean/tree/c7582e67144fba5b44701ab2a544cbd68bf09f8c/eleven) apply to the same problem. Its finite proofs use different subdivisions. The older [Lean 4.24.0 construction](../lean/) in this repository proves only a strict upper bound for eleven squares.

## Reproduce the comparison

With this directory's parent as the working directory and a checkout of the Lean project alongside it, run

```sh
python -I -B comparison/compare.py /path/to/packing-in-disks-lean/eleven
```

Python's standard library suffices. Keep assertions enabled. The script checks revision fingerprints of the paper's construction and the three relevant Lean sources after normalizing line endings. It reads Lean source as text. It checks that the solution’s entire model file is the definition section of the independent challenge. It runs the pinned `certify11.py` on symbolic coordinates and again on rational intervals.

1. The symbolic test uses sparse polynomials over the rationals. It cross-multiplies rational functions and compares all coefficients. It checks eleven centers, directions, the free parameter and both formulas for its endpoints.
2. The first 24 equations use the same contact order. The ten wall residuals have factor 8, the nine parallel residuals factor 1 and the five corner-on-face residuals factor 2. The script also checks all 576 derivatives with respect to the original variables. Two unit-vector equations account for the additional components. Both inverse formulas have positive denominators throughout the formal box. Composing the maps recovers each direction on the unit circle. The test checks the two unit-circle polynomials themselves before substitution.
3. The interval test reruns both contraction certificates. It includes the entire projected Lean box in each original box. Existence in the former and uniqueness in the latter identify the root. It also checks the strict radius enclosure and reruns the feasibility checks over the closed sliding interval.
4. The script compares the decimal endpoints in the formal specification with the printed radius, checks the common search limit, and compares the three components of the stability bound and both sides of the height bound. This last step catches transcription errors in the displayed constants. It does not interpret the prose.

These checks establish the coordinate correspondence. To check the proof for unrestricted competitors, build the Lean project separately from its own `eleven` directory.

```sh
lake exe cache get
LEAN_NUM_THREADS=2 lake build Challenge Solution
```

## Compare the statements

The terms below are in namespace `ElevenDisk` in `Solution.lean`. Their declarations are separately stated in `Challenge.lean`.

| Claim | Lean statement | What the quantifiers require |
| --- | --- | --- |
| Contact root and minimum | `isolated`, `minimum`, `exact_radius` | The box identifies the reference solution. It places no restriction on a competitor. The infimum is attained. |
| All minimizers | `classification` | Both implications hold for a list of eleven arbitrary poses. The disk is centered. A single orthogonal map and permutation match the open interiors pointwise. |
| Free motion | `slider`, `distinct` | The allowed heights are exactly a nondegenerate closed interval. Different heights give different congruence classes. |
| Near minimizers | `stability` | For any packing with radius between the true minimum and 2.21386685 inclusive there is a representative in the seventh square's frame. The coordinate and angle bounds are componentwise. The vertical displacement of square seven is measured to the interval. |
| Capacity | `capacity` | Exactly eleven unit squares fit as a maximum precisely from the minimum through radii strictly below the twelve-square threshold. |
| Variable positive sides | `largest_minimum`, `equality` | In a disk of radius one the objective is the shortest of eleven sides. At its maximum all eleven sides are equal. |

Disjointness refers to interiors. The closed-square separation in the earlier rational construction holds at a slightly larger radius. The stability theorem allows a simultaneous change of labels and frame. Each square's angle is measured modulo a quarter turn. The reference height is the actual height of square seven, even when it falls outside the interval. Estimates that retain prescribed labels in individual local tables are still documented with the local arguments. The proof of uniqueness on the original 24-variable box, the 31-window transcript and the separate eight-square estimates have their own checks. They are outside the scope of the ten-theorem comparison.
