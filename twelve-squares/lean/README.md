# Twelve unit squares in a Euclidean disk

The main theorem is `Twelve.least_radius` in [Twelve.lean](Twelve.lean). Twelve closed unit squares with independently chosen centers and angles and pairwise disjoint interiors fit in a closed disk of radius **√5**, and no smaller radius works. At equality, the twelve sets coincide with the 4 by 4 grid minus its four corner cells, up to one common rotation and relabeling.

The 1997 construction is credited to Erich Friedman in [Squares in Circles, entry 12](https://erich-friedman.github.io/packing/squincir/). See also [The-Anh Vu-Le's Lean project](https://vltanh.me/projects/lean4-squares-in-circles/) on smaller cases and [Montanher et al.](https://doi.org/10.1007/s10898-018-0711-5) on interval methods. This AI-assisted research package is for external scrutiny. No priority or external peer review is claimed.

## Read the statement first

* [World.lean](World.lean) defines `WorldPacking d c θ R`. The disk center is an arbitrary real pair. The twelve centers and angles are arbitrary functions. A point belongs to the closed square when each coordinate after subtracting the center and undoing the rotation has absolute value at most 1/2. Strict inequalities define the interior. Boundary contact is allowed. Disk membership uses the sum of squares of the two coordinates.
* [Geometric.lean](Geometric.lean) defines `Point`, `norm2`, `frame`, `grid`, `cross` and `Packing`. The parameter of `Packing` is **squared radius**. The equivalence theorem `world_feasible_iff` translates the models in both directions.
* [Twelve.lean](Twelve.lean) builds the entire estimate record from the proofs in this project. The final statements do not require an assumed bound or a certificate argument.

| Theorem | Content |
| --- | --- |
| `Twelve.least_radius d` | `IsLeast` at √5 for any center d, including existence |
| `Twelve.unique_packing` | A common rotation and a permutation match both the closed squares and their interiors |
| `Twelve.least_squared` | The least squared radius is 5 in local coordinates |
| `Twelve.exact_capacity` | 12 is the largest possible cardinality at squared radius 5 |
| `Twelve.first_verified`, `Twelve.second_verified` | The counting and sharp score inequalities on the continuous domain |
| `Twelve.DiskScore.greatest_score d` | The maximum possible minimum side in a unit disk is √5/5 |
| `Twelve.DiskScore.equal_at_optimum` | All twelve squared side lengths equal 1/5 at equality |
| `Twelve.DiskScore.unique_at_optimum` | After centering and scaling by √5, one rotation and one permutation identify all twelve closed tiles and interiors with the reference array |

[DiskScore.lean](DiskScore.lean) uses arbitrary nonzero half-edge vectors and does not assume equal sizes. It inscribes congruent smaller squares, rescales the disk and applies the unit-square result. If an original square were strictly larger, the inscribed square could slide a positive distance while staying optimal. This would contradict the finite set of permissible offsets in the classification.

## Rebuild

The project pins Lean **4.24.0** and Mathlib revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. Use a working Elan and Git installation. Run commands in the directory containing this README. Dependency setup needs network access on a fresh machine. No downloaded project object files are required.

```sh
lake exe cache get
python check.py --batch 1
```

The optional Python 3.9+ driver uses only the standard library. It schedules Lake builds in batches, runs Lean on the two root files and checks all nine axiom reports. The default batch size is one. No Python package or script supplies a lemma to Lean. The following commands are sufficient for a Lean-only build on a machine with enough memory.

```sh
lake exe cache get
lake build +DiskScore
lake env lean -s32768 Twelve.lean
lake env lean -s32768 DiskScore.lean
```

The expected axiom set of each main theorem is `propext`, `Classical.choice`, `Quot.sound`. The comparisons use `decide +kernel`. There are no proof holes, project axioms or native evaluation axioms. Compiling the exact inequalities can take significant time.

## Extra replay

```sh
python check.py --audit-only --batch 1
```

After a successful build this replays local declarations with `Lean.Environment.replay`, using a fresh copy of the import environment for each module. To build and then replay, use `python check.py --replay --batch 1`. [Audit.lean](Audit.lean) is outside the proof imports. It rejects local axioms and reports compiler-generated unsafe or partial helpers skipped by Lean's replay API. Replay uses the same kernel. Imported Lean, Mathlib and Batteries declarations are dependencies. This check does not test the intended reading of a definition, establish mathematical priority, or constitute independent peer review.

## Guide to the proof

1. `Geometric.lean` gives the construction, counts central squares, proves angular and annular budgets and derives the one-square formulas. It proves strict local minima on half-width 1/200 neighborhoods and the rigidity theorem after classification.
2. `Arithmetic.lean` implements fixed-point enclosures, directed angle estimates, square-root brackets, affine forms and the inductive types `Checked` and `CheckedE`. A split requires exactly the two closed subboxes sharing the specified cut.
3. `BoundsProof.lean` connects integer comparisons to inequalities valid everywhere on a box. An inconclusive sign or corner test encloses both branches. A certified secant estimate controls the area primitive at tangencies.
4. `ProofA.lean`, `ProofC.lean`, `ProofE.lean` assemble 59 modules of explicit leaf proofs. The first covers the count inequality. The second covers the planar part of the sharp inequality. The last covers the outer boundary curve.
5. `Capacity.lean` derives the capacity result by dropping each of thirteen putative squares in turn. `World.lean` handles changes of coordinates. `Twelve.lean` discharges the estimates.

| Family | Leaves | Files of leaves | Domain |
| --- | ---: | ---: | --- |
| A | 3,127 | 9 | [0,1.68] × [0,1.09] |
| C | 2,719 | 42 | [0,1.68] × [0,1.09] |
| E | 284 | 8 | [0,1.09] |
| Total | 6,130 | 59 | |

Leaf counts include exclusions, local estimates and reductions to the curve. The release includes [the axiom and replay log](Verification.txt). The driver checks the three named compiler helpers against an explicit list, rejects unexpected skips, and requires a replay result for every module. The separate directed-interval calculation and numerical cross-check in the research bundle are unnecessary for the Lean build.
