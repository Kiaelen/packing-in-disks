# Four regular unit hexagons in a disk

This is a Lean 4.24.0 proof that the least radius is (21 − √145)/4. The optimal packing is unique up to rotation about the center of the disk and relabeling. At this radius the maximum number of hexagons is exactly four.

[Erich Friedman's catalogue, entry 4](https://erich-friedman.github.io/packing/hexincir/) credits the construction to Maurizio Morandi in March 2026. It was consulted on 27 December 2026. The lower bound, equality classification and capacity proof here are offered for review. The source search cannot establish priority.

## Scope

* A `Tile` is a freely translated, independently rotated regular hexagon of side one. Its body is defined by three pairs of supporting half-planes in `HWorld.lean`. The local vertices are (±√3/2, ±1/2) and (0, ±1).
* In `FourHexagons.lean`, `Hex4.Packing` quantifies over all points of the closed bodies, requires nonnegative radius, and permits boundary contact by using disjoint topological interiors. Its disk center is arbitrary.
* `Hex4.four_iff` and `Hex4.least_radius` give feasibility and the exact optimum. `Hex4.exact_capacity` gives an actual greatest element over the feasible counts.
* `Hex4.unique_packing` compares the four closed sets after recentering. The common parameter φ describes a rotation and σ is a permutation. In `HModel.lean`, `Model φ true` denotes a tile with a radial side normal, and `Model φ false` a tile with a radial vertex. The four directions alternate between these types.
* `Hex4.four_upper`, `Hex4.four_lower` and `Hex4.four_unique` are the separate construction, lower bound and classification in origin-centered coordinates.

## How the argument works

Every tile is assigned an angle determined by its center and orientation. The key projection inequality is `Hex4.angle_bound` in `HexAngle.lean`. With the separating line from `HWorldSep.lean` it implies that directions assigned to different tiles are at least a quarter-turn apart. Equality in the four-tile packing forces the alternating pair of shapes. A separate trigonometric sum in `HCapacity.lean` excludes more than four directions. No numerical search or floating-point approximation enters these results.

## Reproduction

Use Lean `leanprover/lean4:v4.24.0` with Lake and the pinned Mathlib revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. An initial checkout needs access to Git dependencies and the Mathlib cache. Run from this directory.

    lake exe cache get
    lake build +FourHexagons
    lake env lean -s32768 FourHexagons.lean

The last command prints seven axiom reports. The automated verifier requires Python 3.9 or later. It builds selected targets first to limit peak parallelism.

    python check.py --replay --workers 2

For a low-memory environment choose `--workers 1`. If the dependencies are already installed through a local mirror, the optional `--packages` argument accepts a Lake package override file. For a regular checkout just use the commands above.

The verification script checks the public axiom sets against `propext`, `Classical.choice` and `Quot.sound`. The optional `Audit.lean` script sits outside the theorem imports and replays the local compiled declarations through `Lean.Environment.replay`. This is a second pass using the same kernel. The proof itself has no Python or replay dependency. Mathematical correspondence to the external question and priority remain subjects for human review.
