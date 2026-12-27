# Five regular hexagons of side one in a disk

The least radius is

$$R = \sqrt{\frac{7}{2}+\frac{\sqrt5}{10}+\sqrt{3+\frac{6}{\sqrt5}}} = 2.471349877\ldots.$$

The packing at this radius is unique up to a common rotation and a permutation, and no sixth tile fits. [Erich Friedman's catalogue, entry 5](https://erich-friedman.github.io/packing/hexincir/) credits the construction to Maurizio Morandi in March 2026.

## Statement

A tile is a closed hexagon with independently chosen center and angle. The local vertices are $(0,\pm1)$ and $(\pm\sqrt3/2,\pm1/2)$. The disk center is arbitrary. Every point of every tile lies in the disk. The tile interiors are pairwise disjoint, so boundary contact is allowed.

* [FiveHexagons.lean](FiveHexagons.lean) contains `Hex5.five_iff`, `Hex5.least_radius`, `Hex5.exact_capacity` and `Hex5.unique_packing`. The last theorem identifies the actual sets in the pentagonal arrangement. Its conclusion allows a permutation and one angle.
* [FiveUpper.lean](FiveUpper.lean) constructs the packing. [FiveRadical.lean](FiveRadical.lean) identifies the radical in the statement.
* [FiveMark.lean](FiveMark.lean) assigns directions. A piecewise trigonometric bound for minimum projections forces assigned directions of two tiles to differ by at least one fifth of a turn. The equality cases determine all positions and orientations.
* [FiveLower.lean](FiveLower.lean) and [FiveCycle.lean](FiveCycle.lean) combine separation, counting and equality. The polynomial estimates are proved in Lean using exact arithmetic. A separate Python calculation checks all 17 rational estimates in the [paper](../paper/main.pdf).

## Reproduction

Use Lean `leanprover/lean4:v4.24.0` and the pinned Mathlib revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. From this directory run

    lake exe cache get
    lake build +FiveHexagons
    lake env lean -s32768 FiveHexagons.lean

The last command prints seven axiom reports. The expected set for each theorem is `propext`, `Classical.choice` and `Quot.sound`. For a bounded build followed by replay of the compiled project declarations, run

    python check.py --replay --workers 1

Python 3.9 or newer is sufficient. The optional replay uses the same Lean kernel. Neither the replay driver nor [the rational checker](../checks/check_five.py) is an input to the theorem.

    python ../checks/check_five.py --all

This prints the degree-six Bernstein coefficients as exact fractions. With no flag, the program reports the minima and the entries of the paper's table.
