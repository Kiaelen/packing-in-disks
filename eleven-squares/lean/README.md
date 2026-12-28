# Kernel-checked grid bounds and an eleven-square witness

The statements concern closed Euclidean squares in an origin-centered disk.
A pose has real unit direction $(u,v)$, second direction $(-v,u)$ and
local center $(a,b)$. The global center is $(ua-vb,va+ub)$.
The definitions in SquareGrid.lean quantify over all points of the plane.
A packing permits boundary contact. Its square interiors must be disjoint.
The continuous radius is defined as the infimum over all feasible radii.

## Coverage

* SquareGrid.lean and GridBounds.lean prove the geometric transfers. Every unit
  packing can be put into first-quadrant cell coordinates by quarter turns,
  rounded to grid midpoints and reduced to side $1-h$. Every such core packing
  scales to a unit packing. Nesting holds when the mesh is halved.
* IntegerGrid.lean and GridCutoff.lean prove attainment of the integer grid
  minimum and its equality to the grid infimum. For $M=2m$ the integer cost
  of cell $(p,q)$ is $(p+m)^2+(q+m)^2$. For $n\le ab$, $a>0$, the least
  feasible maximum cost $W$ satisfies $W\le m^2(a^2+b^2)$, and both labels
  plus $m$ are at most $m(a+b)$. The main theorem
  **SquareGrid.all_dyadic_levels** uses $M=2^{k+1}$ with $k\ge0$.
  It proves $\sqrt W/M\le R_n\le\sqrt W/(M-1)$ and exhibits the existence
  of a packing at the upper endpoint. **SquareGrid.monotone_grid** proves
  lower-endpoint monotonicity. **SquareGrid.gap_control** bounds the
  lower-endpoint error by $h(n+1)$.
* ElevenData.lean verifies all 11 integer frame and containment conditions
  and 55 strict projection gaps using ordinary kernel reduction.
  Eleven.lean proves that these inequalities imply pointwise containment
  and even disjointness of the closed squares. **Eleven.certified** gives
  a unit packing at the exact decimal radius 2.213866846133286448840043.
  **Eleven.strict_upper** proves $R_{11}<2.213866846134$.

The formal proofs leave the grid direction search, the arc algorithms,
the small-case optimality arguments and the local rigidity proof to the
separate mathematical notes and checkers. They make no assertion of global
optimality for the eleven-square witness. The integer minimum is specified
using least-number existence, with continuous direction variables.

## Offline verification

Tested on Lean 4.24.0 at commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
with [mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7).
Use an existing mathlib build with its package outputs present.
Python 3.10 or later can run the following from this directory.

```text
python -I -B verify.py --lean /path/to/lean --mathlib /path/to/mathlib
```

The paths are optional when the matching local caches are available in
the research workspace. The script calls the compiler serially with
two Lean jobs and a 1650 MB Lean allocation limit. It writes object
files to the local build directory. No dependency downloads are required.

Replay.lean starts from the external imports of SquareGrid, then replays
the declarations of the six local proof modules in order using Lean's
own kernel. It rejects new axioms, duplicate names, unsafe declarations
and partial declarations. The recorded run checked 209 declarations
with no skips. The listed theorem dependencies are propext, Classical.choice
and Quot.sound. This is a second invocation of the same kernel.

## Eleven-square data provenance

The starting layout is Kovacic's arrangement. Packing Arena credits its
[source coordinates](https://raw.githubusercontent.com/Darkstorme697/PackingArena-Verify/5b9f3a58bb93c87f344bbee1ffcfce59f6cd5ced/data/records/squincir/11.json)
to Yanis Gomes under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The new witness uses the algebraic contact solution in the frame of
square 7. Its free height is set to $-0.35$ before the center expansion.
The two nonzero half-angle tangents are approximated by rationals of
denominator at most $10^{15}$. We project the centers into these new
frames, expand by $1+10^{-26}$ and round the local coordinates to a
denominator of $10^{28}$. The optional provenance script requires the
separate contact-solution checker. The Lean proof only uses its embedded
integer table and does not depend on that script or checker.

