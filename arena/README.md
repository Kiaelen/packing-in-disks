# Single-file formalizations for Packing Arena

[Ten squares, signed certificate and submission](Ten.md)

## Earlier submissions for twelve squares and two hexagon counts

[Definitions and submission protocol](https://github.com/Darkstorme697/PackingArena-Verify/tree/456059aa74a010998c5d2f521776c8af2d651a16/lean) inspected on 27 December 2026. The required toolchain is Lean 4.37.1 with Mathlib commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. All three files were compiled locally as single files. The square proof was also checked by regrouping its 68 sections into smaller modules, including the isometry bridge in the final module. An additional file checked each expected type and printed its axioms. All three reported only `propext`, `Classical.choice` and `Quot.sound`. The table of certificates below reports the judge's separate single-file checks.

| File | Lean theorem |
| --- | --- |
| [hexincir-4.lean](hexincir-4.lean) | `SquarePacking.hexincir_4_optimal` |
| [hexincir-5.lean](hexincir-5.lean) | `SquarePacking.hexincir_5_optimal` |
| [squincir-12.lean](squincir-12.lean) | `SquarePacking.squincir_12_optimal` |

The target uses open planar regions and an isometric equivalence for each piece. The bridge recovers the first local coordinate and the square of the second from two distances, so reflection symmetry handles either sign of the second coordinate. It proves equivalence between containment of the open interior in the open disk and containment of the closed body in the closed disk. Negative candidate radii are treated via `Real.toNNReal`, as in the upstream statement. The conclusion is `IsLeast`, including the matching construction.

### How the square port differs from the paper

The [first single-file check](https://github.com/Kiaelen/packing-in-disks/actions/runs/52084550081) reached the judge's 60-minute limit. This port keeps the same statement and geometric argument. It uses a smaller subdivision with 4,637 leaves. The two local estimates use half-widths of 1/100 and 7/400, split into six and fourteen intervals respectively for the derivative bounds. All interval comparisons still use exact arithmetic in Lean. The [paper and its modular proof](../twelve-squares/) retain their original 6,130 leaves and narrower neighborhoods.

The [second run](https://github.com/Kiaelen/packing-in-disks/actions/runs/52092071514) also reached the 60-minute limit. The current version retains all 4,637 leaves and every cut. It selects interval endpoints by sign and simplifies the four-term difference when an edge lies outside a sampling circle or both far edges reach it. The integer square-root routine tries seven Newton steps, checks the two bounding squares and falls back to `Nat.sqrt` if needed. The Lean statement and the final isometry argument are unchanged.

For a local check we exported `SquarePacking.squincir_12_optimal` and its dependencies from this single file on Lean 4.37.1. The same export passed leanchecker, leanchecker-paranoid, con-ron and con-leche in verified mode, Lean4Lean and NanoDa. Only the certificates in the table below are signed by the judge.

### Reproducing the checks

For a local source check, use the upstream `lean` directory with its original toolchain, Lake file and manifest. Copy a solution to `Solution.lean` and run

    lake exe cache get
    lake build +Solution

For a full independent check use the upstream Linux judge on the pinned verifier revision, for example from the root of that checkout

    python3 tools/judge_lean.py hexincir 4 optimal /path/to/hexincir-4.lean

## Certificates

The manual [certification workflow](../.github/workflows/packing-arena.yml) calls the published Packing Arena workflow. It is limited to the project owner's manual request on this repository's main branch. It requests read access to this repository's contents, an OIDC token and permission to write attestations for the selected job only. It passes no personal credentials or inherited secrets. Successful signatures are public and permanent. [Workflow runs](https://github.com/Kiaelen/packing-in-disks/actions/workflows/packing-arena.yml) and certificate files, when available, are distinct from a listing in the problem catalogue.

The following certificates cover the least radius. Each was verified locally against the signed case, statement hash, Git commit and file hash. The verifier's signature and personal owner checks also passed. The certificates do not establish priority, uniqueness or paper correctness.

| Catalogue entry | GitHub run | Signed file | Submission with paper link |
| --- | --- | --- | --- |
| [Four hexagons](https://github.com/Darkstorme697/PackingArena-Verify/blob/5b9f3a58bb93c87f344bbee1ffcfce59f6cd5ced/data/records/hexincir/4.json) | [52079128452](https://github.com/Kiaelen/packing-in-disks/actions/runs/52079128452) | [Certificate](certificates/hexincir-4-optimal.certificate.json) | [Contribution](submissions/hexincir-4.json) |
| [Five hexagons](https://github.com/Darkstorme697/PackingArena-Verify/blob/5b9f3a58bb93c87f344bbee1ffcfce59f6cd5ced/data/records/hexincir/5.json) | [52079133578](https://github.com/Kiaelen/packing-in-disks/actions/runs/52079133578) | [Certificate](certificates/hexincir-5-optimal.certificate.json) | [Contribution](submissions/hexincir-5.json) |
| [Twelve squares](https://github.com/Darkstorme697/PackingArena-Verify/blob/5b9f3a58bb93c87f344bbee1ffcfce59f6cd5ced/data/records/squincir/12.json) | [52099596464](https://github.com/Kiaelen/packing-in-disks/actions/runs/52099596464) | [Certificate](certificates/squincir-12-optimal.certificate.json) | [Contribution](submissions/squincir-12.json) |

Packing Arena [added the three proofs](https://github.com/Darkstorme697/PackingArena-Verify/commit/5b9f3a58bb93c87f344bbee1ffcfce59f6cd5ced) on 27 December 2026. Each record links to the exact Lean source and paper and retains the original construction credit.

The catalogue also derives the same minimum radius of $\sqrt{5}$ for [six dominoes](https://github.com/Darkstorme697/PackingArena-Verify/blob/5b9f3a58bb93c87f344bbee1ffcfce59f6cd5ced/data/records/domincir/6.json) and [four L-trominoes](https://github.com/Darkstorme697/PackingArena-Verify/blob/5b9f3a58bb93c87f344bbee1ffcfce59f6cd5ced/data/records/lincir/4.json). Subdividing either collection gives twelve unit squares, so the lower bound applies. Conversely, split the optimal four-by-four array with its four corners removed into four two-by-two quadrants. Each quadrant forms one L-tromino. Pairing adjacent squares horizontally in each row gives six dominoes. These two deductions share the twelve-square proof and have no separate Lean certificates here.

The two hexagon runs used [PackingArena-Verify at 456059a](https://github.com/Darkstorme697/PackingArena-Verify/tree/456059aa74a010998c5d2f521776c8af2d651a16). The square run used [revision 9f8f36f](https://github.com/Darkstorme697/PackingArena-Verify/tree/9f8f36f25d1382319d4e5c9544b5d4e02ed35302). The revisions differ only in data for other cases. From the root of either checkout, in a Python virtual environment, run the following commands with `ARENA` set to the absolute path of this directory. The owner and Sigstore checks need network access.

```sh
python -m pip install --require-hashes -r requirements-certificates.txt
python tools/check_certificates.py --owners "$ARENA/certificates"
python -m packing_verify "$ARENA/submissions"
```

All three signed verdicts name Lean default, Lean paranoid, con-leche, con-ron, lean4lean and nanoda. For each submission the authorization to publish under CC BY 4.0 is limited to the catalogue metadata (value, bound and link). It does not extend to the source code or manuscript.

## Source notices

The upstream definitions are included under their original notice. Each file selects the definitions needed for its case, adds imports and includes a separate mathematical proof and interface lemmas. See the [Apache 2.0 license](licenses/Apache-2.0.txt) for the Formal Conjectures material and [the MIT notice](licenses/PackingArena-MIT.txt) for the verifier repository. Original sources are [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/d4399c9755950c03b62b547218037120d8d73865/FormalConjectures/Wikipedia/SquarePacking.lean) and [Packing Arena](https://github.com/Darkstorme697/PackingArena-Verify/blob/456059aa74a010998c5d2f521776c8af2d651a16/lean/Definitions.lean).
