# Verification record

[All papers](README.md) · [Lean projects](https://github.com/Kiaelen/packing-in-disks-lean#choose-a-project) · [Eleven-square replay](#replaying-the-eleven-square-lean-proof) · [Reproduce the papers](#reproducing-the-papers) · [Arithmetic checks](#independent-arithmetic-checks)

## Certificates and records

**What was checked?** Palomar compares selected Lean theorems with a separate statement of each problem. A signed Packing Arena certificate checks the least radius in the Arena model. It does not cover the classification, capacity or stability theorems. Public listings, registry entries and reviews are tracked separately below.

A dash means no public link is recorded here. Each revision link fixes the exact source for that check. Only Palomar runs explicitly marked **Passed** have a recorded external success.

### Machine checks

| Result | Lean revision | Palomar machine check | Packing Arena signature |
| --- | --- | --- | --- |
| 10 squares | [023ff11e](https://github.com/Kiaelen/packing-in-disks-lean/tree/023ff11e537d44df9e47e0c500cb7f7f792ffcdf/ten) | [Passed · 5 theorems](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/52442244499) · [Release](https://github.com/Kiaelen/packing-in-disks-lean/releases/tag/ten-squares-lean-v1.0.0) | [Certificate](arena/certificates/squincir-10-optimal.certificate.json) · [Run](https://github.com/Kiaelen/packing-in-disks/actions/runs/52495943295) |
| 11 squares | [c7582e67](https://github.com/Kiaelen/packing-in-disks-lean/tree/c7582e67144fba5b44701ab2a544cbd68bf09f8c/eleven) | [Inconclusive · second kernel timed out](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/52759012078) | — |
| 12 squares | [fe2d0786](https://github.com/Kiaelen/packing-in-disks-lean/tree/fe2d078675de09ffbb34d5d1882f7af195ad4f2e) | [Passed · 6 theorems](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/52090664229) | [Certificate](arena/certificates/squincir-12-optimal.certificate.json) · [Run](https://github.com/Kiaelen/packing-in-disks/actions/runs/52099596464) |
| 4 regular hexagons | [fe2d0786](https://github.com/Kiaelen/packing-in-disks-lean/tree/fe2d078675de09ffbb34d5d1882f7af195ad4f2e/hexagons) | [Passed · 3 theorems (joint run)](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/52087392804) | [Certificate](arena/certificates/hexincir-4-optimal.certificate.json) · [Run](https://github.com/Kiaelen/packing-in-disks/actions/runs/52079128452) |
| 5 regular hexagons | [fe2d0786](https://github.com/Kiaelen/packing-in-disks-lean/tree/fe2d078675de09ffbb34d5d1882f7af195ad4f2e/hexagons) | [Passed · 3 theorems (joint run)](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/52087392804) | [Certificate](arena/certificates/hexincir-5-optimal.certificate.json) · [Run](https://github.com/Kiaelen/packing-in-disks/actions/runs/52079133578) |
| [General n · grid bounds and witnesses](eleven-squares/papers/grid/main.pdf) | [52d09d96](https://github.com/Kiaelen/packing-in-disks-lean/tree/52d09d9669dc025be0ce46a1e4851918979e8879/dyadic) | [Passed · 8 theorems](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/52327338078) | — |
| [General n · asymptotic drafts](general-n-asymptotics/) | — | — | — |
<!-- Add a row here for each new checkable result. Link the exact source, the official run and, when available, the signed certificate. -->

The hexagon run passed all six statements, three for each count. The dyadic grid run includes constructions for ten and eleven squares. Its scope excludes exact optimality for those two counts and the separate [asymptotic arguments](general-n-asymptotics/VERIFY.md).

**Eleven squares · Palomar.** In the [30 December 2026 run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/52759012078), the comparison succeeded and Lean’s default kernel accepted the solution. The independent checker `con-ron` ran out of time on both attempts (467 and 232 seconds). The mechanical report records `palomar.second_kernel_inconclusive`. This run did not issue a verification pass. [Palomar’s instructions](https://submit.palomar-registry.org/llms.txt) leave further checking to its maintainers.

**Eleven squares · local checks.** We compared the [ten statements](https://github.com/Kiaelen/packing-in-disks-lean/blob/c7582e67144fba5b44701ab2a544cbd68bf09f8c/eleven/Challenge.lean) and their transitive definitions with the [solution](https://github.com/Kiaelen/packing-in-disks-lean/blob/c7582e67144fba5b44701ab2a544cbd68bf09f8c/eleven/Solution.lean) locally. Comparator accepted the intended export and rejected nine controls, including a missing proof and changes to the boundary convention, height interval and capacity. [Lean’s default kernel and con-ron](#replaying-the-eleven-square-lean-proof) both accepted the same local export of 163,384 declarations including dependencies. The [Arena adapter](https://github.com/Kiaelen/packing-in-disks-lean/blob/c7582e67144fba5b44701ab2a544cbd68bf09f8c/adapters/ElevenArena.lean) is a separate local proof of equivalence with the open-square formulation.

### Public records and reviews

| Result | Packing Arena catalogue | Palomar registration | Public review | Other listings |
| --- | --- | --- | --- | --- |
| 10 squares | — | — | — | [MinMax P05](https://minmaxarena.com/en/problems/tilted-squares-in-circle/p05-n10-v2) |
| 11 squares | — | — | — | [MinMax P05](https://minmaxarena.com/en/problems/tilted-squares-in-circle/p05-n11-v2) |
| 12 squares | [Page](https://packingarena.pages.dev/squincir/#12) · [Record](https://github.com/Darkstorme697/PackingArena-Verify/blob/5b9f3a58bb93c87f344bbee1ffcfce59f6cd5ced/data/records/squincir/12.json) | — | — | [MinMax P05](https://minmaxarena.com/en/problems/tilted-squares-in-circle/p05-n12-v2) · [Friedman](https://erich-friedman.github.io/packing/squincir/) |
| 4 regular hexagons | [Page](https://packingarena.pages.dev/hexincir/#4) · [Record](https://github.com/Darkstorme697/PackingArena-Verify/blob/5b9f3a58bb93c87f344bbee1ffcfce59f6cd5ced/data/records/hexincir/4.json) | — | — | [Friedman](https://erich-friedman.github.io/packing/hexincir/) |
| 5 regular hexagons | [Page](https://packingarena.pages.dev/hexincir/#5) · [Record](https://github.com/Darkstorme697/PackingArena-Verify/blob/5b9f3a58bb93c87f344bbee1ffcfce59f6cd5ced/data/records/hexincir/5.json) | — | — | [Friedman](https://erich-friedman.github.io/packing/hexincir/) |
| General $n$ · grid bounds and witnesses | — | — | — | — |
| General $n$ · asymptotic drafts | — | — | — | — |
<!-- Keep each result in the same order as the machine checks table. Fill only with published records and public reports. -->

**MinMax Arena.** The [28 December 2026 announcement](https://minmaxarena.com/en/news/proofs/2026-12-28) lists the ten- and eleven-square cases. The [ten-square page](https://minmaxarena.com/en/problems/tilted-squares-in-circle/p05-n10-v2) reports a replay of both enumerations. The [eleven-square page](https://minmaxarena.com/en/problems/tilted-squares-in-circle/p05-n11-v2) reports replays of the two global cyclic cases. The site fixes the disk radius at one, so its optimum for the shortest side is the reciprocal of the radius in the papers. The displayed interval for eleven encloses this optimum. These replays concern the [December 28 paper release](https://github.com/Kiaelen/packing-in-disks/releases/tag/disk-squares-2026-12-28).

**Packing Arena.** The table above links to credited records. For the live problem pages, see [10 squares](https://packingarena.pages.dev/squincir/#10) and [11 squares](https://packingarena.pages.dev/squincir/#11). A problem page may list an earlier construction before a proof is added. See [how to verify the signatures](arena/README.md#certificates) and the [ten-square certificate notes](arena/Ten.md). A successful machine check establishes the specified formal statements under its assumptions. It does not establish priority, acceptance by a registry or peer review of the paper.

## Replaying the eleven-square Lean proof

[Proof revision](https://github.com/Kiaelen/packing-in-disks-lean/tree/c7582e67144fba5b44701ab2a544cbd68bf09f8c/eleven) · [Local transcripts and checker (ZIP)](guide/evidence/Eleven-local-replay-c7582e67.zip) · [ZIP checksum](guide/evidence/Eleven-local-replay-c7582e67.zip.sha256)

On 31 December 2026 we completed two local kernel checks of one Lean 4.37.1 solution export. Both kernels accepted the file. The [external run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/52759012078) had a separate time budget and did not finish the second check.

* **What was proved?** Read the ten target statements in [Challenge.lean](https://github.com/Kiaelen/packing-in-disks-lean/blob/c7582e67144fba5b44701ab2a544cbd68bf09f8c/eleven/Challenge.lean). The challenge is a specification with placeholders. The proofs come from a separate [Solution.lean](https://github.com/Kiaelen/packing-in-disks-lean/blob/c7582e67144fba5b44701ab2a544cbd68bf09f8c/eleven/Solution.lean). Read the meaning of the definitions before relying on a comparison.
* **Did the statements change?** `Check.lean` calls Lake.Check to compare the statements and the definitions they use. See `comparison.txt` for the two successes and nine deliberate failures. The incomplete challenge fails when offered as a proof. Eight altered specifications, including one that changes the endpoint of the capacity interval, also fail. `Axioms.txt` lists the three permitted axioms for each target.
* **Which proof did the kernels check?** `local-run.json` identifies the tools, the ten target indices and the export of 912,078,643 bytes. `leanchecker-full.txt` and `con-ron-single.txt` record separate acceptances. The count of 163,384 declarations includes dependencies. The archive omits the large export. A new build may export declarations in a different order. Both kernels should read the same newly generated file.

### Reproduce the positive checks

Start in the `eleven` directory of the pinned Lean revision. Extract the ZIP to a separate directory and set `REPLAY_DIR` to its absolute path. The following Bash commands use the toolchain pinned by the project. The two kernel checks can take hours. Each command should complete successfully before proceeding.

```bash
set -eu
test -f "$REPLAY_DIR/Check.lean"
lake exe cache get
LEAN_NUM_THREADS=2 lake build Challenge Solution
out=$(mktemp -d)
echo "Proof exports in $out"
targets=(
  Quot Quot.mk Quot.lift Quot.ind
  ElevenDisk.isolated ElevenDisk.minimum ElevenDisk.exact_radius
  ElevenDisk.classification ElevenDisk.slider ElevenDisk.distinct
  ElevenDisk.stability ElevenDisk.capacity ElevenDisk.largest_minimum ElevenDisk.equality
  propext Quot.sound Classical.choice
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
  Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList
  Char.ofNat List eagerReduce Nat String String.mk Char
  optParam autoParam semiOutParam outParam
)
lake env leanexport Challenge -- "${targets[@]}" > "$out/challenge.ndjson"
lake env leanexport Solution -- "${targets[@]}" > "$out/solution.ndjson"
lake env lean -j1 -s32768 --run "$REPLAY_DIR/Check.lean" "$out/challenge.ndjson" "$out/solution.ndjson"
lake env con-ron --verified --jobs=1 --progress=90s "$out/solution.ndjson"
lake env leanchecker --from-export "$out/solution.ndjson"
```

The script includes one negative control. The line `REJECT incomplete proof` is expected. This invocation omits the eight modified challenge exports used in the recorded tests. It leaves the fresh exports in the directory printed above.

## Reproducing the papers

Choose the method and version corresponding to the claim. The complete Lean 4.37.1 proofs are in the [companion repository](https://github.com/Kiaelen/packing-in-disks-lean#build-a-proof). The sections below document the original Lean 4.24.0 sources and separate computations in this repository.

### Ten and eleven squares and general bounds

On 28 December 2026 we rebuilt the Lean 4.24.0 sources offline and replayed each module with the Lean kernel. The ten-square project replayed [26 construction and 6 geometry declarations](ten-squares/logs/lean-standalone.txt). The [eleven-square and grid project](eleven-squares/logs/lean.txt) replayed 209 declarations in six modules. No declarations were skipped. The 19 explicit axiom reports listed only `propext`, `Classical.choice` and `Quot.sound`. Counts include auxiliary definitions.

| Claim | Evidence and scope |
| --- | --- |
| Ten squares | [Lean](ten-squares/lean/) handles the construction and selected geometric inequalities. In that edition the lower bound, classification and capacity rely on the [paper](ten-squares/paper/main.pdf) and [finite checks](ten-squares/VERIFICATION.md). The [full Lean proof](https://github.com/Kiaelen/packing-in-disks-lean/releases/tag/ten-squares-lean-v1.0.0) is a separate project. The two implementations tested 62,634,168 and 140,223,402 box products across their levels. Both ended with zero unresolved products. |
| Eleven squares | [Lean](eleven-squares/lean/Eleven.lean) checks a strictly separated witness and the strict upper bound. The [paper](eleven-squares/papers/eleven/main.pdf) uses two computer-assisted branches to prove optimality and classify minimizers. The [four-stage (2,2,4) search](eleven-squares/logs/224.txt) excludes that pattern. An [empty (2,3,3) frontier](eleven-squares/233-supplement/archive/receipt.json) establishes coverage by 31 windows. The paper excludes 29 and analyzes the other two by rigidity and stability. Section 10 describes the [complete Lean 4.37.1 proof](https://github.com/Kiaelen/packing-in-disks-lean/tree/c7582e67144fba5b44701ab2a544cbd68bf09f8c/eleven) with different checks. The [coordinate comparison](eleven-squares/comparison/) includes the root-box inclusion test. |
| General grid | [GridCutoff.lean](eleven-squares/lean/GridCutoff.lean) includes the rectangular cutoff, bounds on cell labels and dyadic radius bounds. The algorithmic results in the [grid paper](eleven-squares/papers/grid/main.pdf) and [exact algorithm paper](eleven-squares/papers/exact/main.pdf) require separate mathematical review. |

The long searches retain their original transcripts and source hashes. The updated wrappers, input checks and [trace tests](eleven-squares/tests/trace.py) have been tested separately. Checking a transcript establishes internal consistency and correspondence to archived files. A fresh search uses the full commands in the [reproduction guide](eleven-squares/README.md). Each distributed project has a `SHA256SUMS` file. Verify it before building.

#### Eleven-square replay on 30 December 2026

Both finite searches were rerun from their initial domains using GCC 16.2.0, Python 3.14.8 and the distributed drivers on 64-bit Windows. The (2,2,4) replay used three workers. It matched all seven intermediate file digests in the [original log](eleven-squares/logs/224.txt), with zero survivors among the final 166,512 products. The (2,3,3) replay used eight workers and native CPU instructions. Its 17 source hashes and all ten levels of counts matched the [archived receipt](eleven-squares/233-supplement/archive/receipt.json). At level 13 the verifier tested 1,414,400 triples and left none outside the 31 windows. The manuscript explains the remaining window arguments. The archived logs retain their original timestamps.

The [algebraic comparison](eleven-squares/comparison/) also verifies 24 contact identities and 576 derivatives, projects the formal box inside both contraction boxes, and checks the slider endpoints and the printed constants. These computations relate the two descriptions. The new formal proof uses its own checked subdivisions.

## Original full proofs in Lean 4.24.0

The three original projects cover twelve squares and four and five regular hexagons.

Checked on 27 December 2026 with Lean 4.24.0. The proof projects pin Mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. Public theorem reports were checked for exactly `propext`, `Classical.choice` and `Quot.sound`. There are no admitted cases, project axioms or native evaluation axioms in these proofs.

| Project | Modules | Public axiom checks | Declarations replayed | Record |
| --- | ---: | ---: | ---: | --- |
| Four regular hexagons | 19 | 7 | 264 | [Log](four-hexagons/verification.txt) |
| Five regular hexagons | 26 | 7 | 454 | [Log](five-hexagons/verification.txt) |
| Twelve squares, including variable sides | 69 | 9 | 19,782 | [Log](twelve-squares/verification.txt) |

### Rebuild the three original projects

Each `lean` directory is a separate Lake project, pinned to Lean 4.24.0 and Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. With Elan, Git and Python 3.9 or later, enter **one** of the directories below and run the indicated commands. The first download needs a network connection. Large numeric proofs are resource intensive. Use one project at a time on a small machine.

| Directory | Commands |
| --- | --- |
| [twelve-squares/lean](twelve-squares/lean/) | `lake exe cache get` then `python check.py --batch 1 --replay` |
| [four-hexagons/lean](four-hexagons/lean/) | `lake exe cache get` then `python check.py --workers 1 --replay` |
| [five-hexagons/lean](five-hexagons/lean/) | `lake exe cache get` then `python check.py --workers 1 --replay` |

The Python drivers for these three projects invoke Lean. Those proofs do not depend on Python results. Each `verification.txt` records the checked theorem names, axiom sets and replay counts. The `--replay` option invokes the Lean kernel a second time.

## What each check means

1. Lake builds each project from Lean source. The mathematical statements have no external certificate hypotheses. Imported declarations from Lean and its libraries are trusted. See the top-level declarations linked from the [release overview](README.md).
2. The checker invokes Lean on the theorem files and parses `#print axioms` for each audited statement. This tests the dependencies of the theorem. Reading the definitions is still essential to assess whether they express the intended mathematics.
3. The optional `Audit.lean` driver uses `Lean.Environment.replay` on local module data with the imported environment. This is a repeated check with the same kernel. Counts include compiler-generated declarations and are per module. Three partial compiler helpers in the square project were skipped by this replay driver. Their names are in the log. The fresh square build covers all 69 modules. The 68 dependencies of the revised `DiskScore` were byte-identical to the previously replayed objects. The new `DiskScore` replay checked all 42 of its declarations. The provided driver runs the whole check in one invocation.
4. The single-file [Arena ports](arena/) use a separate version of Lean and different definitions of packing. Their role is to connect the stated least radii to those exact definitions. A successful local compilation is distinct from a certificate issued by the Arena judge.

## Independent arithmetic checks

Run the following commands from the repository root using Python 3.9+ and its standard library. They require no network access. These implementations and the Lean proofs were developed in the same research project.

    python five-hexagons/checks/check_five.py --all
    python twelve-squares/checks/replay.py
    python twelve-squares/checks/verify.py
    python twelve-squares/checks/circle_score.py
    python twelve-squares/checks/weights.py

The first reconstructs 17 exact Bernstein inequalities for the five-tile proof. For the square estimates, `replay.py` uses directed intervals at scale 10²⁰ and alternating series. A secondary numerical cross-check, `verify.py`, uses a quadtree. It derives absolute error bounds of 1,389 units for the count comparison and 2,133 units per score at scale 10¹⁶. Neither supplies results to Lean. The program `circle_score.py` generates the twelve-square optimum using exact integer geometry in tenths of the radius, validates every vertex and every pair, then prints the center and half-edge representation on a grid of step 10⁻⁹.

The two weight enclosures in Section 3 of the square paper are proved by `wt127_box` and `wt57_box` in [Geometric.lean](twelve-squares/lean/Geometric.lean) using a square-root mesh of 10⁻²⁸. The fixed-point replay returns a slightly wider interval for the weight at radius 1.27. To reproduce both printed bounds directly, [weights.py](twelve-squares/checks/weights.py) solves the two derivative equations with exact rational arithmetic and encloses each square root between consecutive multiples of 10⁻³⁰. It also verifies both reference scores independently using circular segments.

## Reading the papers

Run `pdflatex -no-shell-escape -halt-on-error main.tex` three times from the directory containing the relevant `main.tex` file. Each uses `amsart` with the references in the source, vector figures, and no custom class or external programs. The PDFs were checked using TeX Live 2025.

The [revised eleven-square paper](eleven-squares/papers/eleven/) has its own [clean build instructions](eleven-squares/README.md#rebuilding-the-eleven-square-paper). Its source archive includes 16 TeX files. The construction and diagram are typeset from those files.

### Original twelve-square and regular-hexagon papers

The figure in each paper is a schematic drawn from the stated coordinates. Exact constants, bounds and equality conditions are in the text and the Lean source. Each `source.tar.gz` contains only `main.tex` and the figure it uses. Clean-directory builds with pdfLaTeX on TeX Live 2025 reproduced the supplied PDFs byte for byte in our environment with `SOURCE_DATE_EPOCH=1798358400` and `FORCE_SOURCE_DATE=1`. Toolchain and font versions may affect PDF bytes elsewhere.

### Twelve squares

The reference array is a four-by-four grid without the corner cells. One radial measure forces four centers into the unit disk. A second measure supported inside the array gives sharp, distinct score minima for the two classes of cells. The formal interval proof checks 6,130 leaves.

For the [unit-disk problem P05](https://minmaxarena.com/en/problems/tilted-squares-in-circle/p05-n12-v2) we allow **unequal** side lengths. The greatest possible minimum side length is $1/\sqrt5$. Every side length must equal this number at an optimum. [DiskScore.lean](twelve-squares/lean/DiskScore.lean) proves both assertions and identifies the scaled array, including its interiors, under one common rotation and a permutation. [An integer construction](twelve-squares/checks/circle_score.py) attains the bound on the site's decimal grid.

MinMax Arena [lists the case as proved](https://minmaxarena.com/problems/tilted-squares-in-circle/p05-n12-v2) and links to release v1.0.0. Its [27 December 2026 proof announcement](https://minmaxarena.com/en/news/proofs/2026-12-27) identifies P05, $n=12$.

### Regular hexagons

For four tiles a linear projection bound forces their assigned directions to be a quarter turn apart. Equality forces two alternating types. For five tiles the sharp projection bound has a whole interval of contact. A piecewise trigonometric majorant and seventeen rational polynomial checks give the pentagonal arrangement.

Earlier releases remain available for [ten squares](https://github.com/Kiaelen/packing-in-disks/releases/tag/ten-squares-v1.0.0) and [twelve squares](https://github.com/Kiaelen/packing-in-disks/releases/tag/twelve-squares-v1.0.0).
