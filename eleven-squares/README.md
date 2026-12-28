# Eleven unit squares in a disk

**Research snapshot, 28 December 2026.** The [new (2,3,3) supplement](233-supplement/) records a successful full replay with an additional window. The original PDF states a conditional theorem and predates this update. Independent review is pending.

## What has been checked

* [Eleven unit squares](papers/eleven/main.pdf) gives the contact solution, the local analysis and the reduction to two cyclic gap patterns. At radius at most 2.214, the reduction leaves three centers inside the open unit disk. The labels count the outer centers between successive inner centers. The four-stage run excludes **(2,2,4)** up to 2.21386685. The revised (2,3,3) check leaves no unresolved triples.
* [Lean statements and dependencies](lean/README.md) describe a separate formal proof. `Eleven.certified` supplies a packing at the exact decimal radius 2.213866846133286448840043 with strictly separated closed squares. `Eleven.strict_upper` gives $R_{11}<2.213866846134$. Neither result asserts optimality. The covering arguments use mathematics in the paper and external programs.
* [Parallel squares](papers/parallel/main.pdf) treats the restricted problem, with optimum about 2.21564940329524, and proves an exclusion for small rotations.
* [Grid bounds](papers/grid/main.pdf) treats arbitrary $n$ and continuous rotations. Lean proves the dyadic bounds $\sqrt W/M\le R_n\le\sqrt W/(M-1)$ for the integer minimum $W$ defined there. Computing that minimum still involves continuous directions.
* [Exact disk packing](papers/exact/main.pdf) gives a theoretical algorithm for a fixed family of convex polygons. Its complexity argument is a mathematical result in the manuscript. This archive contains no general-purpose implementation of that algorithm.

Kiaelen maintains this project. OpenAI Codex agents developed the proofs and programs and drafted the papers. Gemini agents contributed exploratory arguments, manuscript text and reviews. The papers describe the contributions in detail. The starting arrangement is credited to Milan Kovacic. See the [data provenance and CC BY 4.0 attribution to Yanis Gomes](lean/README.md#eleven-square-data-provenance). These are research drafts. No claim of priority or independent peer review is made.

## Reproduction guide

Start in `eleven-squares/`. Check the original bytes before building. On systems with GNU coreutils run `sha256sum -c SHA256SUMS`. The manifest covers every other distributed file here. It verifies integrity only. Keep Python assertions enabled and check the exit status of each command.

The recorded machine used 64-bit Windows, Python 3.14.8 and GCC 16.2.0. The Python calculations use the standard library. Use a C++17 compiler with GCC extensions including 128-bit integers, an x86-64 processor with SSE4.1 and a writable temporary directory. Compilers and `python` should be on PATH. On Windows use the corresponding `.exe` names. The large runs can take hours and use substantial memory. Run them separately.

### Lean 4.24.0

Use the prebuilt mathlib revision pinned in [lean/README.md](lean/README.md). Replace the three example paths below. Use a fresh writable output directory.

```sh
python -I -B lean/verify.py --lean /path/to/lean --mathlib /path/to/mathlib --out-dir /tmp/eleven-lean
python -I -B lean/verification/derive.py
```

The first command compiles six proof modules and runs `Replay.lean` against the imported environment. Compare [the log](logs/lean.txt) for 209 declarations and zero skips. The second command [regenerates the rational table](logs/witness.txt) from the local contact model. The formal proof takes its constants directly from the checked source.

### Geometry and finite checks

```sh
python -I -B checks/eleven/certify11.py
python -I -B checks/eleven/rival_witness.py
python -I -B verify.py angles
python -I -B verify.py windows
python -I -B verify.py audits
python -I -B verify.py terminal
```

| Command | Role | Recorded output |
| --- | --- | --- |
| `certify11.py`, `rival_witness.py` | Contact equations, enclosures and the auxiliary configuration | [Rational checks](logs/rational.txt) |
| `angles` | Radial reduction, outer gap and arc bounds, sparse and four-inner cases | [Angle checks](logs/angles.txt) and [reduction](logs/rational.txt) |
| `windows` | Rebuild the local certificates, expanded windows, tilt, side and fringe checks | [Windows](logs/windows.txt), [expanded](logs/expanded.txt), [rings](logs/rings.txt) |
| `audits` | Stability, data consistency and adapter checks | [Audits](logs/audits.txt) and [reviewed file names](logs/window-review-hashes.txt) |
| `terminal` | Terminal arithmetic, rejection rules and both template widths of the conditional test | [Terminal tests](logs/terminal.txt) |

These checks do not run either full search. Some historical logs show relative scratch paths for executables. The wrappers build fresh temporary copies. Names in the middle column of the reviewed-file list refer to the review copies. The last column gives the matching distributed source.

### Full (2,2,4) replay

```sh
python -I -B checks/eleven/224/replay.py --threads 3 --native
```

See the [branch guide](checks/eleven/224/README.md) and [complete transcript](logs/224.txt). The successive retained counts are 571517, 192893, 10194 and 0. The last stage tests 166512 children. The SHA-256 of the empty cover file, including its count field, is `af5570f5a1810b7af78caf4bc70a660f0df51e42baf91d4de5b2328de0e83dfc`.

The transcript identifies its [original replay driver](logs/224-original-driver.py.txt) as `replay.py`. The distributed driver additionally fingerprints six upstream files and records the successful angle check explicitly. The solver sources are unchanged. Use `--quick` for a [smoke test](logs/224-quick.txt) with no exclusion claim.

### Completed (2,3,3) computation

Use the [supplement](233-supplement/) for the successful run. The following commands reproduce only the earlier 30-window version, which left unresolved triples.

```sh
g++ -std=c++17 -O3 -march=native -fwrapv -fno-strict-aliasing -Wall -Wextra -Werror checks/eleven/cert233.cpp -o cert233
./cert233 10
```

The argument sets the worker count. Keep stdout and stderr. Check the source hashes before and after the run. The required outcome is a normal zero exit with an empty frontier and the final `PASS 233` line at radius at most 221386685/100000000. An interrupted run, progress counters or an `UNRESOLVED` message cannot be used to infer exclusion. No partial search log is included.

### Companion calculations and manuscripts

```sh
python -I -B checks/cells.py --test
python -I -B checks/parallel/parallel_cover.py
python -I -B checks/parallel/parallel_root.py
python -I -B checks/parallel/parallel_near.py
```

The first command checks grid examples. The last three correspond to the parallel cover, its algebraic optimum and the small-rotation exclusion. For each paper, change into its directory under `papers/` and run `pdflatex -no-shell-escape -halt-on-error main.tex` twice. The archived PDFs were built with TeX Live 2025. Rebuilt timestamps and byte hashes may differ.
