# Eleven squares, three inner centers and gap counts (2,2,4)

This check excludes a specific branch for eleven closed unit squares with disjoint interiors in a disk of radius at most \(221386685/10^8=2.21386685\). A center is inner when its distance from the disk center is strictly below one. The branch has exactly three inner centers and eight outer centers. In cyclic order the numbers of outer centers in the successive inner gaps are 2, 2 and 4. No hypothesis of parallel orientations is used.

## Replay

Run from the repository root with Python 3.10 or later and a 64-bit GCC toolchain supporting C++17, threads and signed 128-bit integers. No Python packages are needed.

```text
python -I -B checks/eleven/224/replay.py
```

This one command performs the short checks, compiles the production sources and runs the four stages below in order. It requires the shared headers in the parent directory. For the full geometric statement, also run the three prerequisite checks listed below. The 224 driver has no option for importing a checkpoint, resuming a stage or changing the mathematical parameters.

For the short independent checks alone, use the following command. This mode makes no exclusion claim.

```text
python -I -B checks/eleven/224/replay.py --quick
```

A run with retained diagnostics can use a writable parent directory and a new log filename.

```text
python -I -B checks/eleven/224/replay.py --threads 3 --native --work-dir scratch --keep --log replay224.txt
```

* `--work-dir` selects a parent. A newly created, empty subdirectory holds all executables, checkpoint files and stage logs. The default uses the system temporary directory and removes that run's temporary files on exit. `--keep` preserves them and displays the path.
* `--threads` accepts 1, 2 or 3 production workers and defaults to 3. The short checks use one worker. `--native` adds `-march=native` to production builds. Omit it when the compiler or target lacks that option. `--cxx` accepts a compiler executable, defaulting to `g++`.
* `--log` creates a new transcript with exclusive access. Choose another filename for a new run. Files supplied in this repository are records of earlier runs and are never inputs to the replay.
* Allow about 1.5 GiB of working memory and tens of minutes on a recent laptop for a three-worker run. The short checks use only a small subgraph for the dense transition comparisons. Machine speed, compiler and available memory affect the run time.

## Prerequisites

The following checks in `checks/eleven` apply at \(R\le2.214\). They supply the local inner constraint \(x<0.84\), the lower bound \(38328/1024\) degrees on the outer center gap, and the lower bound \(40730/1024\) degrees on the width of the outer arc component of the circle of radius 1.333. Run the compiled programs from the shell in the usual way for the host system.

```text
python -I -B checks/eleven/reduct.py
g++ -std=c++17 -O3 checks/eleven/outer_gap.cpp -o outer_gap
./outer_gap
g++ -std=c++17 -O3 checks/eleven/arc224.cpp -o arc224
./arc224
```

## What the driver verifies

| Stage | Radius | Inner subdivision | Raw products | Retained |
|---|---:|---|---:|---:|
| 1, `z214.cpp` | 2.214 | Full root, then exponents 4 through 7 | 16,293,648 | 571,517 |
| 2, `target224.cpp` | 2.21386685 | Exponent 8 | 35,840,288 | 192,893 |
| 3, `strong224.cpp` | 2.21386685 | Same rectangles, no size deferrals | 192,893 | 10,194 |
| 4, `strong224.cpp` | 2.21386685 | Selected coordinates bisected | 166,512 | 0 |

Every packing in the smaller disk is also in the larger one. Stage 2 rebuilds its outer grid, angular costs and stresses at the smaller radius. Its 192,893 retained products consist of 2,644 deferred before the full coarse pass and 190,249 deferred before the fine pass. The last two stages use size thresholds exceeding eight times the respective grid sizes. The final 10,194 parents expand in two batches to 163,024 and 3,488 products.

The C++ programs operate on fixed local filenames with fixed stage parameters. The first three return 1 for their expected nonempty covers. The last returns 0 only after writing a zero-count cover. The Python driver additionally checks for rejected unknown arguments, complete group logs, unchanged source files and all seven checkpoint digests. `coverage224.py` uses exact integer intersection tests, rebuilds the parent order and subdivision counts, and checks the ancestry of every retained product. A digest or an empty output file alone cannot certify an exclusion. The driver requires all checks before printing `PASS 224`.

## Evidence and limits

The [mathematical argument](METHOD.md) explains the lift, separation, arc, profile and propagation bounds. [Stress inequalities](STRESS.md), [tilted contacts](TIE224.md) and [angular optimization](SLOPE224.md) justify the local exclusions. [Implementation audit](AUDIT.md) records the independent checks of sign conventions, integer ranges, initialization and the accelerated propagation. The archived [replay transcript](../../../logs/224.txt) records the toolchain, source hashes and intermediate counts.

The replay is a computer-assisted argument in C++ and standard Python. It covers the stated gap pattern only. It does not establish the remaining (2,3,3) case or rely on a formal proof assistant.
