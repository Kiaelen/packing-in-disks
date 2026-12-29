# Reproducing the snapshot

Use the root of this directory as the working directory. All Python programs use the standard library. Use current Python 3 with assertions enabled. The local import of enclose.py in the main annulus verifier requires the script directory on the Python search path.

## Numerical parts used by the main bounds

```sh
python -B continuum/verify.py
python -I -B continuum/annulus-independent.py
python -I -B continuum/smoothcert.py
g++ -std=c++17 -O3 -Wall -Wextra -Werror -D_GLIBCXX_ASSERTIONS -fsanitize=undefined -fsanitize-undefined-trap-on-error construction/certify.cpp -o certify
./certify 20 512 16
./certify 64 32768 24 trace > fresh.log
python -I -B parallel/audit_construction.py fresh.log 64 32768 24
```

Use GCC with signed 128-bit support. On Windows run the generated executable with its .exe suffix. The triangle check and large construction can take minutes. Keep output files outside the published directory when checking an unmodified copy. No network or GPU is needed.

| Part | Expected result | Scope |
| --- | --- | --- |
| [Annulus](continuum/primary.log) | 3,420 intervals and 267 step reductions | Verifies the continuation estimates for the calibration. |
| [Separate annulus computation](continuum/separate.log) | 2,801 intervals and 120 subdivisions | Uses Gauss–Legendre bounds. See [error estimates](continuum/referee-field.md). |
| [Local triangles](continuum/smooth.log) | K = 24, 6,560,397 nodes for three real vertices, depth 50, plus three auxiliary cases | Tests the finite geometric inequality, including signed edge corrections. |
| Smaller construction | 9,703 witnesses, waste ticks 2799472726 | Rational tilted strings at height 20. |
| [Larger construction](construction/replay64.log) | 1,926,367 witnesses, 29,639 slope pairs, gain ticks 302334172, waste ticks 2697665828 | C++ generates and checks the local schedules. The Python program separately integrates the recorded scores. |

The full replay log in this snapshot has SHA-256 `299efe16c3046afcc5c83464bca9afcf3418f88a3f251779b113f241ed6dd1bc`. A repeat run produced the identical file. Platforms that translate line endings can produce different byte hashes. Running the Python integration with no arguments uses the supplied log. The arithmetic does not establish that the underlying geometric estimates apply to every packing. Those deductions are in the papers.

## Consistency tests

```sh
python -I -B parallel/check_projection.py
python -I -B parallel/check_interface.py
python -I -B construction/check_insertion.py
python -I -B transport/tree.py
```

Expected counts are 2,500 seeded projection draws, 183,984 overlap tests in 15 finite cases, 16,560 contacts and 30 integral comparisons, and three small rational tree examples. These tests do not verify the asymptotic or measure-theoretic proofs. The two prescribed angles argument needs no finite computation.

## Documents and integrity

Each PDF is compiled inside its own folder with pdfLaTeX. Repeat until references stabilize, for example three runs of `pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error fourfold.tex` in continuum. Source files without matching PDFs in that folder and in convex are included by the main document. A TeX Live installation with AMS classes, Latin Modern, microtype, hyperref, booktabs and TikZ suffices. There are no external figures or shell-escape steps.

Check the shipped files with `sha256sum -c SHA256SUMS` before rebuilding. The manifest covers the files in this snapshot except itself. Generated PDFs can vary with the TeX distribution and build environment. No Lean files or external review certificates are part of this release.
