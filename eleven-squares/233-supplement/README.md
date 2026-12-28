# Eleven squares, completed (2,3,3) computation

On 28 December 2026 the revised verifier returned zero at radius 2.21386685. At level 13 it tested 1,414,400 triples and retained **zero**. The [log](archive/233.txt) and [receipt](archive/receipt.json) record a fresh run from level 4 without checkpoint inputs. GCC 16.2.0 used 10 threads for 1,410.47 seconds.

The [proof supplement](NOTE.md) adds one eight-site exclusion, incorporated into the updated [manuscript](../papers/eleven/main.pdf). The original 30 windows become 31 (three `side_extended` windows), including nine exclusions valid up to 2.214 in place of eight. The two rigidity windows retain their original role. A zero frontier means the covering argument has no unresolved triples. Feasible optimal packings can lie in the rigidity windows.

The new window uses 17 positive integer weights. [short.py](short.py) checks the simpler argument. The [library certificate](candidate/side_extended.cert) uses sharper inequalities. The archived run uses the library version. Earlier frontier counts describe discovery only and are unnecessary for reproduction.

## Reproduction

Run from this directory in the complete distribution. The first three commands need only Python and its standard library. The recorded checks used Python 3.14.8. The last two commands also require GCC with C++17, 128-bit integers and an x86-64 CPU with SSE4.1. Give each build a new directory under a writable parent.

~~~sh
python -I -B check_archive.py
python -I -B candidate/side_extended.py --header
python -I -B ../tests/trace.py
python -I -B fresh.py --out-dir ../../preflight-233 --precheck-only
python -I -B fresh.py --out-dir ../../run-233 --threads 10
~~~

The last command performs the full search. The optional `--native` flag selects the host CPU instruction set. Check the process exit status, final PASS 233 line, empty frontier and new receipt. A differing counter requires investigation even if the last line reports success. The preflight alone cannot certify coverage.

The [archived precheck](archive/precheck.txt) covers all three extended-side windows. Source hashes refer to files inside `candidate/`. The archived runner digest identifies [the original driver](archive/fresh.py.txt). The current [driver](fresh.py) adds cross-checks and a stricter log parser. The recorded binary digest identifies a local build. Binaries may differ with toolchains and compiler options.

Key SHA-256 digests from [receipt.json](archive/receipt.json): `cert233.cpp` `4c4cd56e7b76596dc81a73e5f359d561274ac376cd1584d88ae3d3996b6924d5`, `side_extended.cert` `5bb8446ee0a5ec7094ce7b509625d5e47995dd02cb079ad3ac33d990840c3180`, `side_extended.hpp` `b9c51f766b4f59ea099301caca4da88fe8f89ad1a997104bec5cc9b811c1f50e`, `side_extended.py` `5487cfcb555a97259a8864adf7db5c52cb8d12776aaeabc09ed8c17be0b71736`, `archive/233.txt` `9310a733be0c64a63a47ca5beebed65ad01d906bc38b693625c50b0733821751`.

Kiaelen is project maintainer. OpenAI Codex agents developed this supplement and performed the computation. See the [project credits](../README.md) for earlier contributions. Independent review is pending. Lean verifies the separate upper bound only.
