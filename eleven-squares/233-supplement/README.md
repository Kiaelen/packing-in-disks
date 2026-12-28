# Eleven squares, completed (2,3,3) computation

On 28 December 2026 the revised verifier returned zero at radius 2.21386685. At level 13 it tested 1,414,400 triples and retained **zero**. The [log](archive/233.txt) and [receipt](archive/receipt.json) record a fresh run from level 4 without checkpoint inputs. GCC 16.2.0 used 10 threads for 1,410.47 seconds.

The [proof supplement](NOTE.md) adds one eight-site exclusion to the [earlier manuscript](../papers/eleven/main.pdf). The original 30 windows become 31, including nine exclusions valid up to 2.214 in place of eight. The two rigidity windows retain their original role. A zero frontier means the covering argument has no unresolved triples. Feasible optimal packings can lie in the rigidity windows.

The new window uses 17 positive integer weights. [short.py](short.py) checks the simpler argument. The [library certificate](candidate/side_extended.cert) uses sharper inequalities. The archived run uses the library version. Earlier frontier counts describe discovery only and are unnecessary for reproduction.

## Reproduction

Run these commands here with Python 3 and GCC on an AVX2-capable x86-64 machine. The first two require only the Python standard library. The third builds the full verifier and creates a new root-run directory. Use a clean directory for each rerun.

~~~sh
python -I -B short.py
python -I -B candidate/side_extended.py --header
python -I -B fresh.py
~~~

Check the exit status, final PASS 233 line, empty frontier and receipt. The [archived precheck](archive/precheck.txt) covers all three extended-side windows. Source hashes refer to files inside candidate/. The binary hash identifies the original local build and can vary across machines.

Kiaelen is project maintainer. OpenAI Codex agents developed this supplement and performed the computation. See the [project credits](../README.md) for earlier contributions. Independent review is pending. Lean verifies the separate upper bound only. The paper predates this computational result.
