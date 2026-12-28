# Ten unit squares in a disk

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Verification log](logs/finite.txt) · [中文导读](README.zh.md) · [Prior work](PRIOR.md)

**Computer-assisted proof for review.** We allow each of the ten closed unit squares to translate and rotate independently. Interiors are pairwise disjoint. The paper proves a minimum enclosing radius of $3/\sqrt{2}$ and classifies all equality cases. This disk holds at most ten unit squares. For ten possibly unequal squares in a unit disk, the maximum possible shortest side is $\sqrt{2}/3$. At equality all ten sides have that length.

## A continuous family of optimal packings

After a common rotation and relabeling, all squares are parallel. Four centers are $(\pm 1,\pm 1)$. The upper and lower axial centers are $(0,b_+)$ and $(0,-b_-)$, where $1\le b_\pm\le L$ and $L=(\sqrt{17}-1)/2$. The middle row has four centers $(t_i,0)$ with $-L\le t_1$, $t_{i+1}-t_i\ge 1$ and $t_4\le L$. Every such choice works. See Figure 1 in the paper.

[Erich Friedman](https://erich-friedman.github.io/packing/squincir/) recorded the construction in 1997. [T.-A. Vu-Le's research notes](https://github.com/vltanh/lean4-squares-in-circles/pull/12) contain the earlier center-radius reduction, a five-center argument and the classification with four fixed corners. The paper extends the angular test, combines eleven weighted circles with a second cutoff, and bounds chains of intervening squares to handle the remaining three-center case. It then forces the four corners. The references and [search log](logs/public-search.tsv) document the scope of the prior-work check. No priority claim is made.

## Reproduce the finite checks

From this directory, use Python 3.10+ and a C++17 compiler with signed 128-bit integer support. The default is GCC. The calculations use no network, input files, optimization solver or external Python packages.

```sh
python -I -B verify.py
python -I -B verify.py --all
python -I -B verify.py --all --checked
```

The first command verifies the two finite computations in Sections 3 and 5 with [measure.py](checks/measure.py) and [three.cpp](checks/three.cpp). The second adds a shorter five-center check, an implementation using a different method for angular separation, and regression tests. The third enables undefined-behavior traps and library assertions under GCC. The [ordinary](logs/finite.txt) and [checked](logs/finite-checked.txt) runs gave identical output. The main enumeration ends with zero unresolved boxes at depth eight. Both implementations rely on the geometric arguments in the paper.

## Lean scope

Lean 4.24.0 checks the [construction for all admissible parameters](lean/Construction.lean) and [selected auxiliary inequalities](lean/Geometry.lean). The general lower bound, necessity of the equality conditions and capacity conclusions still rely on the paper and the finite checks. The full result has no Lean certificate.

```sh
cd lean
lake exe cache get
lake build
lake env lean -s32768 -j1 --run Audit.lean Construction
lake env lean -s32768 -j1 --run Audit.lean Geometry
```

[Kernel replay](logs/lean-lake.txt) checked 26 and 6 declarations, respectively, with none skipped. Additional [verification notes](VERIFICATION.md) include the per-level counts and a correction made to the second implementation during review. To check the archive contents run `sha256sum -c SHA256SUMS` from the directory containing this file.

## Provenance

[Kiaelen](https://github.com/Kiaelen) maintains the project. OpenAI Codex agents developed the proof, verification programs and partial formalization, and wrote the manuscript. A Gemini agent contributed an exploratory angle test and reviewed the notes, computations, equality argument and manuscript. The paper has no personal byline. Independent review is welcome.
