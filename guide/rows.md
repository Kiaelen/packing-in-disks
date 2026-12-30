# Rows, lattice points in an ellipse and the eleven-square example

[Original note in Chinese](../general-n-probes/02-rows.md) · [Off-center chords](waste.md) · [Later large-scale drafts](../general-n-asymptotics/README.md) · [Reading guide](README.md)

This is an English version of the exploratory note. Its calculations distinguish three models.

* **Unrestricted.** Every square may rotate independently.
* **Parallel.** All squares share the same edge directions.
* **Rows.** Choose those common directions as axes. Any two distinct center heights must differ by at least one. Each row may slide horizontally on its own.

The last requirement matters even when only eleven tiles are involved. The statements below keep the models separate.

## An exact one-dimensional formula for rows

Write $x_+=\max(x,0)$ and put

$$
F_R(y)=\left\lfloor2\sqrt{(R^2-y^2)_+}\right\rfloor.
$$

In a row centered at height $y$, the two far corners of each tile must lie on or inside the chord at height $|y|+1/2$, after reflection if necessary. At most $F_R(|y|+1/2)$ tiles fit. A tight row centered horizontally attains that number.

The rows can be moved toward the horizontal diameter until their heights belong to $j+t$ for integers $j$. If the nearest nonnegative and negative heights are $a,-b$, then $a+b\ge1$. Choose $t$ in $[0,1]\cap[1-b,a]$. Move those rows to $t$ and $t-1$, and bring each more distant row to unit spacing on its own side. No absolute height increases. If all rows lie on one side, put the innermost at zero. Reflection reduces the range to $0\le t\le1/2$. Consequently

$$
M_{\rm row}(R)=\max_{0\le t\le1/2}\sum_{j\in\mathbb Z}F_R(|j+t|+1/2).
$$

Only finitely many terms can be nonzero for fixed $R$. Each has finitely many jumps and is upper semicontinuous because contact is allowed. The maximum is attained at an endpoint or a jump. Enumerating these gives an exact algorithm. The [sample script](../general-n-probes/probe.py) tests just 33 shifts and gives a constructive lower bound on capacity.

## Eleven and twelve appear at the same radius in the row model

Suppose $R<\sqrt{5}$. No row holds more than four tiles. A row of four requires $|y|<1/2$, so there is at most one such row. Three rows therefore hold at most ten. Five rows need vertical span at least five, greater than the diameter.

For four rows, compress and reflect as above. The possible heights are $t-2,t-1,t,t+1$, since a row at $2+t$ or beyond cannot hold a tile, and more distant negative heights also fail. Their respective upper bounds are $1,3,4,3$. Reaching eleven requires at least one tile in the first row and three in the last. Hence both

$$
t>5/2-\sqrt{19}/2,\qquad t<\sqrt{11}/2-3/2.
$$

These contradict $\sqrt{19}+\sqrt{11}<8$. At $R=\sqrt{5}$ the shift $t=1/2$ gives the rows $2,4,4,2$. Removing a square gives eleven. Thus

$$
R^{\rm row}_{11}=R^{\rm row}_{12}=\sqrt{5}.
$$

The [unrestricted construction](../eleven-squares/lean/) for eleven fits in a smaller disk. Even the [parallel model](../eleven-squares/papers/parallel/main.pdf) gives a smaller radius. The row condition can discard useful parallel configurations.

## Why the sampled waste is close to three times the radius

Put $s=t-1/2$. Reindex the rows on the two sides to get the exact count

$$
N_R(t)=\sum_{j\in\mathbb Z}F_R(j+s)-F_R(s).
$$

The sum counts lattice points with positive integer first coordinate $m$ in the shifted ellipse $m^2/4+(j+s)^2\le R^2$. The full count is $2\pi R^2+o(R)$ uniformly in the shift. The axis $m=0$ contributes $2R+O(1)$ points and the others pair by sign. Finally subtract $F_R(s)=2R+O(1)$ to obtain

$$
N_R(t)=\pi R^2-3R+o(R).
$$

Uniformity lets us take the maximum over $t$. Inverting this estimate gives $R_n^{\rm row}=\sqrt{n/\pi}+3/(2\pi)+o(1)$. The row construction gives an upper bound for unrestricted packings. It does not determine their coefficient.

### A short proof of the uniform ellipse estimate

For $K=\{(x,y):x^2/4+y^2\le1\}$ fix $\varepsilon>0$ and take a nonnegative smooth kernel of integral one supported inside the disk of radius $\varepsilon$. Convolve the indicators of $(R-\varepsilon)K$ and $(R+\varepsilon)K$ with this kernel. Since $K$ contains the unit disk, these bound the indicator of the closed ellipse $RK$ from below and above. After periodization, the constant coefficients are $2\pi(R\pm\varepsilon)^2$.

Use $\widehat f(k)=\int_{\mathbb R^2}f(x)e^{-2\pi i k\cdot x}\,dx$ and take $R>\varepsilon$. For a nonzero frequency $k$, apply the divergence theorem in its direction. The Fourier coefficient of the indicator of $rK$, divided by $r=R\pm\varepsilon$, becomes a boundary oscillatory integral on $K$ with absolute value at most $\operatorname{perimeter}(K)/(2\pi\|k\|)$. Parameterize the boundary by $(2\cos u,\sin u)$. For fixed $k$ the phase has just two stationary points. Remove arbitrarily small neighborhoods of them and integrate by parts on the remaining arcs to see that the integral tends to zero as $r$ tends to infinity.

We have $r/R\le2$. Rapid decay of the kernel's Fourier coefficients gives $\sum_{k\ne0}|\widehat\varphi_\varepsilon(k)|/\|k\|<\infty$. Dominated convergence applies to the sum of absolute values of the nonzero modes. A shift changes only the phase factor $e^{2\pi i k_2s}$, so the nonconstant part of each smoothed count is $o_\varepsilon(R)$ uniformly. First let $R$ tend to infinity and then let $\varepsilon$ tend to zero.

## A lower bound for all parallel packings

Slice horizontally in the common frame. Almost every chord cuts each tile that it crosses in a segment of length one. The unused area is therefore at least

$$
I(R)=\int_{-R}^R \{2\sqrt{R^2-y^2}\}\,dy
=\pi R^2-\sum_{k=1}^{\lfloor 2R\rfloor}\sqrt{4R^2-k^2},
$$

where braces denote the fractional part. Average $\sum_j F_R(j+s)$ over one period to obtain $I(R)=R+o(R)$. Average row waste is $I(R)+\int_{-1/2}^{1/2}F_R(s)\,ds$. Independent rotations change the slice lengths, so this rounding step no longer applies. The [later parallel draft](../general-n-asymptotics/parallel/unified.pdf) investigates a sharper estimate.

## Sample calculations

Run `python -I -B probe.py` in [general-n-probes](../general-n-probes/). The row count uses integer comparisons. The fifth column of the script, average row waste divided by $R$, is omitted below. Sampling neither enumerates all parallel or unrestricted packings nor proves an asymptotic formula.

| $R$ | Count found among 33 shifts | Waste divided by $R$ | $I(R)/R$ |
| ---: | ---: | ---: | ---: |
| 5 | 65 | 2.708 | 1.185 |
| 10 | 285 | 2.916 | 1.131 |
| 20 | 1200 | 2.832 | 1.093 |
| 40 | 4910 | 2.914 | 1.066 |
| 80 | 19874 | 2.902 | 1.046 |
| 160 | 79955 | 2.936 | 1.033 |
| 320 | 320749 | 2.969 | 1.023 |

**Rounding note.** At $R=160$ the script prints $I(R)/R=1.032867$ to six decimal places. The table here rounds this value to $1.033$. The archived Chinese table shows $1.032$. The tile count and the argument are unchanged.
