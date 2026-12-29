"""Exact spot checks for Sections 3 and 4 of extension.tex.

Each tilted end lies in an enclosing parallelogram bounded by its
lower and upper affine lines, with vertical drift in [0,k/(2D^2)].
This checks contacts with existing rows and new central rectangles
at extremal phases and seam positions, and checks the signed integrals.
These finite checks are separate from the mathematical argument.
"""
from fractions import Fraction as F
from itertools import product

HALF = F(1, 2)


def test(A: int, k: int, q: F) -> int:
    D = A * k
    M = 10 * D
    t = F(1, A)
    eps = t**3
    delta = F(k, 2 * D**2)
    gL = lambda x: q - 20*t + (-q + 40*t) * F(x, D)
    gR = lambda x: q + 20*t + (-q - 40*t) * F(M - x, D)
    count = 0

    def separate(x1, x2, g, i, X1, X2, Y1, Y2):
        nonlocal count
        count += 1
        a, b = max(x1, X1), min(x2, X2)
        if a >= b:
            return
        lo = i + min(g(a), g(b))
        hi = i + 1 + max(g(a), g(b)) + delta
        if not (hi <= Y1 or lo >= Y2):
            raise ArithmeticError((A, k, q, a, b, lo, hi, Y1, Y2))

    for i, off in product((0, 1, k//2, k-2, k-1), (-HALF, HALF)):
        c = 4*i + off
        X = c + 10*t
        ends = ((X, X+D+t, gL), (X+M-D+t, X+M+2*t, gR))
        for j, off2 in product(range(i-2, i+3), (-HALF, HALF)):
            z = 4*j + (off if j == i else off2)
            for x1, x2, g in ends:
                separate(x1, x2, g, i, -M, z+eps,
                         j+q-2*eps, j+q+1+2*eps)
                separate(x1, x2, g, i, M+50*t+z-4*eps, 2*M,
                         j+q-2*eps, j+q+1+2*eps)
                if 0 <= j < k:
                    separate(x1, x2, g, i, z+11*t+D, z+11*t+M-D, j, j+1)

    def integral(g, a, b):
        return (g(a)+g(b)) * F(b-a, 2)

    step = 4*(k-1)
    left = integral(gL, 100, 100+step)
    right = integral(gR, M-100, M-100+step)
    if abs(right-left) > 200*k*t:
        raise ArithmeticError("signed integral cancellation")
    return count


if __name__ == "__main__":
    count = sum(test(A, k, q) for A, k, q in product(
        (10000, 100003), (1000, 10001, 10**6),
        (-HALF, F(-1, 250), F(0), F(1, 250), HALF)))
    print("PASS", count, "contact tests and 30 integral comparisons")
