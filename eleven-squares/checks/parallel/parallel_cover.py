"""Combinatorial certificate for eleven parallel unit squares in an open disk.
Only Python integers are used. The unit of length is 10^-4.
"""
from itertools import combinations, product
from math import isqrt

N, D, H, R = 11, 10_000, 5_000, 22_350
CELL = [(x, y) for x, y in product(range(-2, 3), repeat=2) if abs(x)+abs(y) <= 2]
SLOTS = tuple(range(N))
ALL = range(2*N)
OTHER = tuple(i+N for i in SLOTS)+SLOTS


def gate(d):
    # An outward bound on the other coordinate given |x| >= d.
    residual = R*R-(d+H)**2
    return 1+isqrt(residual-1)-H if residual > 0 else -H


LIMIT = [gate(d) for d in range(3*D)]


def split(points):
    mandatory, alternatives = [], []
    for i, j in combinations(SLOTS, 2):
        x = points[j][0]-points[i][0]
        y = points[j][1]-points[i][1]
        if abs(x) > 1 or abs(y) > 1:
            continue
        # 0,...,10 denote horizontal variables and 11,...,21 vertical ones.
        a = (i, j) if x > 0 else (j, i)
        b = (i+N, j+N) if y > 0 else (j+N, i+N)
        if x == 0 or y == 0:
            mandatory.append(b if x == 0 else a)
        else:
            alternatives.append((a, b))
    return mandatory, alternatives


def narrow(lo, hi, edges):
    # The box endpoints are strict. Each update preserves every feasible point.
    for _ in range(96):
        change = False
        for a, b in edges:
            if lo[b] < lo[a]+D:
                lo[b] = lo[a]+D
                change = True
            if hi[a] > hi[b]-D:
                hi[a] = hi[b]-D
                change = True
            if lo[a] >= hi[a] or lo[b] >= hi[b]:
                return False
        for i in ALL:
            j = OTHER[i]
            m = LIMIT[max(0, lo[i], -hi[i])]
            if lo[j] < -m:
                lo[j] = -m
                change = True
            if hi[j] > m:
                hi[j] = m
                change = True
            if lo[j] >= hi[j]:
                return False
        if not change:
            break
    return True


def pattern(x, y):
    # X paths B-H-G-A, D-C, F-K-E. Y paths D-B-F, A-J-E, C-G-I-E.
    for d in SLOTS:
        for c, b in product(x[d], y[d]):
            for h, f in product(x[b], y[b]):
                for g in x[h] & y[c]:
                    for a, i, k in product(x[g], y[g], x[f]):
                        for j in y[a]:
                            for e in x[k] & y[i] & y[j]:
                                z = (a, b, c, d, e, f, g, h, i, j, k)
                                if len(set(z)) == N:
                                    return z
    return None


def match(edges):
    for swap, sx, sy in product(range(2), repeat=3):
        adj = [[set() for _ in SLOTS] for _ in range(2)]
        for a, b in edges:
            direction = a//N ^ swap
            if (sx, sy)[direction]:
                a, b = b, a
            adj[direction][a % N].add(b % N)
        z = pattern(*adj)
        if z is not None:
            return swap, sx, sy, z
    raise ArithmeticError("a surviving branch lacks the required pattern")


def solve(visit=None):
    def descend(t, lo, hi):
        nonlocal nodes, leaves
        nodes += 1
        if not narrow(lo, hi, edges):
            return
        if t == len(options):
            iso = match(edges)
            leaves += 1
            if visit is not None:
                visit(pts, lo, hi, edges, iso)
            return
        for edge in options[t]:
            edges.append(edge)
            descend(t+1, lo[:], hi[:])
            edges.pop()

    if N != 11 or len(CELL) != 13 or 2*H != D or R*R >= 5*D*D:
        raise ArithmeticError("grid parameters")
    nodes, leaves = 0, 0
    for pts in combinations(CELL, N):
        edges, options = split(pts)
        idx = [p[axis] for axis in (0, 1) for p in pts]
        descend(0, [D*i-H for i in idx], [D*i+H for i in idx])
    return nodes, leaves


if __name__ == "__main__":
    n, m = solve()
    print("PASS", n, "nodes,", m, "surviving leaves, every leaf has the 13 directed edges")
    if m == 0:
        raise ArithmeticError("empty cover")

