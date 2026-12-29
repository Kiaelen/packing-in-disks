"""Exact finite checks of the row-pair recurrence in interface.tex.

This script checks selected radii and phase/cut choices. It does not certify
the asymptotic estimates or give a universal constant C in the construction.
Only the final diagnostic column uses floating point.
"""

from math import isqrt, pi


def require(statement, detail):
    if not statement:
        raise ArithmeticError(detail)


def pair_capacity(m, n, denominator):
    """floor((sqrt(m)+sqrt(n))/denominator), verified by independent squaring."""
    require(m >= 0 and n >= 0, (m, n))
    value = isqrt(m + n + isqrt(4 * m * n)) // denominator

    def fits(count):
        difference = (denominator * count) ** 2 - m - n
        return difference <= 0 or difference ** 2 <= 4 * m * n

    require(fits(value) and not fits(value + 1), (m, n, denominator, value))
    return value


def run(size, a, b, c, denominator=12):
    q, radius = denominator, size ** 3
    require(0 <= a < q and 0 <= b < q and a != b and -q < c < q, (a, b, c))
    if b < a:
        b += q
    require(a < b < a + q, (a, b))
    threshold = abs(c) * radius + 2 * q * size ** 2
    limit = isqrt((q * radius) ** 2 - threshold ** 2) // q
    require(0 < limit <= radius - 8, (radius, c, limit))

    def radicand(j, phase):
        return (q * radius) ** 2 - max((q * j + phase) ** 2,
                                        (q * (j - 1) + phase) ** 2)

    def full(j, phase):
        m = radicand(j, phase)
        return isqrt(4 * m) // q if m >= 0 else 0

    def capacity(j, k):
        return pair_capacity(radicand(j, a), radicand(k, b), q)

    central = range(-limit, limit + 1)
    common = {j: capacity(j, j) for j in central}
    lower = {j: capacity(j, j - 1) for j in central if j > -limit}
    right = {0: (isqrt(radicand(0, b)) - c * radius) // q}
    for j in range(1, limit + 1):
        right[j] = right[j - 1] + common[j] - lower[j]
    for j in range(0, -limit, -1):
        right[j - 1] = right[j] - common[j] + lower[j]
    left = {j: common[j] - right[j] for j in central}
    for j in central:
        require(0 <= left[j] <= full(j, a) and 0 <= right[j] <= full(j, b),
                ("containment", radius, a, b, c, j))
        require(left[j] + right[j] == common[j], ("same", j))
        if j > -limit:
            require(left[j] + right[j - 1] == lower[j], ("previous", j))
    require(sum(left.values()) + sum(right.values()) == sum(common.values()),
            "before clipping")

    if c >= 0:
        discarded = right.pop(limit)
        exterior, phase = left, a
    else:
        discarded = left.pop(-limit)
        exterior, phase = right, b
    all_rows = range(-radius - 3, radius + 4)
    baseline = sum(full(j, phase) for j in all_rows)
    for j in all_rows:
        if abs(j) > limit and full(j, phase):
            exterior[j] = full(j, phase)

    pairs = 0
    for j in left:
        for k in range(j - 2, j + 3):
            if k in right and abs(q * (j - k) + a - b) < q:
                require(left[j] + right[k] <= capacity(j, k),
                        ("overlap", radius, a, b, c, j, k))
                pairs += 1
    total = sum(left.values()) + sum(right.values())
    change = sum(common.values()) - sum(full(j, phase) for j in central)
    require(total == baseline + change - discarded, "after clipping")
    difference = (pi * radius ** 2 - total - 3 * radius) / size ** 2
    print(f"{radius:5} {a:2} {b % q:2} {c:3} {limit:5} {pairs:6} "
          f"{discarded:6} {total:10} {total - baseline:8} {difference:9.4f}")
    return pairs


if __name__ == "__main__":
    print("a,b,c are numerators over 12. The chosen finite threshold uses C=2.")
    print("    R  a  b   c     J  pairs   drop      count    delta    scaled")
    checks = 0
    for size in (9, 14, 20):
        for phases in ((0, 1, 0), (3, 8, 4), (9, 2, -4),
                       (2, 10, -8), (11, 0, 8)):
            checks += run(size, *phases)
    print(f"PASS: 15 finite cases, {checks} inter-family overlap tests.")
    print("delta = count minus the corresponding full single-phase count.")
    print("scaled = (pi R^2 - count - 3R)/R^(2/3), diagnostic only.")
