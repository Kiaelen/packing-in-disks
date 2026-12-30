"""Exact sparse polynomials over Q and their rational functions. No numeric sampling."""

import ast
import re
from fractions import Fraction as F


def const(v):
    return {(): F(v)} if v else {}


def plus(*arr):
    z = {}
    for p in arr:
        for m, v in p.items():
            z[m] = z.get(m, 0) + v
    return {m: v for m, v in z.items() if v}


def neg(p):
    return {m: -v for m, v in p.items()}


def times(p, q):
    if not p or not q:
        return {}
    if p == {(): 1}:
        return q
    if q == {(): 1}:
        return p
    z = {}
    for i, x in p.items():
        for j, y in q.items():
            m = tuple(sorted(i + j))
            z[m] = z.get(m, 0) + x * y
    return {m: v for m, v in z.items() if v}


def partial(p, i):
    out = {}
    for m, v in p.items():
        if i in m:
            j = m.index(i)
            out[m[:j] + m[j + 1 :]] = m.count(i) * v
    return out


def rf(a):
    return a if isinstance(a, Rat) else Rat(a)


class Rat:
    """An unreduced formal fraction. Equality uses coefficientwise cross multiplication."""

    def __init__(self, n=0, d=1):
        if isinstance(n, Rat) and d == 1:
            self.n = n.n
            self.d = n.d
            return
        self.n = n if isinstance(n, dict) else const(n)
        self.d = d if isinstance(d, dict) else const(d)
        assert self.d, "division by the zero polynomial"
        if not self.n:
            self.d = const(1)
        elif tuple(self.d) == ((),) and self.d[()] != 1:
            self.n = {k: F(v, self.d[()]) for k, v in self.n.items()}
            self.d = const(1)

    def __neg__(self):
        return Rat(neg(self.n), self.d)

    def __add__(self, b):
        b = rf(b)
        if not self.n:
            return b
        if not b.n:
            return self
        if self.d == b.d:
            return Rat(plus(self.n, b.n), self.d)
        return Rat(plus(times(self.n, b.d), times(b.n, self.d)), times(self.d, b.d))

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        b = rf(b)
        return Rat(times(self.n, b.n), times(self.d, b.d))

    __rmul__ = __mul__

    def __truediv__(self, b):
        b = rf(b)
        return Rat(times(self.n, b.d), times(self.d, b.n))

    def __rtruediv__(self, b):
        return rf(b) / self

    def __pow__(self, i):
        assert i == 2
        return self * self

    def __eq__(self, b):
        b = rf(b)
        return times(self.n, b.d) == times(self.d, b.n)

    def derivative(self, i):
        if self.d == {(): 1}:
            return Rat(partial(self.n, i))
        return Rat(
            plus(times(partial(self.n, i), self.d), neg(times(self.n, partial(self.d, i)))),
            times(self.d, self.d),
        )

    def substitute(self, x):
        def ev(p):
            out = Rat()
            for m, v in p.items():
                term = Rat(v)
                for i in m:
                    term = term * x[i]
                out += term
            return out

        return ev(self.n) / ev(self.d)


def variable(i):
    return Rat({(i,): F(1)})


def lean_expression(expr, x):
    text = re.sub(r"(?:\bt|position x) (\d+)", r"v\1", expr).replace("^", "**")

    def parse(p):
        if isinstance(p, ast.Constant) and type(p.value) == int:
            return Rat(p.value)
        if isinstance(p, ast.Name):
            if p.id == "h":
                return x[26]
            assert re.fullmatch(r"v\d+", p.id)
            return x[int(p.id[1:])]
        if isinstance(p, ast.UnaryOp) and isinstance(p.op, ast.USub):
            return -parse(p.operand)
        assert isinstance(p, ast.BinOp), ast.dump(p)
        if isinstance(p.op, ast.Pow):
            assert isinstance(p.right, ast.Constant) and p.right.value == 2
            return parse(p.left) ** 2
        a, b = parse(p.left), parse(p.right)
        if isinstance(p.op, ast.Add):
            return a + b
        if isinstance(p.op, ast.Sub):
            return a - b
        if isinstance(p.op, ast.Mult):
            return a * b
        if isinstance(p.op, ast.Div):
            return a / b
        raise ValueError(ast.dump(p))

    return parse(ast.parse(text, mode="eval").body)
