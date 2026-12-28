"""Exact grid bounds for n unit squares in a concentric disk.

Run python -I -B cells.py --test or python -I -B cells.py 3 2 --method both.
The reference implementation uses only integers, rational numbers and formal
square roots. Search cost grows quickly. See general.tex for the proof.
"""
from argparse import ArgumentParser
from collections import namedtuple
from fractions import Fraction
from functools import cmp_to_key, lru_cache
from itertools import combinations, product
from math import gcd, isqrt


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


# A radical is a tuple of (monomial, integer coefficient) pairs. A monomial
# (a,b,...) means sqrt(a)*sqrt(b)*... . Factors need not be independent.
def integer(c):
    return (((),c),) if c else ()


def root(d):
    a = isqrt(d)
    return integer(a) if a*a == d else (((d,),1),)


def scale(c, x):
    return tuple((m,c*v) for m,v in x) if c else ()


def collect(z):
    return tuple(sorted((m,v) for m,v in z.items() if v))


def plus(x, y):
    if not x or not y:
        return x or y
    z = dict(x)
    for m,v in y:
        z[m] = z.get(m,0)+v
    return collect(z)


def minus(x, y):
    return plus(x, scale(-1,y))


@lru_cache(maxsize=4096)
def monomial_product(a, b):
    common = set(a).intersection(b)
    k = 1
    for d in common:
        k *= d
    return tuple(sorted(set(a).symmetric_difference(b))), k


@lru_cache(maxsize=8192)
def times(x, y):
    if not x or not y:
        return ()
    if len(x) == 1 and not x[0][0]:
        return scale(x[0][1], y)
    if len(y) == 1 and not y[0][0]:
        return scale(y[0][1], x)
    z = {}
    for a,u in x:
        for b,v in y:
            m,k = monomial_product(a,b)
            z[m] = z.get(m,0)+k*u*v
    return collect(z)


@lru_cache(maxsize=8192)
def sign(x):
    """Exact, including cancellation between dependent radical generators."""
    if not x:
        return 0
    if all(v > 0 for _,v in x):
        return 1
    if all(v < 0 for _,v in x):
        return -1
    d = max(m[-1] for m,v in x if m)
    a = tuple((m,v) for m,v in x if not m or m[-1] != d)
    b = tuple((m[:-1],v) for m,v in x if m and m[-1] == d)
    sa, sb = sign(a), sign(b)
    if not sa:
        return sb
    if not sb or sa == sb:
        return sa
    return sa*sign(minus(times(a,a), scale(d,times(b,b))))


def readable(x):
    if not x:
        return '0'
    def item(m,v):
        return str(v)+''.join('*sqrt(%d)' % d for d in m)
    return ' + '.join(item(m,v) for m,v in x).replace('+ -','- ')


# A direction is an EXACT unit vector (x/den,y/den), with integer den > 0.
Direction = namedtuple('Direction','x y den')


def unit(x, y, den):
    require(den > 0, 'nonpositive direction denominator')
    d = den
    for _,v in x+y:
        d = gcd(d,v)
    if d == 1:
        return Direction(x,y,den)
    def divide(z):
        return tuple((m,v//d) for m,v in z)
    return Direction(divide(x),divide(y),den//d)


def conjugate(z):
    return Direction(z.x,scale(-1,z.y),z.den)


@lru_cache(maxsize=8192)
def multiply(z, w):
    return unit(minus(times(z.x,w.x),times(z.y,w.y)),
                plus(times(z.x,w.y),times(z.y,w.x)), z.den*w.den)


def half(z):
    y = sign(z.y)
    return int(y < 0 or (not y and sign(z.x) < 0))


@lru_cache(maxsize=8192)
def compare_rays(z, w):
    """Order of arguments on [0,2pi), without trigonometric evaluation."""
    if z == w:
        return 0
    a, b = half(z), half(w)
    if a != b:
        return a-b
    return sign(minus(times(z.y,w.x), times(z.x,w.y)))


ONE = Direction(integer(1),(),1)
ZERO = (0,ONE)
TAU = (1,ONE)
FULL = ((ZERO,TAU),)


# The angle (j,z) denotes 2*pi*j + arg(z), where arg is in [0,2*pi).
def compare(a, b):
    if a[0] != b[0]:
        return 1 if a[0] > b[0] else -1
    return compare_rays(a[1],b[1])


def negative(a):
    return -a[0]-int(compare_rays(a[1],ONE) != 0), conjugate(a[1])


def angle_sum(a, b):
    z = multiply(a[1],b[1])
    carry = int(compare_rays(z,a[1]) < 0)
    return a[0]+b[0]+carry, z


def merge(intervals):
    out = []
    by_left = cmp_to_key(lambda a,b: compare(a[0],b[0]))
    for a,b in sorted(intervals,key=by_left):
        require(compare(a,b) <= 0, 'reversed interval')
        if not out or compare(out[-1][1],a) < 0:
            out.append((a,b))
        elif compare(out[-1][1],b) < 0:
            out[-1] = out[-1][0],b
    return tuple(out)


def intersect(xs, ys):
    out = []
    for (a,b),(c,d) in product(xs,ys):
        lo = a if compare(a,c) >= 0 else c
        hi = b if compare(b,d) <= 0 else d
        if compare(lo,hi) <= 0:
            out.append((lo,hi))
    return merge(out)


@lru_cache(maxsize=8192)
def halfspace(a, b, c):
    """Closed angles satisfying a*cos(theta)+b*sin(theta) >= c."""
    d = a*a+b*b
    if c <= 0 and c*c >= d:
        return FULL
    if c > 0 and c*c > d:
        return ()
    r = root(d-c*c)
    def endpoint(s):
        x = minus(integer(a*c),scale(s*b,r))
        y = plus(integer(b*c),scale(s*a,r))
        return 0,unit(x,y,d)
    lo,hi = endpoint(-1),endpoint(1)
    if compare(lo,hi) > 0:
        return ((ZERO,hi),(lo,TAU))
    out = ((lo,hi),)
    # Both endpoints of [0,2*pi] must record a feasible seam, even if isolated.
    if compare(lo,ZERO) == 0:
        out += ((TAU,TAU),)
    return out


def lifts(arcs):
    """All allowed differences on [-2*pi,2*pi] including its endpoints."""
    return merge(((x[0]-s,x[1]),(y[0]-s,y[1])) for x,y in arcs for s in (0,1))


def vertices(cell, m):
    def ends(p):
        return p+1-m//2, p+m//2
    return tuple(product(ends(cell[0]),ends(cell[1])))


def separation_tests(c1, c2, m):
    """Eight alternatives, each a conjunction of four linear trig tests."""
    a,b = vertices(c1,m),vertices(c2,m)
    for first,second,s in ((a,b,1),(b,a,-1)):
        for i,j in ((1,0),(-1,0),(0,1),(0,-1)):
            c = max(i*x+j*y for x,y in first)
            yield tuple((i*x+j*y,s*(j*x-i*y),c) for x,y in second)


@lru_cache(maxsize=8192)
def pair(c1, c2, m):
    """Relative angles theta_2-theta_1 for two closed cores."""
    alternatives = []
    for tests in separation_tests(c1,c2,m):
        feasible = FULL
        for a,b,c in tests:
            feasible = intersect(feasible,halfspace(a,b,c))
            if not feasible:
                break
        alternatives.extend(feasible)
    return merge(alternatives)


def separated(c1, c2, m, z):
    """Direct sign test of a relative unit direction, bypassing arc operations."""
    for tests in separation_tests(c1,c2,m):
        if all(sign(minus(plus(scale(a,z.x), scale(b,z.y)), integer(c*z.den))) >= 0
               for a,b,c in tests):
            return True
    return False


def allowed(arcs, z):
    t = (0,z)
    return any(compare(a,t) <= 0 and compare(t,b) <= 0 for a,b in arcs)


def verify(cells, m, rotations):
    """Recompute all global vertices and project them on all four directions.

    This check does not call the relative-angle separation tests.
    """
    require(len(cells) == len(rotations), 'witness size')
    points = []
    for cell,z in zip(cells,rotations):
        require(z.den > 0 and sign(minus(plus(times(z.x,z.x),times(z.y,z.y)),
                                        integer(z.den**2))) == 0, 'nonunit rotation')
        pts = [(minus(scale(x,z.x),scale(y,z.y)), plus(scale(x,z.y),scale(y,z.x)))
               for x,y in vertices(cell,m)]
        for x,y in pts:
            d2 = plus(times(x,x),times(y,y))
            require(sign(minus(d2,integer(cost(cell,m)*z.den**2))) <= 0, 'outside disk')
        points.append(pts)

    def interval(k, other, a, b):
        projections = [scale(rotations[other].den,plus(times(x,a),times(y,b)))
                       for x,y in points[k]]
        lo = hi = projections[0]
        for p in projections[1:]:
            if sign(minus(p,lo)) < 0:
                lo = p
            if sign(minus(p,hi)) > 0:
                hi = p
        return lo,hi

    def disjoint(i,j):
        for z in (rotations[i],rotations[j]):
            for a,b in ((z.x,z.y),(scale(-1,z.y),z.x)):
                p,q = interval(i,j,a,b)
                u,v = interval(j,i,a,b)
                if sign(minus(q,u)) <= 0 or sign(minus(v,p)) <= 0:
                    return True
        return False
    for i,j in combinations(range(len(cells)),2):
        require(disjoint(i,j), ('overlap',i,j))



def shortest(n, edges):
    """Synchronous Bellman-Ford for x_j <= x_i + weight. A zero cycle passes."""
    distance = [ZERO]*n
    for _ in range(n):
        nxt = distance[:]
        changed = False
        for i,j,t in edges:
            value = angle_sum(distance[i],t)
            if compare(value,nxt[j]) < 0:
                nxt[j] = value
                changed = True
        if not changed:
            return distance
        distance = nxt
    return None


def solve_differences(cells, m):
    n = len(cells)
    edges, branch = [], []
    for i,j in combinations(range(n),2):
        intervals = pair(cells[i],cells[j],m)
        if not intervals:
            return None
        if i:
            intervals = lifts(intervals)
        if len(intervals) == 1:
            a,b = intervals[0]
            edges.extend(((i,j,b),(j,i,negative(a))))
        else:
            branch.append((i,j,intervals))
    branch.sort(key=lambda x:len(x[2]))

    def visit(index):
        d = shortest(n,edges)
        if d is None:
            return None
        if index == len(branch):
            values = [angle_sum(t,negative(d[0])) for t in d]
            require(all(compare(ZERO,t) <= 0 and compare(t,TAU) <= 0 for t in values),
                    'unbounded angle witness')
            return tuple(t[1] for t in values)
        i,j,intervals = branch[index]
        for a,b in intervals:
            edges.extend(((i,j,b),(j,i,negative(a))))
            out = visit(index+1)
            edges.pop()
            edges.pop()
            if out is not None:
                return out
        return None
    return visit(0)


def solve_tree(cells, m):
    """Enumerate possible tight tree edges, growing from an anchored square."""
    n = len(cells)
    choices = {}
    for i,j in combinations(range(n),2):
        arcs = pair(cells[i],cells[j],m)
        if not arcs:
            return None
        zs = tuple(dict.fromkeys(end[1] for arc in arcs for end in arc))
        choices[i,j] = zs
        choices[j,i] = tuple(map(conjugate,zs))
    assigned = [ONE]+[None]*(n-1)

    def visit(fixed):
        if len(fixed) == n:
            return tuple(assigned)
        tested_cells = set()
        for j,cell in enumerate(cells):
            if assigned[j] is not None or cell in tested_cells:
                continue
            tested_cells.add(cell)
            attempted = set()
            for i in fixed:
                for endpoint in choices[i,j]:
                    z = multiply(assigned[i],endpoint)
                    if z in attempted:
                        continue
                    attempted.add(z)
                    if all(allowed(pair(cells[k],cell,m),multiply(conjugate(assigned[k]),z))
                           for k in fixed):
                        assigned[j] = z
                        result = visit(fixed+(j,))
                        assigned[j] = None
                        if result is not None:
                            return result
        return None
    return visit((0,))


def decide(cells, m, method):
    if method in ('tree','both'):
        a = solve_tree(cells,m)
        if a is not None:
            verify(cells,m,a)
        if method == 'tree':
            return a
    b = solve_differences(cells,m)
    if b is not None:
        verify(cells,m,b)
    if method == 'both':
        require((a is None) == (b is None), ('solver disagreement',cells,m))
        return a
    require(method == 'differences', 'unknown solver')
    return b


def cost(cell, m):
    return sum((p+m//2)**2 for p in cell)


def rectangle_bound(n, m):
    return (m//2)**2*min(a*a+((n+a-1)//a)**2 for a in range(1,n+1))


def candidates(n, m):
    bound = rectangle_bound(n,m)
    out = []
    for p in range(isqrt(bound-(m//2)**2)-m//2+1):
        qmax = isqrt(bound-(p+m//2)**2)-m//2
        for q in range(qmax+1):
            out.append((p,q))
    return sorted(out,key=lambda v:(cost(v,m),v))


def formula(n, m):
    """Independent analytic shortcuts proved in general.tex and three_exact.tex."""
    b = m//2
    length = m-1
    quarter = Direction((),integer(1),1)
    half_turn = Direction(integer(-1),(),1)
    if n == 1:
        w = m*m//2
        cells = ((0,0),)
        z = (ONE,)
    elif n == 2:
        w = length**2+b**2
        cells = ((b-1,0),)*2
        z = ONE,half_turn
    elif n == 3:
        d = (length**2-b**2)//(4*length)
        p = length**2+(length-d)**2
        q = (length+d+1)**2+b**2
        j = d if p <= q else d+1
        w = min(p,q)
        cells = (b-1,b-1-j),(b-1-j,b-1),(b-1+j,0)
        z = ONE,quarter,conjugate(quarter)
    elif n == 4:
        w = 2*length**2
        cells = ((b-1,b-1),)*4
        z = ONE,quarter,half_turn,conjugate(quarter)
    elif n == 5 and m == 4:
        w = 25
        cells = ((1,2),)*5
        a = unit(root(10),scale(3,root(10)),10)
        a2 = multiply(a,a)
        z = ONE,a,conjugate(a),a2,conjugate(a2)
    else:
        raise ValueError('No formula supplied for this (n,k). Use --method tree.')
    require(all(min(cell) >= 0 for cell in cells), 'negative cell index')
    require(max(cost(c,m) for c in cells) == w, 'formula cost')
    verify(cells,m,z)
    return w,cells,z,0


def solve(n, k, method='tree'):
    """Exhaust nondecreasing cost levels. Repeated cells are allowed."""
    if n < 1 or k < 1:
        raise ValueError('n and k must be positive integers')
    m = 1 << k
    if method == 'formula':
        return formula(n,m)
    cells = candidates(n,m)
    tested = 0

    def extend(prefix, pool):
        nonlocal tested
        if len(prefix) == n or len(prefix) >= 3:
            tested += 1
            witness = decide(prefix,m,method)
            if witness is None:
                return None
            if len(prefix) == n:
                return prefix,witness
        for j,c in enumerate(pool):
            nxt = [d for d in pool[:j+1] if pair(c,d,m)] if len(prefix)+1<n else []
            result = extend(prefix+(c,),nxt)
            if result is not None:
                return result
        return None

    for j,c in enumerate(cells):
        pool = [d for d in cells[:j+1] if pair(c,d,m)] if n > 1 else []
        result = extend((c,),pool)
        if result is not None:
            selected,rotations = result
            w = max(cost(v,m) for v in selected)
            require(w == cost(c,m), 'cost order')
            return w,selected,rotations,tested
    raise ArithmeticError('no packing within proved rectangle bound')


def display(n, k, method):
    w,cells,rotations,tested = solve(n,k,method)
    m = 1 << k
    print('n =',n,' k =',k,' M =',m,' W =',w,' orientation problems =',tested)
    print(Fraction(w,m*m),'<= R_n^2 <=',Fraction(w,(m-1)**2))
    print('For the upper packing the local centers are (p+1/2,q+1/2)/(M-1).')
    print('Apply the listed unit rotation also to the local center.')
    for j,((p,q),z) in enumerate(zip(cells,rotations),1):
        print('%d  (%d,%d)  (%s, %s)/%d' % (j,p,q,readable(z.x),readable(z.y),z.den))


def test_arithmetic():
    require(sign(minus(root(8),scale(2,root(2)))) == 0, 'dependent radicals')
    require(sign(minus(times(root(6),root(15)),scale(3,root(10)))) == 0, 'product')
    require(sign(minus(root(3),root(2))) > 0, 'positive subtraction')
    require(sign(minus(root(2),root(3))) < 0, 'negative subtraction')
    require(halfspace(0,0,0) == FULL and not halfspace(0,0,1), 'constant')
    require(halfspace(1,0,-1) == FULL and not halfspace(1,0,2), 'extremes')
    seam = halfspace(1,0,1)
    require(seam == ((ZERO,ZERO),(TAU,TAU)), 'isolated seam')
    require(len(lifts(seam)) == 3, 'all three lifts')
    poles = intersect(halfspace(1,0,0), halfspace(-1,0,0))
    require(len(poles) == 2 and all(compare(a,b) == 0 for a,b in poles), 'isolated points')
    t = (0,unit(integer(-1),root(3),2))
    u = angle_sum(t,t)
    require(compare(angle_sum(u,t),TAU) == 0, 'one complete turn')
    require(compare(angle_sum(t,negative(t)),ZERO) == 0, 'exact inverse')
    edges = [(0,1,t),(1,2,t),(2,0,negative(u))]
    require(shortest(3,edges) is not None, 'zero cycle')
    edges[-1] = (2,0,negative(TAU))
    require(shortest(3,edges) is None, 'negative cycle')


def test_arcs():
    rays = [unit(integer(d*d-t*t),integer(2*d*t),d*d+t*t)
            for d in range(1,4) for t in range(-5,6)]
    rays.append(unit(integer(-1),(),1))
    count = 0
    for m in (2,4):
        for x,y in product(tuple(product(range(3),repeat=2)),repeat=2):
            arcs = pair(x,y,m)
            endpoints = [v[1] for arc in arcs for v in arc]
            for z in rays+endpoints:
                require(allowed(arcs,z) == separated(x,y,m,z), ('arc',x,y,z))
                count += 1
            for z in endpoints:
                require(separated(x,y,m,z), 'excluded endpoint')
    print('PASS',count,'exact direction tests across 162 cell pairs')


def tests():
    test_arithmetic()
    print('PASS dependent radicals, seam copies, isolated points and signed cycles')
    test_arcs()
    for k in (1,2,3,4):
        m = 1 << k
        for n,want in [(1,m*m//2), (2,(m-1)**2+(m//2)**2)]:
            w,_,_,_ = solve(n,k,'both')
            require(w == want, ('closed form',n,k,w,want))
    print('PASS n=1,2 closed forms for k=1 through 4')
    for n,k,expected in [(3,1,2),(3,2,18),(3,3,85),(4,1,2),(4,2,18),(5,1,5),(5,2,25)]:
        w,_,_,count = solve(n,k,'both')
        require(w == expected, ('regression',n,k,w,expected))
        if n <= 4 or k == 2:
            require(w == formula(n,1<<k)[0], ('formula mismatch',n,k))
        print('PASS both solvers n =',n,'k =',k,'W =',w,'tested =',count)
    for n,k in product(range(1,5),(4,8,16,32,64,128)):
        m = 1<<k
        w,_,_,_ = formula(n,m)
        exact = (0,Fraction(1,2),Fraction(5,4),Fraction(425,256),2)[n]
        require(Fraction(w,m*m) <= exact <= Fraction(w,(m-1)**2),'formula interval')
        if n == 3:
            require(256*w == 425*m*m-608*m+256,'quadratic tail')
    print('PASS closed-form witnesses at k = 4, 8, 16, 32, 64, 128')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('n',type=int,nargs='?',default=3)
    parser.add_argument('k',type=int,nargs='?',default=2)
    parser.add_argument('--method',choices=('tree','differences','both','formula'),default='tree')
    parser.add_argument('--test',action='store_true')
    options = parser.parse_args()
    if options.test:
        tests()
    else:
        try:
            display(options.n,options.k,options.method)
        except ValueError as exc:
            parser.error(str(exc))

