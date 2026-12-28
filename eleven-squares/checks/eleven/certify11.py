"""Exact contact family and local minimality for 11 unit squares.

Run python -I -B certify11.py. All proof computations are rational.

Starting values were rotated into the frame of tile 7, reduced and rounded
from Yanis Gomes's coordinates for Kovacic's arrangement, Packing Arena.
https://raw.githubusercontent.com/Darkstorme697/PackingArena-Verify/5b9f3a58bb93c87f344bbee1ffcfce59f6cd5ced/data/records/squincir/11.json
Data license https://creativecommons.org/licenses/by/4.0/
The contact indexing follows the exploratory contacts.py and press.py.
"""
from fractions import Fraction as F
from itertools import combinations, product


def check(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


class I:
    """Closed rational interval. No floating-point conversions."""
    __slots__ = ('lo', 'hi')

    def __init__(self, a, b=None):
        self.lo = F(a)
        self.hi = self.lo if b is None else F(b)
        check(self.lo <= self.hi, 'reversed interval')

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __add__(self, b):
        b = box(b)
        return I(self.lo+b.lo, self.hi+b.hi)

    __radd__ = __add__

    def __sub__(self, b):
        return self+(-b)

    def __rsub__(self, b):
        return -self+b

    def __mul__(self, b):
        b = box(b)
        if b.lo == b.hi:
            if b.lo >= 0:
                return I(self.lo*b.lo, self.hi*b.lo)
            return I(self.hi*b.lo, self.lo*b.lo)
        z = self.lo*b.lo, self.lo*b.hi, self.hi*b.lo, self.hi*b.hi
        return I(min(z), max(z))

    __rmul__ = __mul__

    def __truediv__(self, b):
        b = box(b)
        check(b.lo*b.hi > 0, 'division by zero')
        return self * I(1/b.hi, 1/b.lo)

    def __rtruediv__(self, b):
        return box(b)/self

    def __abs__(self):
        return I(max(0, self.lo, -self.hi), max(-self.lo, self.hi))

    def mid(self):
        return (self.lo+self.hi)/2

    def mag(self):
        return max(-self.lo, self.hi)


def box(a):
    return a if isinstance(a, I) else I(a)


def quantize(a, k=24):
    return F(round(box(a).mid()*10**k), 10**k)


def decimal(a, k=20, up=False):
    x = (-a if up else a) * 10**k
    m = x.numerator//x.denominator
    if up:
        m = -m
    q, r = divmod(abs(m), 10**k)
    return ('-' if m < 0 else '')+str(q)+'.'+str(r).zfill(k)


def show(name, a, k=20):
    print(name, '[%s, %s]' % (decimal(a.lo, k), decimal(a.hi, k, True)))


def inverse(a):
    """Gauss-Jordan elimination on a point matrix."""
    n = len(a)
    c = [list(row)+[F(i == j) for j in range(n)] for i, row in enumerate(a)]
    for i in range(n):
        k = next(k for k in range(i, n) if c[k][i])
        c[i], c[k] = c[k], c[i]
        c[i] = [x/c[i][i] for x in c[i]]
        for j in range(n):
            if j != i and c[j][i]:
                c[j] = [x-c[j][i]*y for x, y in zip(c[j], c[i])]
    return [row[n:] for row in c]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def sub(a, b):
    return a[0]-b[0], a[1]-b[1]


def scale(s, a):
    return s*a[0], s*a[1]


def rot(a):
    return -a[1], a[0]


def frame(t):
    a = (1-t*t)/(1+t*t), 2*t/(1+t*t)
    return a, rot(a)


def corner(axes, s, t):
    return scale(H, add(scale(s, axes[0]), scale(t, axes[1])))


H = F(1, 2)
R0 = F('2.213866846134')
INDEX = range(1, 12)
COORD = [(i,k) for i in INDEX for k in (0,1) if (i,k) != (7,1)]
GROUP = {4: 0, 11: 0, 5: 1, 8: 1}
WALL = [(1,1,-1), (3,1,1), (4,-1,-1), (4,-1,1), (5,-1,1),
        (5,1,1), (6,-1,-1), (9,1,-1), (10,-1,-1), (11,-1,1)]
# (first, second, normal index on first, sign)
FLAT = [(2,1,0,1), (3,1,1,-1), (7,2,0,1), (8,5,1,1), (9,2,1,1),
        (9,6,0,-1), (10,6,1,-1), (10,7,0,1), (11,4,1,-1)]
# Same, followed by signs of the supporting corner on second.
TILT = [(5,3,0,1,-1,1), (2,8,1,1,1,-1), (10,4,1,1,1,-1),
        (5,11,0,-1,1,1), (11,8,0,1,-1,1)]

SEED = list(map(F, """
 1.47622946170078 -0.49785947262834
 0.47622946170077 -0.54018419421900
 1.47406199897762  0.50214052737167
-1.46217711594507  0.77883176404936
 0.65322465883696  1.52244486933781
-0.64043332657256 -1.39752950966538
-0.52377053829925
 0.22864040713916  0.61645694022499
 0.35956667342746 -1.54018419421903
-1.52377053829928 -0.39752950966536
-0.52567840369510  1.41301665390910
-0.24971819378084 -0.20547403740664 2.21386684613330
""".split()))


def layout(x, y=0):
    c = dict(zip(COORD, x))
    c[7,1] = box(y)
    z = {i: (c[i,0], c[i,1]) for i in INDEX}
    a = {i: frame(x[21+GROUP[i]] if i in GROUP else I(0)) for i in INDEX}
    return z, a, x[-1]


def equations(x):
    """24 contact functions and their Jacobian on a rational box."""
    z, a, r = layout(x)
    values, rows = [], []

    def emit(value, shifts, angles, radius=0):
        d = {key: d for i, v in shifts.items() for key, d in zip(((i,0),(i,1)), v)}
        h = [I(0), I(0)]
        for i, v in angles.items():
            if i in GROUP:
                k = GROUP[i]
                t = x[21+k]
                h[k] += 2*v/(1+t*t)
        rows.append([d.get(key, I(0)) for key in COORD] + h + [box(radius)])
        values.append(value)

    for i, s, t in WALL:
        b = corner(a[i], s, t)
        p = add(z[i], b)
        emit((r*r-dot(p,p))/2, {i: scale(-1,p)}, {i: -dot(p,rot(b))}, r)
    for i, j, k, s in FLAT:
        check(GROUP.get(i) == GROUP.get(j), 'orientation group')
        n = scale(s, a[i][k])
        d = sub(z[j], z[i])
        emit(dot(n,d)-1, {i: scale(-1,n), j: n}, {i: dot(rot(n),d)})
    for i, j, k, s, u, v in TILT:
        n = scale(s, a[i][k])
        b = corner(a[j], u, v)
        d = add(sub(z[j], z[i]), b)
        emit(dot(n,d)-H, {i: scale(-1,n), j: n},
             {i: dot(rot(n),d), j: dot(n,rot(b))})
    return values, rows


def root():
    """Two Banach fixed point tests, then inclusion of the smaller box."""
    center = SEED
    _, j0 = equations(list(map(I, center)))
    c = inverse([[quantize(e, 18) for e in row] for row in j0])
    c = [[quantize(e, 30) for e in row] for row in c]
    for k in (11, 60):
        eps = F(1, 10**k)
        b = [I(t-eps, t+eps) for t in center]
        f, _ = equations(list(map(I, center)))
        _, jac = equations(b)
        lip = max(sum((I(i==j)-dot(row, col)).mag()
                      for j, col in enumerate(zip(*jac))) for i, row in enumerate(c))
        eta = max(dot(row, f).mag() for row in c)
        check(lip < F(1, 10**8) and eta+lip*eps < eps, 'fixed point test')
        print('PASS root box 1e-%d, ||I-CJ||_inf < 1e-8' % k)
        if k == 11:
            initial = b
            for _ in range(5):
                f, _ = equations(list(map(I, center)))
                center = [quantize(s-dot(row, f), 80) for s, row in zip(center, c)]
    check(all(p.lo <= q.lo <= q.hi <= p.hi for p, q in zip(initial, b)), 'nested')
    lower = F('2.21386684613328644884004288687450535')
    check(lower < b[-1].lo <= b[-1].hi < lower+F('1e-35') < R0, 'radius bracket')
    show('R', b[-1], 55)
    return b


SLIDER = I('-.50', '-.25')


def gaps(z, a, i, j):
    """Four separating-axis gaps using the exact self support 1/2."""
    def axes(m, p):
        for n in a[m]:
            yield abs(dot(n, sub(z[j], z[i])))-H*(1+sum(abs(dot(n,e)) for e in a[p]))
    return list(axes(i,j))+list(axes(j,i))


def family(x):
    z, a, r = layout(x)
    lo = z[6][1]+1
    n = a[8][1]
    check(n[0].lo > 0 and n[1].lo > 0, 'slider normal')
    hi = z[8][1]+(n[0]*(z[8][0]-z[7][0])-H*(1+n[0]+n[1]))/n[1]
    check(SLIDER.lo < lo.lo <= lo.hi < hi.lo <= hi.hi < SLIDER.hi, 'slider order')
    show('slider low', lo, 45)
    show('slider high', hi, 45)
    # On the extended slider range, no alternative axes can separate 6-7 or 8-7.
    z, a, _ = layout(x, SLIDER)
    g = gaps(z, a, 6, 7)
    check(g[0].hi < 0 and z[7][1].lo > z[6][1].hi, 'slider floor')
    g = gaps(z, a, 8, 7)
    check(max(g[k].hi for k in (0,2,3)) < 0 and
          dot(n, sub(z[8],z[7])).lo > 0, 'slider roof')

    z, a, _ = layout(x, I(lo.lo, hi.hi))
    wall_margin = []
    for i, s, t in product(INDEX, (-1,1), (-1,1)):
        if (i,s,t) not in WALL:
            p = add(z[i], corner(a[i],s,t))
            wall_margin.append((r*r-dot(p,p)).lo)
    check(len(wall_margin) == 34 and min(wall_margin) > F('.71913334'), 'inactive wall')
    contacts = {tuple(sorted(e[:2])) for e in FLAT+TILT}
    contacts.update(((6,7), (7,8)))
    checks = {}
    for i, j in combinations(INDEX, 2):
        if (i,j) not in contacts:
            checks[i,j] = max(g.lo for g in gaps(z, a, i, j))
    check(len(checks) == 39 and min(checks.values()) > F('.04232472'), 'inactive pair')
    for i, j, k, s in FLAT:
        check(abs(dot(rot(a[i][k]), sub(z[j],z[i]))).hi < 1, 'flat contact')
    for i,j,k,s,u,v in TILT:
        n = scale(s, a[i][k])
        check((u*dot(n,a[j][0])).hi < 0 and
              (v*dot(n,a[j][1])).hi < 0, 'supporting corner')
        b = corner(a[j],u,v)
        check(abs(dot(rot(n),add(sub(z[j],z[i]),b))).hi < H, 'corner on face')
    print('PASS 44 corner constraints, 55 pair constraints over closed slider interval')
    print('Inactive squared wall gap >', decimal(min(wall_margin), 8))
    print('Inactive pair gap >', decimal(min(checks.values()), 8))
    return lo, hi


STEP = F(1, 32)
VARS = [(i,k) for i in INDEX for k in range(3) if (i,k) not in ((7,1),(7,2))]
DIM = len(VARS)
COL = {key: j for j, key in enumerate(VARS)}


def force_slider(x):
    """Even without an initial y_7 restriction, other tiles force SLIDER."""
    h = STEP
    z0, a0, _ = layout(x)
    drift = I(-h,h)
    x7 = z0[7][0]+drift
    check((abs(x7).lo+H)**2 + 4 > R0**2, 'tile 7 wall bound')
    for i, section in [(6,I(-3*H, SLIDER.lo)), (8,I(SLIDER.hi, 3*H))]:
        z = {7: (x7,section), i: add(z0[i], (drift,drift))}
        c = I(1-h*h/2,1)
        # |sin(theta)-theta| <= h^3/6. Only the obstructing tile rotates.
        pieces = 16
        for k in range(pieces):
            s = I(-h+2*h*k/pieces-h**3/6, -h+2*h*(k+1)/pieces+h**3/6)
            e, f = a0[i]
            b = add(scale(c,e), scale(s,f))
            a = {7: a0[7], i: (b,rot(b))}
            check(max(g.hi for g in gaps(z,a,7,i)) < 0, ('tile 7 obstruction',i,k))
    print('PASS tile 7 forced into [-0.50, -0.25] without any prior y bound')


def alternate_axes(x):
    """Supplementary direct test in a 1/128 box, independent of feasibility."""
    h = F(1,128)
    z, a, _ = layout(x)
    drift = I(-h,h)
    centers = {i: add(z[i],(drift,drift)) for i in INDEX}
    frames = {}
    for i, group in product(INDEX,range(8)):
        s = I(-h+h*group/4-h**3/6, -h+h*(group+1)/4+h**3/6)
        e = add(scale(I(1-h*h/2,1),a[i][0]), scale(s,a[i][1]))
        frames[i,group] = e,rot(e)
    for i,j,k,sign,_,_ in TILT:
        for u,v in product(range(8), repeat=2):
            pair = {i: frames[i,u], j: frames[j,v]}
            g = gaps(centers,pair,i,j)
            check(max(g[l].hi for l in range(4) if l != k) < F('-.0003'),
                  ('alternate separating axis',i,j))
            check((sign*dot(pair[i][k],sub(centers[j],centers[i]))).lo > 0,
                  ('axis sign',i,j))
    print('PASS all 15 alternative tilted-pair axes excluded in the full 1/128 box')


def outward(a):
    """Small rational endpoints for the linear algebra, rounded out."""
    a = box(a)
    q = 10**20
    return I(F((a.lo*q)//1, q), -F((-a.hi*q)//1, q))


class Row:
    """Necessary inequality 0 <= A v + (v^T H v - v^T K v)/2."""
    def __init__(self):
        self.A = [I(0) for _ in VARS]
        self.H = {}
        self.K = {}

    def linear(self, i, shift, spin):
        for k, d in enumerate((*shift, spin)):
            if (i,k) in COL:
                self.A[COL[i,k]] += d

    def entry(self, a, b, d, wall=False):
        if a not in COL or b not in COL:
            return
        mat = self.K if wall else self.H
        i, j = COL[a], COL[b]
        mat[i,j] = mat.get((i,j), I(0)) + d
        mat[j,i] = mat[i,j]

    def spin(self, i, d):
        self.entry((i,2), (i,2), d)

    def cross(self, i, j, w):
        for k in (0,1):
            self.entry((i,2), (j,k), w[k])

    def compress(self):
        self.A = list(map(outward, self.A))
        self.H = {ij: outward(v) for ij,v in self.H.items()}
        self.K = {ij: outward(v) for ij,v in self.K.items()}


def local_rows(x):
    z, a, r = layout(x, SLIDER)
    rows = []
    h = STEP
    cosine = 1-h*h/2
    for i,s,t in WALL:
        b = corner(a[i],s,t)
        n = scale(1/r, add(z[i],b))
        check(dot(n,b).lo > 0, 'wall projection')
        f = Row()
        f.linear(i,scale(-1,n),-dot(n,rot(b)))
        f.spin(i, dot(n,b) + h*abs(dot(n,rot(b)))/3 + 19*h*h/(8*r))
        # K = (19/(20R)) times the Gram matrix of d_i + alpha_i Jb.
        kappa = F(19,20)/r
        for k in (0,1):
            f.entry((i,k),(i,k), kappa, True)
            f.entry((i,k),(i,2), kappa*rot(b)[k], True)
        f.entry((i,2),(i,2), kappa/2, True)
        rows.append(f)

    flat_error = h*(H+3*h/2)/(3*cosine**2)
    for i,j,k,s in FLAT:
        n = scale(s,a[i][k])
        t = rot(n)
        u, v = dot(t,z[i]), dot(t,z[j])
        margin = F('0.060' if i in GROUP else '0.048')
        left = max(u.hi,v.hi)-H+margin
        right = min(u.lo,v.lo)+H-margin
        check(left < right, 'two distinct transversal lines')
        drift = sum(e.mag() for e in t)*h
        for c in (left,right):
            for u0 in (u,v):
                # Both opposite sides meet the line, with the midpoints ordered.
                span = (c-u0).mag()+drift
                check(span+h/2 < H*cosine and drift+span*h/cosine < H, 'slice order')
            f = Row()
            f.linear(i,scale(-1,n),c-u)
            f.linear(j,n,v-c)
            f.spin(i,-H+2*flat_error)
            f.spin(j,-H+2*flat_error)
            f.cross(i,i,scale(-1,t))
            f.cross(j,j,t)
            rows.append(f)

    for i,j,k,s,u,v in TILT:
        n = scale(s,a[i][k])
        t = rot(n)
        b = corner(a[j],u,v)
        d = sub(z[j],z[i])
        along = dot(t,add(d,b))
        # The chosen corner stays between the two side lines and in the
        # forward half-plane. A violation gives an interior point of tile i.
        check(along.mag() + (H+F(15,4))*h < H and
              H*cosine-(along.mag()+F(15,4))*h > 0, 'tilted contact strip')
        q = -dot(n,b)
        check(q.lo > 0 and dot(n,d).lo > 0, 'tilted contact signs')
        e = dot(n,d)*h*h/24 + abs(dot(t,d))*h/6 + 3*h/2 + h*h/2
        c = abs(dot(n,rot(b)))*h/3
        f = Row()
        f.linear(i,scale(-1,n),along)
        f.linear(j,n,dot(n,rot(b)))
        f.spin(i,-H+2*(e+c))
        f.spin(j,q+2*c)
        f.entry((i,2),(j,2),-q-2*c)
        f.cross(i,i,scale(-1,t))
        f.cross(i,j,t)
        rows.append(f)

    check(len(rows) == 33 and DIM == 31, 'local dimensions')
    for f in rows:
        f.compress()
    print('PASS 10 wall, 18 transversal and 5 tilted necessary inequalities')
    return rows


# One row per inequality. First integer is an approximate equilibrium
# multiplier in units of 10^-12. Subsequent (column, coefficient) pairs
# give T in units of 10^-8, with zero-based column numbering.
WITNESS = """
196460543652 0 -1810015 2 3615119 7 1065668 11 238749 13 -291748 14 -25675293 21 -10583958 27 416254 30 -769530
106017010507 8 -7159242 10 450403 11 -7099 21 -5711476 27 -12377 28 3229286 30 -6082797
29363207481 2 17029 9 621794 10 2312899 11 -12674275 12 -22416 14 229353 21 43057 26 31876 27 14864619 28 -186660 30 -5187503
39930985233 1 1255568 2 -212177 7 903542 10 -2882324 11 186413 12 -156960 21 -6772 26 -40858 28 -69648 30 5749413
71292909433 2 166219 5 1168688 6 2360965 8 2080784 13 2051289 14 -9002805 16 2105174 17 553733 19 484237 20 420857 21 -9845703 24 2868994 28 202495 30 4380038
14065721237 2 -49602 5 -1168688 8 -2102486 14 13251662 21 23922419 22 18954
76783343429 14 11627683 17 2855499 21 4976322 30 1355631
101872590549 4 -4088842 5 1550501 14 3417523 17 591433 21 16067259 22 -1122614 23 1383207 30 530300
191845422729 0 2548913 1 892463 2 -1981072 6 -75709 7 1040634 10 -1130427 14 -25072147 21 -10335327 25 1114325 26 -494196 27 -3841179 30 -751453
172368265750 1 1819960 2 -281915 5 -220551 7 1416864 8 -189265 12 -38288 14 -5378661 19 -693355 22 720 24 363425 28 -457267 29 -3117514
137846889863 1 -17702704 2 -5638536 5 -4167258 8 -730081 14 -12882829 21 -7426253 30 -579600
37525497643 1 18518535 2 3527614 3 421673 5 4167258 7 951279 8 730081 10 -1033361 14 -10036468 18 310510 21 -2021619 30 -107329
40262787378 2 3523849 8 3799781 9 17548 14 -10255211 21 -2169085 28 1016964 30 -611830
48288163563 1 -1311410 2 -3272505 7 -831080 8 -4392538 9 13781 10 47385 13 -131500 14 -1317452 21 -2601438 27 6011 28 499622 30 -644016
153643032766 1 -24851074 2 -1938173 3 -1177858 8 -1024889 14 -22919297 17 -284662 18 -867348 19 14527013 21 -8031672 22 -17822054 24 -2311077 30 -686929
21729354740 1 25666905 7 951279 8 1024889 10 -1033361 17 284662 19 -14527013 21 -1416199 22 17822054 24 2311077
49026690784 12 147757 19 1630116 21 16871915 22 -4330139 28 471448 30 597407
34126467598 14 3382593 17 593084 19 -1111467 20 450766 21 -3145655 22 4344275 24 2805041 30 3502168
86734827185 4 -4014515 5 1346216 14 4598405 17 545034 21 14806748 22 13756924 23 -246452 24 3511088 28 -523549 30 488697
7145637860 14 -1448995 22 -15328518 24 -1068484 28 523549
3403475472 12 38354 14 -436908 15 -2372253 21 -281842 22 -2808150 24 226712 30 -230406
36150070363 12 -27378 14 5445588 15 2887104 17 2600317 21 2845304 22 3323001 24 1738658 30 438292
1405154927
64406689296 12 -371693 14 10753879 21 4265260 30 1161926
154978165199 2 -1554222 10 -6636365 11 -6440006 12 -104668 14 -14809515 21 -6152065 26 -23546016 27 381987 30 -207431
20394222307 1 815831 2 -256742 7 951279 10 5603004 11 6440006 12 104668 14 -8109782 18 -1092861 21 -3295807 25 -1092861 26 23546016 30 -479498
82630620698 1 1946087 7 1515055 10 -210160 12 -297671 28 -495186 30 9330968
41714126654 2 -301452 8 -3542 14 471261 21 77615 30 -10773391
102867484317 8 379285 10 470422 12 453607 13 -333502 14 -5374912 21 -5541801 28 3133351 30 -5902091
93880465045 14 3149411 17 545034 21 14806748 22 15960 24 3166909 30 488697
143588395461 0 1033361 1 2590301 2 -803151 6 -30693 7 2273082 10 -571629 12 -371693 14 589315 21 75188 26 -131952 30 857277
89942771095 5 -527895 8 -445083 10 470422 12 656723 14 7033780 21 2115592 22 -5806 24 -624245 28 3726651 30 -7281221
37148504735 12 -68825 19 -1391913 21 -1920112 22 6316 24 1253146 28 -921577
"""


def witness():
    p0, t = [], []
    for line in WITNESS.strip().splitlines():
        a, *coeff = map(int, line.split())
        p0.append(F(a,10**12))
        d = {j: F(w,10**8) for j,w in zip(coeff[::2],coeff[1::2])}
        check(len(coeff) == 2*len(d) and all(0 <= j < DIM for j in d), 'witness columns')
        t.append(d)
    check(len(t) == 33, 'witness dimension')
    return p0, t


def equilibrate(rows, p0):
    """Correct the rounded p0 to an exact positive left kernel vector."""
    columns = list(zip(*(f.A for f in rows)))
    # Hold the first 9-6 and 10-6 transversal multipliers fixed.
    basis = [[e for k,e in enumerate(col) if k not in (20,22)] for col in columns]
    b0 = [[quantize(e,12) for e in col] for col in basis]
    inv = inverse(b0)
    norm = max(sum(map(abs,row)) for row in inv)
    error = max(sum((e-m).mag() for e,m in zip(col,mid))
                for col,mid in zip(basis,b0))
    residual = max(dot(col,p0).mag() for col in columns)
    check(norm*error < 1, 'rank perturbation')
    eps = F(1,10**8)
    check(norm*residual < eps*(1-norm*error), 'equilibrium correction')
    print('PASS rank 31 and exact equilibrium within 1e-8 of rounded multipliers')
    # An approximate left inverse of A for the quantitative corollary.
    left = []
    for col in zip(*inv):
        it = iter(col)
        left.append([F(0) if i in (20,22) else next(it) for i in range(33)])
    check(max(sum(map(abs,row)) for row in left)*DIM*error < F('1e-6'), 'left inverse')
    return [I(a-eps,a+eps) for a in p0], left


def local(x, endpoints):
    force_slider(x)
    rows = local_rows(x)
    p0, t = witness()
    p, left = equilibrate(rows,p0)
    # M = A^T T + T^T A + sum_i (p_i H_i - (p_i-d_i) K_i).
    m = [[I(0) for _ in VARS] for _ in VARS]
    extra = [F(0) for _ in VARS]
    low = []
    for f, u, w in zip(rows, p, t):
        d = STEP*sum(map(abs,w.values()))
        low.append(u.lo-d)
        for j, a in enumerate(f.A):
            if a.mag():
                for k, c in w.items():
                    m[j][k] += a*c
                    m[k][j] += a*c
        for (j,k),a in f.H.items():
            m[j][k] += u*a
            extra[j] += d*a.mag()
        for (j,k),a in f.K.items():
            m[j][k] -= (u-d)*a

    slack = min(-row[j].hi-extra[j]-sum(a.mag() for k,a in enumerate(row) if k!=j)
                for j,row in enumerate(m))
    check(min(low) > F(14,10000), 'positive multipliers')
    check(slack > F(14,10000), 'strict diagonal dominance')
    print('PASS minimum multiplier > 0.0014 and strict diagonal margin > 0.0014')
    print('PASS local minimum for |coordinate or angle change| <= 1/32, y7 unrestricted')
    stability(x, endpoints, rows, p, t, left)


def stability(x, endpoints, rows, p, t, left):
    """Quantitative corollary throughout the same 1/32 neighborhood."""
    r = x[-1]
    delta = (R0**2-r.lo**2)/(2*r.lo)
    weight = sum(u.hi+STEP*sum(map(abs,w.values())) for u,w in zip(p[:10],t[:10]))
    coarse = F('4e-5')
    check(weight < F('1.1') and 2*delta*weight < F('.0014')*coarse**2, 'coarse bound')
    cost = [H*sum(a.mag() for a in row.H.values()) for row in rows]
    for row, s in product(left, (-1,1)):
        k = max(max(0, s*c/u.lo) for c,u in zip(row,p))
        w = [k*u.hi-s*c for c,u in zip(row,p)]
        check(sum(w[:10]) < 382 and dot(w,cost) < 1605, 'stability coefficients')
    e = F('3e-10')
    check(382*delta < e*(1-F('1e-6')-1605*coarse), 'refined bound')

    # Exclude slider heights more than 10^-9 beyond the exact endpoints.
    lo, hi = endpoints
    z0, a0, _ = layout(x)
    u = F('1e-9')
    drift = I(-e,e)
    for i, section in [(6,I(SLIDER.lo,lo.hi-u)), (8,I(hi.lo+u,SLIDER.hi))]:
        z = {7: (z0[7][0]+drift,section), i: add(z0[i],(drift,drift))}
        b = add(scale(I(1-e*e/2,1),a0[i][0]), scale(drift,a0[i][1]))
        a = {7: a0[7], i: (b,rot(b))}
        tests = gaps(z,a,i,7)
        if i == 8:
            n = a[i][1]
            d = sub(z[i],z[7])
            check(n[0].lo > 0 and n[1].lo > 0 and dot(n,d).lo > 0, 'roof signs')
            tests[1] = dot(n,sub(d,(H,H)))-H
        check(max(g.hi for g in tests) < 0, ('refined obstruction',i))
    print('PASS at R <= 2.213866846134 in that neighborhood, distance to family < 1e-9')
    alternate_axes(x)


if __name__ == '__main__':
    solution = root()
    local(solution, family(solution))

