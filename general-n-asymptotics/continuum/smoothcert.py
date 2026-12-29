"""Exact finite verification of the real-vertex case in smoothcert.tex.

Run with python -I -B smoothcert.py.  No packages, inputs, floats, or
assert statements.  An unresolved leaf raises an exception.  A scale S
represents quantities other than angles.  A quarter-turn is Q angle ticks.
Suffixes lo, hi and capital U refer to lower and upper bounds.
"""

from bisect import bisect_left, bisect_right
from math import isqrt


S = 10**9
Q = 1 << 16
L = Q // 2
K = 24
M = 10**20
PI = 314159265358979323846  # PI/M < pi < (PI+1)/M


def ceil(x, y):
    return -(-x // y)


def sqrt_hi(x):
    return isqrt(x) + 1


s = sqrt_hi(S*S//2)                       # upper bound on 1/sqrt(2)


def radians(t):
    """Upper bound on a nonnegative angle in radians."""
    return ceil((PI+1)*t*S, 2*Q*M)


def sine_table():
    """Taylor through x^25. The error bound is 64/M, including truncations."""
    lo, hi = [], []
    for i in range(Q+1):
        x = PI*i // (2*Q)
        term = total = x
        for j in range(2, 26, 2):
            term = term*x*x // (M*M*j*(j+1))
            total += term if j % 4 == 0 else -term
        lo.append(max(0, (total-64)*S // M))
        hi.append(min(S, ceil((total+64)*S, M)))
    for i in range(Q):
        lo[i+1] = max(lo[i+1], lo[i])
    for i in range(Q, 0, -1):
        hi[i-1] = min(hi[i-1], hi[i])
    return lo, hi


sn, snU = sine_table()
cs, csU = sn[::-1], snU[::-1]
support = [sn[i]+cs[i] for i in range(L+1)]
for i in range(L):
    support[i+1] = max(support[i+1], support[i])


def asin_lo(y):
    return max(0, bisect_left(snU, y) - 1)


def asin_hi(y):
    return min(Q, bisect_right(sn, y))


def direction(x):
    """Return a signed branch interval, or the full range at a seam."""
    a, b = x
    n = (a+L)//Q
    if a <= n*Q-L or b >= n*Q+L:
        return -L, L
    return a-n*Q, b-n*Q


def angle_limit(d):
    """Both axis deviations from a side of length at most d are this small."""
    if 4*d*d <= 5*S*S:
        return min(L, Q - asin_lo(S*S // d))
    return min(L, bisect_right(support, d+ceil(S*S, 4*d)))


def deviation(pair):
    """Distance to multiples of Q on a closed interval."""
    a, b = pair
    h = abs((a+b+Q) % (2*Q) - Q)          # twice midpoint distance
    return max(0, (h+a-b)//2), min(L, (h+b-a+1)//2)


def sub(x, y):
    return x[0]-y[1], x[1]-y[0]


def plus(x, y):
    return x[0]+y[0], x[1]+y[1]


def sine(pair):
    a, b = pair
    u, v = min(a, 2*Q-b), Q - max(0, a-Q, Q-b)
    return sn[u], snU[v]


def primitive(t, upper):
    """Bounds for eight times the signed integral of the sector density."""
    n, u = divmod(t+L, Q)
    u -= L
    k = abs(u)
    if upper == (u >= 0):
        tan = ceil(snU[k]*S, cs[k])
    else:
        tan = sn[k]*S // csU[k]
    return 2*n*S + (tan if u >= 0 else -tan)


def sector(start, width):
    """Upper bound for eight times the area swept by the square sector."""
    a, b = start
    n, u = divmod(width, Q)
    # A maximal start is (Q-u)/2 modulo Q, possibly on a half tick.
    if (2*a-(Q-u)-1)//(2*Q) < (2*b-(Q-u))//(2*Q):
        j = (Q-u)//2
        return 2*n*S + 2*(S-sn[j]*S//csU[j])
    return max(primitive(x+width, True)-primitive(x, False) for x in (a, b))


def intrusion(d, angle, alpha0):
    """Bound all intrusions across one side by a common rectangle."""
    if d*d <= 2*S*S:
        return 0
    width = sqrt_hi(d*d-2*S*S)
    base = isqrt(max(0, 4*S*S-d*d)) // 2
    # gamma >= alpha_0 and gamma - alpha_0 <= pi/2
    extra = sn[min(Q, max(0, angle[0]-alpha0))]
    rect = ceil(width*max(0, s-max(base, extra)), S)
    if base == 0:
        return rect
    e = ceil(d*d-2*S*S, 4*S)
    chord = ceil(2*e*sqrt_hi(e*S)*(4*s+3*ceil(S*S,base)), 15*S*S)
    return min(rect, chord)


def correction(deviations):
    a, b, high = deviations
    low = max(a,b)
    return (max(0,min(S//32, (cs[high]-snU[high])//10)),
            min(S//32, ceil(csU[low]-sn[low], 10)))


def test(box):
    """Return a certificate type, or zero to request subdivision.

    The box is contracted in place before it is split.  The first entry is
    the interval of lengths a, the next two are A, B, and the final three
    are the local angles t_A, t_B, t_C.
    """
    (a, ah), (x, xh), (y, yh) = box[:3]
    for _ in range(2):
        ah = min(ah, 2*snU[xh])
        if a > ah:
            return 1
        x, xh = max(x, asin_lo(a//2)), min(xh, yh)
        y, yh = max(y, x), min(yh, (2*Q-x+1)//2)
        xh = min(xh, 2*Q-2*y)
        if x > xh or y > yh:
            return 1
    c, ch = max(y, 2*Q-xh-yh, (2*Q-xh)//2), 2*Q-x-y
    if c > ch:
        return 1
    angle = [(x, xh), (y, yh), (c, ch)]
    r = a*S // (2*snU[xh])
    rh = min(S, ceil(ah*S, 2*sn[x]))
    if r > rh:
        return 1
    st = [sine(w) for w in angle]
    d = [a]
    dh = [ah]
    for i in (1, 2):
        d.append(max(d[-1], 2*r*st[i][0]//S))
        dh.append(ceil(2*rh*st[i][1], S))
    for i in (1, 0):
        dh[i] = min(dh[i], dh[i+1])
    if any(d[i] > dh[i] for i in range(3)):
        return 1
    limit = [angle_limit(h) for h in dh]
    t = []
    for (l, h), v in zip(box[3:], (limit[1], limit[0], limit[0])):
        t.append((max(l, -v), min(h, v)))
        if t[-1][0] > t[-1][1]:
            return 1
    box[:] = [(a, dh[0]), (x, xh), (y, yh)] + t

    # Lower bound for area remaining after all outside intrusions.
    alpha0 = asin_hi(ceil(S*S, 2*r))
    loss = 0
    for i in range(3):
        j, k = (i+1)%3, (i+2)%3
        loss += intrusion(dh[i], angle[i], alpha0)

    # SAT projected onto either square's axes, plus disk exclusion.
    left = [t[1], plus(t[2], angle[2]), plus(t[0], angle[0])]
    right = [t[2], t[0], sub(t[1], angle[1])]
    z, zh, signed, deviations = [], [], [], []
    for i in range(3):
        l, lh = deviation(left[i])
        p, ph = deviation(right[i])
        if max(l, p) > limit[i]:
            return 2
        proj = ceil(dh[i]*csU[min(l, p)], S)
        if proj < S:
            return 2
        v, vh = deviation(sub(left[i], right[i]))
        # The projection condition also improves side and radius bounds.
        d[i] = max(d[i], (S+support[v])*S//(2*csU[min(l,p)]))
        r = max(r, d[i]*S//(2*st[i][1]))
        if d[i] > dh[i] or r > rh:
            return 2
        deviations.append((l, p, min(limit[i], max(lh, ph))))
        low, high = direction(left[i]), direction(right[i])
        signed.append(1 if low[0] > high[1] else -1 if low[1] < high[0] else 0)
        z.append(v)
        zh.append(min(vh, bisect_right(support, 2*proj-S)))
    if sum(z) > Q:
        return 2
    for i in range(3):
        d[i] = max(d[i], 2*r*st[i][0]//S, d[i-1] if i > 0 else 0)
        if d[i] > dh[i]:
            return 2
    box[0] = (d[0],dh[0])
    box[1] = (max(x,asin_lo(d[0]//2)),xh)
    box[2] = (max(y,asin_lo(d[1]//2)),yh)
    if box[1][0] > xh or box[2][0] > yh:
        return 2
    area = max(d[(i+1)%3]*d[(i+2)%3]*st[i][0]//(2*S*S) for i in range(3))-loss
    # At fixed a,A, area rises with B up to C. At fixed a,B, area falls with A.
    area = max(area,d[0]*d[0]*sn[y]*sine((xh+y,xh+y))[0]//(2*S*S*snU[xh])-loss)
    cost, charge = 9*S, 0
    tariffs = [correction(angles) for angles in deviations]
    for i in range(3):
        j, k = (i+1)%3, (i+2)%3
        zh[i] = min(zh[i], zh[j]+zh[k], Q-z[j]-z[k])
        if z[i] > zh[i]:
            return 2
        cost = min(cost, ceil(2*(dh[j]*radians(zh[k])+dh[k]*radians(zh[j])), S))

        lower, upper = tariffs[i]
        if signed[i] < 0:
            charge -= PI*z[i]*lower//(2*Q*M)
        else:
            charge += ceil(radians(zh[i])*upper,S)

    # Sector bounds for the three angles and clipping at C.
    starts = [t[0], (-t[1][1], -t[1][0]), t[2]]
    f = ceil(sum(sector(starts[i], angle[i][1]) for i in range(3)), 8)
    band, bandhi = deviation(sub(t[2], angle[1]))
    depth = max(0, support[band]//2 - ceil(dh[0]*st[1][1], S))
    if depth:
        area += depth*depth // snU[2*bandhi]
    if K*(area-f-charge) >= cost:
        return 3
    if sum(zh) >= Q:
        return 0

    # Widths and coefficients for the disjoint gaps.
    e = []
    opp = [sub(t[0],angle[2]), plus(t[1],angle[2]), sub(t[2],angle[1])]
    for i in range(3):
        j, k = (i+1)%3, (i+2)%3
        radial = min(deviation(plus(left[i], angle[i]))[0],
                     deviation(sub(right[i], angle[i]))[0])
        top = cs[min(Q, angle[i][1])]*S//(2*csU[radial])
        if ch > Q and i != 2:
            rel = deviations[2][1-i]
            top = min(top, st[1-i][0]*S//(2*csU[rel]), sn[max(c,Q)//2]//2)
        if dh[i]*dh[i] > 2*S*S:
            top = 0
        elif r < s:
            height = max(d[j]*st[k][0], d[k]*st[j][0]) // S
            beta = deviation(opp[i])[1]
            proj = ceil(csU[beta]+snU[beta], 2)
            top = min(top, max(0, height-proj))
        # sin(2z)/(4z), with value 1/2 at zero
        u = zh[i]
        kink = top*top*sn[2*u]//(4*S*radians(u)) if u else top*top//(2*S)
        lo, hi, m = deviations[i]
        kink = kink*S*S//(csU[min(lo,hi)]**2)
        speed = sn[u]*S//radians(u) if u else S
        speed = speed*S*S//(csU[lo]*csU[hi])
        first = max(0, (cs[m]-snU[m])//2)
        w = min(first,top)
        pos = max(kink, speed*top*(2*first+top)//(2*S*S))
        neg = max(kink, speed*w*(2*first-w)//(2*S*S))
        lower, upper = tariffs[i]
        pos -= upper
        neg += lower
        coefficient = pos if signed[i] > 0 else neg if signed[i] < 0 else min(pos,neg)
        if m == L:
            coefficient = min(coefficient,kink)
        e.append(coefficient)

    residual = 0
    for i in range(3):
        j, k = (i+1)%3, (i+2)%3
        coef = K*(e[j]+e[k])-2*dh[i]
        tlo = max(0, z[j]+z[k]-zh[i])
        thi = min(2*zh[j], 2*zh[k], zh[j]+zh[k]-z[i])
        if tlo > thi:
            return 2
        residual += coef*(tlo if coef >= 0 else thi)
    return 4 if residual >= 0 else 0


def check():
    initial = [(S, sqrt_hi(3*S*S)), (Q//3, ceil(2*Q, 3)),
               (Q//3, ceil(5*Q, 6)), (-L, L), (-L, L), (-L, L)]
    weight = [15*Q, 19*S, 16*S, 3*S, 3*S, 3*S]
    stack = [(initial, 0)]
    counts = [0]*5
    max_depth = 0
    while stack:
        box, depth = stack.pop()
        max_depth = max(depth, max_depth)
        answer = test(box)
        counts[answer] += 1
        if sum(counts)%500000 == 0:
            print("trace",counts,max_depth,flush=True)
        if answer:
            continue
        widths = [weight[i]*(h-l) if h-l > 1 else 0
                  for i, (l, h) in enumerate(box)]
        i = widths.index(max(widths))
        l, h = box[i]
        mid = (l+h)//2
        if l >= mid or mid >= h or depth >= 120:
            raise ArithmeticError("Unresolved box", box)
        for part in ((mid, h), (l, mid)):
            child = box.copy()
            child[i] = part
            stack.append((child, depth+1))
    if sum(counts[1:]) != counts[0]+1:
        raise ArithmeticError("Tree accounting failed")
    print("Verified K =", K, "nodes =", sum(counts), "depth =", max_depth)
    print("split, bounds, angles, sectors, gaps =", counts)


def test_aux(box,which,K):
    (a,ah),(x,xh),(y,yh)=box[:3]
    for _ in range(2):
        ah=min(ah,2*snU[xh])
        if a>ah: return 1
        x,xh=max(x,asin_lo(a//2)),min(xh,yh)
        y,yh=max(y,x),min(yh,(2*Q-x+1)//2)
        xh=min(xh,2*Q-2*y)
        if x>xh or y>yh:return 1
    c,ch=max(y,2*Q-xh-yh,(2*Q-xh)//2),2*Q-x-y
    if c>ch:return 1
    angle=[(x,xh),(y,yh),(c,ch)]
    r=a*S//(2*snU[xh]); rh=min(S,ceil(ah*S,2*sn[x]))
    if r>rh:return 1
    st=[sine(w) for w in angle]
    d=[a]; dh=[ah]
    for i in (1,2):
        d.append(max(d[-1],2*r*st[i][0]//S))
        dh.append(ceil(2*rh*st[i][1],S))
    for i in (1,0):
        dh[i]=min(dh[i],dh[i+1])
    if any(d[i]>dh[i] for i in range(3)):return 1
    area=max(d[j]*d[k]*st[i][0]//(2*S*S) for i,j,k in [(0,1,2),(1,2,0),(2,0,1)])
    alpha0=asin_hi(ceil(S*S,2*r))
    area-=sum(intrusion(dh[i],angle[i],alpha0) for i in range(3))
    j,k=(which+1)%3,(which+2)%3
    lim=angle_limit(dh[which])
    T=[(max(i,-lim),min(u,lim)) for i,u in box[3:]]
    if any(v>z for v,z in T):return 1
    box[:]=[(a,dh[0]),(x,xh),(y,yh)]+T
    # Coordinates measured from oriented side jk, interior above.
    t,h=T
    proj=ceil(dh[which]*csU[min(deviation(t)[0],deviation(h)[0])],S)
    if 2*proj<S+support[deviation(sub(t,h))[0]]:return 1
    delta = min(deviation(sub(t,h))[1],bisect_right(support,2*proj-S))
    charge=ceil(dh[which]*radians(Q),S)+ceil(K*radians(delta),32)
    for i in (j,k):
        if angle[i][0] > Q:
            if 2*d[i] > 3*S:
                charge -= K*S//64
        elif 2*dh[i] > 3*S:
            charge += K*S//64
    bound=ceil(sector((-t[1],-t[0]),angle[j][1])+sector(h,angle[k][1]),8)
    if which!=2:
        # The largest angle is C.  Its altitude is a*sin(B).
        # When j=C and k=A, C's local direction is referenced to CA.
        band,bandhi=deviation(sub(h,angle[j]) if k==2 else plus(t,angle[k]))
        depth=max(0,support[band]//2-ceil(dh[0]*st[1][1],S))
        if depth:
            area+=depth*depth//snU[2*bandhi]
    return 2 if K*(area-bound)>=charge else 0

def verify(K):
    for which in range(3):
        initial=[(S,sqrt_hi(3*S*S)),(Q//3,ceil(2*Q,3)),(Q//3,ceil(5*Q,6)),(-L,L),(-L,L)]
        weight=[15*Q,19*S,16*S,3*S,3*S]
        stack=[(initial,0)]; counts=[0]*3; max_depth=0
        while stack:
            box,depth=stack.pop()
            max_depth=max(depth,max_depth)
            answer=test_aux(box,which,K)
            counts[answer]+=1
            if answer:continue
            widths=[weight[i]*(h-l) if h-l>1 else 0 for i,(l,h) in enumerate(box)]
            i=widths.index(max(widths))
            l,h=box[i]; mid=(l+h)//2
            if l>=mid or mid>=h or depth>=120:
                raise ArithmeticError("Unresolved",which,box,counts)
            for part in ((mid,h),(l,mid)):
                child=box.copy();child[i]=part
                stack.append((child,depth+1))
        if sum(counts[1:])!=counts[0]+1: raise ArithmeticError("Tree accounting")
        print("AUX",which,"K =",K,"counts",counts,"depth",max_depth,flush=True)

if __name__ == "__main__":
    verify(K)
    check()
