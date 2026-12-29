"""Independent annulus proof using integer Gauss-Legendre quadrature.

Run: python -I -B annulus-independent.py
No imports of the primary verifier. Error analysis in referee-field.md.
"""

from functools import lru_cache
from math import comb, factorial, isqrt

S = 10**48
N = 24
CERT = S//10**25                     # strict guard for elementary comparisons
PI = 3141592653589793238462643383279502884197169399375


def must(ok, *args):
    if not ok:
        raise ArithmeticError(*args)


def fp(x):
    return ("-" if x < 0 else "") + str(abs(x)//S) + "." + ("%048d" % (abs(x)%S))[:27]


def pi_check():
    def atan(n):
        v = sum((-1)**j * (S // ((2*j+1)*n**(2*j+1))) for j in range(40))
        must(81*n**81 > S)
        return v
    must(abs(16*atan(5)-4*atan(239)-PI) < 100)
    must(factorial(58)*5**58 > S*7**58)


pi_check()
A = PI//4
v, w = 4315*S//10000, 2265*S//10000
r0, rc, rt = 869*S//1000, 884*S//1000, 958362*S//10**6
D = [S*i//1000 for i in (0, 24, 48, 80, 130, 210, 340, 550, 786)]
for i in range(len(D)-1):
    must(64*(D[i+1]-D[i])**2 <= 25*(D[i]**2+(S//25)**2))
must(1000*2**(2*N)*factorial(N)**4*5**(2*N)*10**29 <
     (2*N+1)*factorial(2*N)**2*12**(2*N))


def coefficients(n):
    """Horner evaluation gives (2*S)^n times the Legendre polynomial at z/S."""
    return tuple((-1)**j*comb(n,j)*comb(2*n-2*j,n)*S**(2*j)
                 for j in range(n//2+1))


def legendre(z, c):
    x = z*z
    h = 0
    for v in c:
        h = h*x+v
    return h


def gauss():
    """Isolate all 24 simple Legendre roots and enclose their weights."""
    cn, cp = coefficients(N), coefficients(N-1)
    k = 2**10
    left = 0
    left_pos = legendre(left, cn) > 0
    pairs = []
    for j in range(1, k+1):
        right = S*j//k
        sign = legendre(right, cn)
        must(sign != 0)
        if (sign > 0) != left_pos:
            lo, hi = left, right
            while hi > lo+1:
                mid = (lo+hi)//2
                sign = legendre(mid, cn)
                must(sign != 0)
                if (sign > 0) == left_pos:
                    lo = mid
                else:
                    hi = mid
            must(legendre(lo, cn)*legendre(hi, cn) < 0)
            left_pos = not left_pos
            # Bound (2*S)^(N-1) P_(N-1) on [lo/S,hi/S].
            low = high = 0
            for c in cp:
                low = low*(lo**2 if low >= 0 else hi**2)+c
                high = high*(hi**2 if high >= 0 else lo**2)+c
            low = low*(lo if low >= 0 else hi)
            high = high*(hi if high >= 0 else lo)
            must(low*high > 0 and low <= high)
            # 2(1-z^2)/(N^2 P_(N-1)^2)
            k2 = 2*(2*S)**(2*N-2)
            wlo = k2*(S*S-hi*hi)//(N*N*S*max(low*low,high*high))
            whi = k2*(S*S-lo*lo)//(N*N*S*min(low*low,high*high))+1
            must(0 < wlo < whi and whi-wlo < S//10**35)
            pairs.extend([(-lo,wlo), (lo,wlo)])
        left = right
    must(len(pairs) == N)
    return sorted(pairs)


RULE = gauss()


def trig(t, offset):
    must(abs(t) < 7*S//5)
    s = v = S if offset == 0 else t
    for k in range(2+offset, 58, 2):
        v = -(v*t*t//(S*S*(k-1)*k))
        s += v
        if not v:
            break
    return s


@lru_cache(4096)
def co(t):
    return trig(t, 0)


@lru_cache(4096)
def si(t):
    return trig(t, 1)


def db(r, t):
    c = co(t)
    d = isqrt((S-r)**2+2*r*(S-c))
    return d, (r-c)*S//d


@lru_cache(8192)
def panel(r, a, b):
    md = mb = mv = 0
    for z, weight in RULE:
        t = (a+b+(b-a)*z//S)//2
        d, p = db(r,t)
        md += d*weight
        mb += p*weight
        mv += (S*S//d)*weight
    return tuple((b-a)*m//(2*S*S) for m in (md, mb, mv))


@lru_cache(16384)
def integrals(r, t):
    must(r0 <= r < 96*S//100 and 0 < t <= D[-1])
    md = mb = mv = 0
    for a, b in zip(D, D[1:]):
        u, v, x = panel(r, a, min(b,t))
        md += u
        mb += v
        mv += x
        if b >= t:
            break
    return md, mb, mv


def median():
    lo = 958362992681404371689823*S//10**24
    hi = lo+S//10**24
    while hi-lo > S//10**26:
        mid = (lo+hi)//2
        if integrals(mid,A)[1] < 0:
            lo = mid
        else:
            hi = mid
    must(integrals(lo,A)[1] < -S//10**28 and integrals(hi,A)[1] > S//10**28)
    u = (lo+hi)//2
    mass, _, inv = integrals(u,A)
    m = mass*S//A
    second = inv - si(A)*S*S//(u*db(u,A)[0])
    must(38416904490174117*S//10**17+CERT < m < 38416904490174118*S//10**17-CERT)
    print("median",fp(lo),fp(hi),"m",fp(m),"I''",fp(second))
    return u, mass, m, second


u, mass, m, second = median()


def plane(r, t, g):
    d,b = db(r,t)
    return d-r*si(t-g)//S, b-si(t-g), r*si(t)//d-r*co(t-g)//S


hstar = plane(u, A, w)[0]


def hh(r):
    return hstar+15*max(0,rc-r)**2//(4*S)


def hp(r):
    return -15*max(0,rc-r)//2


def phase(l,t):
    return co(v)-co(l-v)+co(t-w)-co(A-w)


def G(r,l,t):
    return ((l*plane(r,l,v)[0]+r*phase(l,t)+(A-t)*hh(r))//S
            + integrals(r,t)[0]-integrals(r,l)[0]-mass)


def B(r,l,t):
    return phase(l,t)+integrals(r,t)[1]-integrals(r,l)[1]+(A-t)*hp(r)//S


def near_tip():
    q = u-rt
    must(0 < q < S//10**6-CERT and rc < rt)
    ylo, yhi = 2159*S//1000, 2160*S//1000
    xlo, xhi = 1623*S//1000, 1625*S//1000
    r = (u+rt)//2
    _, br, bt = plane(r,A-yhi*q//(2*S),w)
    _, ar, at = plane(r,xhi*q//(2*S),v)
    brlo, brhi = br-41*S//10**7, br+41*S//10**7
    btlo, bthi = bt-57*S//10**7, bt+57*S//10**7
    arlo, arhi = ar-45*S//10**6, ar+45*S//10**6
    atlo, athi = at-45*S//10**6, at+45*S//10**6
    must(brhi < 0 < btlo and arhi < 0 and athi < 0)
    must(brhi*S+ylo*bthi < 0 and brlo*S+yhi*btlo > 0)
    must(3*A*q*S < (136*S//10**5-S//10**12)*(S-u)**2)
    dlow, dhigh = second-136*S//10**5, second+136*S//10**5
    must(dlow*S*S-yhi*yhi*bthi+xlo*xlo*atlo > 0)
    must(dhigh*S*S-ylo*ylo*btlo+xhi*xhi*athi < 0)
    must(dlow*S+xhi*arlo+yhi*brlo > 0)
    must(dhigh*S+xlo*arhi+ylo*brhi < 2*(si(v-xhi*q//S)-CERT)*xlo)
    must(xhi*q//S < v-CERT and A-yhi*q//S > w+CERT)
    print("tip checked")
    return xlo*q//S, xhi*q//S, A-yhi*q//S, A-ylo*q//S


LERR = S//10**12
TERR = S//10**20


def node(r,l,t):
    # Hints only, final acceptance by elementary strict sign tests.
    for _ in range(12):
        f, _, ft = plane(r,t,w)
        dt = (f-hh(r))*S//ft
        t -= dt
        if abs(dt) < TERR//100:
            break
    must(plane(r,t-TERR,w)[0] < hh(r)-CERT and plane(r,t+TERR,w)[0] > hh(r)+CERT,
         "upper root",fp(r),fp(t))
    for _ in range(12):
        dl = G(r,l,t)*S*S//(l*plane(r,l,v)[2])
        l -= dl
        if abs(dl) < LERR//100:
            break
    # abs(G_t) = abs(F_w - H) < 4 on all node brackets.
    must(G(r,l-LERR,t) > 4*TERR+CERT and G(r,l+LERR,t) < -4*TERR-CERT,
         "lower root",fp(r),fp(l))
    return r,l,t


def cover(a,b):
    r, R = b[0], a[0]
    l, L = min(a[1],b[1])-LERR, max(a[1],b[1])+LERR
    t, T = min(a[2],b[2])-TERR, max(a[2],b[2])+TERR
    must(r<R and 0<l<L<v and w<t<T<A-CERT and L<t)
    # Minimum signs for high and low implicit derivatives.
    data = (
        co(v)-R*co(L-v)//S,
        r*co(T-w)//S-co(2*t-w),
        co(w)-R*co(t-w)//S,
        hp(r)-db(R,T)[1]+si(t-w),
        2*si(t-w)+hp(r),
        -B(R,L,t),
        B(r,l,T)+2*l*si(v-L)//S,
    )
    return min(data)


def cone(z):
    r,l,t = z
    must(r==r0)
    h = hh(r)
    # F_v decreases on the left bracket.
    must(plane(r,l+LERR,v)[0]-m > CERT)
    must(plane(r,l-LERR,v)[0]-m < 2*r*si(v-l-LERR)//S-CERT)
    must(CERT < m-h < 2*r*si(t-TERR-w)//S-CERT)
    must(db(r,l-LERR)[0]-m > CERT)
    must(co(t+TERR)-r-(db(r,t+TERR)[0]-m) > CERT)
    must(40601726*S//10**8 < l-LERR < l+LERR < 40601727*S//10**8)
    must(42474828*S//10**8 < t-TERR < t+TERR < 42474829*S//10**8)
    print("cone",fp(l),fp(t))


def verify():
    lo,hi,low,high = near_tip()
    a = node(rt,(lo+hi)//2,(low+high)//2)
    must(lo+LERR+CERT < a[1] < hi-LERR-CERT)
    must(low+TERR+CERT < a[2] < high-TERR-CERT)
    step = S//10**9
    count = failed = 0
    margin = S
    while a[0] > r0:
        r,l,t = a
        y = max(r-step,r0)
        _,br,bt = plane(r,t,w)
        _,ar,at = plane(r,l,v)
        high_hint = t+(y-r)*(hp(r)-br)//bt
        low_hint = l-(y-r)*(l*ar+S*B(r,l,t))//(l*at)
        b = node(y,low_hint,high_hint)
        d = cover(a,b)
        if d <= CERT:
            failed += 1
            step = step*3//5
            must(step>S//10**15)
            continue
        count += 1
        margin = min(margin,d)
        a = b
        step = min(S//5000,step*33//32)
        if count%1000 == 0:
            print(count,fp(y),flush=True)
    cone(a)
    print("verified",count,"subdivisions",failed,"minimum margin",fp(margin))


if __name__ == "__main__":
    verify()
