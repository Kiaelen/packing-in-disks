"""Independent exact rational audit for the seven terminal window headers
not covered by audit_adapters.cpp / audit_windows.py, plus static wiring and
disjunction/unified-bit verification of cert233.cpp.

Drop into checks/eleven/ and run:
    python -I -B audit_terminal.py

Uses only the Python standard library. Performs no file writes, no network
calls, and no heavy computation. Exits nonzero on any discrepancy.
"""
from fractions import Fraction as F
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent


def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def read_header(name):
    return (HERE / name).read_text(encoding="utf8")


def read_cert233():
    return (HERE / "cert233.cpp").read_text(encoding="utf8")


def atan_interval(x):
    """Exact rational enclosure of atan(x) for 0 <= x <= 1/2 via 40 alternating terms."""
    check(0 <= x <= F(1, 2), "atan domain")
    # Term index 0..39: last term j=39 is negative, so partial sum is a lower bound,
    # and adding x^81/81 (bound on j=40 positive term) gives an upper bound.
    s = sum(F((-1) ** j, 2 * j + 1) * x ** (2 * j + 1) for j in range(40))
    return s, s + x ** 81 / 81


def pi_interval():
    """Machin's formula pi = 16*atan(1/5) - 4*atan(1/239)."""
    a_lo, a_hi = atan_interval(F(1, 5))
    b_lo, b_hi = atan_interval(F(1, 239))
    lo = 16 * a_lo - 4 * b_hi
    hi = 16 * a_hi - 4 * b_lo
    check(F("3.141592653") < lo < hi < F("3.141592654"), "pi Machin enclosure")
    return lo, hi


def parse_brace_rows(text, anchor):
    p = text.index(anchor)
    end = text.index("};", p)
    body = text[p:end]
    return [tuple(map(int, re.findall(r"-?\d+", m))) for m in re.findall(r"\{([^{}]+)\}", body)]


def parse_const_int(text, name):
    m = re.search(rf"\b{re.escape(name)}\s*=\s*(\d+)\s*;", text)
    check(m is not None, f"missing integer constant {name}")
    return int(m.group(1))


def parse_id_array(text, name):
    m = re.search(rf"\b{re.escape(name)}\s*\[\s*\d+\s*\]\s*=\s*\{{([^}}]+)\}}", text)
    check(m is not None, f"missing array {name}")
    return [int(x) for x in re.findall(r"-?\d+", m.group(1))]


def angle_lower(a):
    return a * (57296 if a >= 0 else 57295) + 1


def angle_upper(a):
    return a * (57295 if a >= 0 else 57296) - 1


def offset_bounds(site, k):
    if site == 7:
        return (-45, 55, -125, 125, 0, 0)
    if site == 2:
        return (-55, 65, -60, 40, -15, 15)
    if site == 1:
        return (-60, 55, -110, 75, -20, 20)
    if site == 3:
        return (-75, 75, -110, 90, -10, 10)
    if site == 5:
        return (-60, 10, k // 2, k, -k - 14, -k)
    if site == 11:
        return (-65, 65, -75, 75, -(17 * k // 20), -(2 * k // 5))
    if site == 4:
        return (-65, -11, -50, 50, -(7 * k // 10), -(2 * k // 5))
    if site == 10:
        return (-45, 65, -150, -(k // 2), -7, 7)
    raise ValueError(site)


def floor_div(a, b):
    return a // b


def ceil_div(a, b):
    return -((-a) // b)


def has_multiple(lo, hi, period):
    return ceil_div(lo, period) <= floor_div(hi, period)


def exact_contains(spec, site, box, lo, hi, N=8192, D=1024, reflected=False):
    x0, x1, y0, y1 = box
    if not (1 <= site <= 11 and x0 <= x1 and y0 <= y1 and lo <= hi):
        return False
    if spec is None:
        return True
    sx0, sx1, sy0, sy1, sa0, sa1, scale = spec
    sig = -1 if reflected else 1
    a = -hi if reflected else lo
    b = -lo if reflected else hi
    period = 360 * scale * D
    trig = ((1, 0), (0, 1), (-1, 0), (0, -1))
    for q in range(1 if site == 7 else 4):
        c, s = trig[q]
        ok = True
        for u in (x0, x1):
            for v in (y0, y1):
                rx = (c * u + s * v * sig) * scale
                ry = (c * v * sig - s * u) * scale
                if not (sx0 * N <= rx <= sx1 * N and sy0 * N <= ry <= sy1 * N):
                    ok = False
        if not ok:
            continue
        if site == 7:
            return lo == 0 and hi == 0
        L = (b + q * 90 * D) * scale - sa1 * D
        U = (a + q * 90 * D) * scale - sa0 * D
        if has_multiple(L, U, period):
            return True
    return False


def audit_headers(pi_lo, pi_hi):
    deg_per_mrad_lo = F(180000) / pi_hi
    deg_per_mrad_hi = F(180000) / pi_lo
    check(57295 < deg_per_mrad_lo < deg_per_mrad_hi < 57296, "radian-to-degree bracket")

    # 1. funnel.hpp
    t_funnel = read_header("funnel.hpp")
    funnel = parse_brace_rows(t_funnel, "window[12]")
    check(len(funnel) == 12 and funnel[0] == (0, 0, 0, 0, 0, 0), "funnel11 table size")
    check(parse_id_array(t_funnel, "outer_id") == [6, 9, 1, 3, 5, 11, 4, 10], "funnel outer_id")
    check(parse_id_array(t_funnel, "inner_id") == [7, 2, 8], "funnel inner_id")
    ord_ref = [7, 6, 9, 2, 1, 3, 5, 8, 11, 4, 10]
    ref_ord = [ord_ref[(11 - i) % 11] for i in range(11)]
    check(parse_id_array(t_funnel, "ordered_id") == ord_ref, "funnel ordered_id")
    for i in range(1, 12):
        x, y, ang, dx, dy, da = funnel[i]
        check(x > abs(y) >= 0, f"funnel octant {i}")
        check(dx > 0 and dy > 0, f"funnel positive box {i}")
        if i == 7:
            check(ang == 0 and da == 0, "funnel gauge at 7")
        else:
            check(0 <= ang <= 360_000_000 and da > 0, f"funnel angle {i}")
            check(da * 57295 - 1 < da * deg_per_mrad_lo - 1, f"funnel conservative angle {i}")

    # 2. funnel_cross.hpp (strictly contains funnel11)
    t_cross = read_header("funnel_cross.hpp")
    cross = parse_brace_rows(t_cross, "width[12]")
    check(len(cross) == 12 and cross[0] == (0, 0, 0), "cross11 table size")
    for i in range(1, 12):
        rx, ry, ra = cross[i]
        _, _, _, dx, dy, da = funnel[i]
        check(rx >= dx and ry >= dy and ra >= da, f"cross11 must enclose funnel11 at {i}")
        check((ra == 0) == (i == 7), f"cross11 gauge at {i}")

    # 3. funnel_distal.hpp
    t_distal = read_header("funnel_distal.hpp")
    distal = parse_brace_rows(t_distal, "width[12]")
    check(len(distal) == 12 and distal[0] == (0, 0, 0), "distal11 table size")
    for i in range(1, 12):
        rx, ry, ra = distal[i]
        check(rx > 0 and ry > 0 and ((ra == 0) == (i == 7)), f"distal11 width {i}")

    # 4. funnel_away.hpp
    t_away = read_header("funnel_away.hpp")
    away = parse_brace_rows(t_away, "width[12]")
    check(len(away) == 12 and away[0] == (0, 0, 0, 0, 0, 0), "away11 table size")
    check("id==6 || id==8 || id==9" in t_away, "away11 unconstrained guard")
    for i in range(1, 12):
        x0, x1, y0, y1, a0, a1 = away[i]
        if i in (6, 8, 9):
            check(away[i] == (0, 0, 0, 0, 0, 0), f"away11 zero row {i}")
            continue
        check(x0 * 1000 + 1 <= x1 * 1000 - 1 and y0 * 1000 + 1 <= y1 * 1000 - 1, f"away11 box {i}")
        if i == 7:
            check(a0 == 0 and a1 == 0, "away11 gauge at 7")
        else:
            check(angle_lower(a0) <= angle_upper(a1), f"away11 nonempty angle {i}")
            check(angle_lower(a0) >= max(a0 * deg_per_mrad_lo, a0 * deg_per_mrad_hi) + 1,
                  f"away11 lower conservative {i}")
            check(angle_upper(a1) <= min(a1 * deg_per_mrad_lo, a1 * deg_per_mrad_hi) - 1,
                  f"away11 upper conservative {i}")

    # 5. funnel_offset.hpp
    t_off = read_header("funnel_offset.hpp")
    check("all=(bits(1)<<19)-1" in t_off, "offset11 19-bit mask")
    check("id==6 || id==8 || id==9" in t_off, "offset11 unconstrained guard")
    check("fixed=(id==7 || id==2 || id==1 || id==3)" in t_off, "offset11 fixed set")
    check("bounds(id,50+10*r)" in t_off, "offset11 k=50+10*r")
    # Verify literal return expressions in offset11::bounds match offset_bounds().
    expected_snippets = [
        "case 7:  return {-45,55,-125,125,0,0};",
        "case 2:  return {-55,65,-60,40,-15,15};",
        "case 1:  return {-60,55,-110,75,-20,20};",
        "case 3:  return {-75,75,-110,90,-10,10};",
        "case 5:  return {-60,10,k/2,k,-k-14,-k};",
        "case 11: return {-65,65,-75,75,-(17*k/20),-(2*k/5)};",
        "case 4:  return {-65,-11,-50,50,-(7*k/10),-(2*k/5)};",
        "case 10: return {-45,65,-150,-(k/2),-7,7};",
    ]
    for sn in expected_snippets:
        check(sn in t_off, f"offset11::bounds changed: {sn}")
    for r in range(19):
        k = 50 + 10 * r
        for i in (7, 2, 1, 3, 5, 11, 4, 10):
            x0, x1, y0, y1, a0, a1 = offset_bounds(i, k)
            # Pre-filter box in funnel_offset.hpp: [-80000,80000] x [-160000,240000].
            check(-80 <= x0 and x1 <= 80 and -160 <= y0 and y1 <= 240,
                  f"offset11 prefilter exceeded at r={r}, id={i}")
            check(x0 * 1000 + 1 <= x1 * 1000 - 1 and y0 * 1000 + 1 <= y1 * 1000 - 1,
                  f"offset11 empty box r={r}, id={i}")
            if i == 7:
                check(a0 == 0 and a1 == 0, "offset11 gauge 7")
            else:
                check(angle_lower(a0) <= angle_upper(a1), f"offset11 empty angle r={r}, id={i}")
                check(angle_lower(a0) >= max(a0 * deg_per_mrad_lo, a0 * deg_per_mrad_hi) + 1,
                      f"offset11 lower conservative r={r}, id={i}")
                check(angle_upper(a1) <= min(a1 * deg_per_mrad_lo, a1 * deg_per_mrad_hi) - 1,
                      f"offset11 upper conservative r={r}, id={i}")

    # 6. fringe_ring.hpp
    t_fring = read_header("fringe_ring.hpp")
    fring = parse_brace_rows(t_fring, "window[12]")
    check(len(fring) == 12 and fring[0] == (0, 0, 0, 0, 0, 0), "fringe_ring11 table size")
    check("id==6 || id==8 || id==9" in t_fring, "fringe_ring11 unconstrained guard")
    check(parse_id_array(t_fring, "ordered_id") == ord_ref, "fringe_ring ordered_id")
    check(parse_id_array(t_fring, "reflected_ordered_id") == ref_ord, "fringe_ring ref_ordered")
    for i in range(1, 12):
        xl, xh, yl, yh, lo, hi = fring[i]
        if i in (6, 8, 9):
            check(fring[i] == (0, 0, 0, 0, 0, 0), f"fringe_ring zero row {i}")
            continue
        check(xl < xh and yl < yh, f"fringe_ring box {i}")
        if i == 7:
            check(lo == 0 and hi == 0, "fringe_ring gauge 7")
        else:
            check(0 < hi - lo < 360_000, f"fringe_ring angle span {i}")

    # 7. side_extended.hpp
    t_sext = read_header("side_extended.hpp")
    sext_cnt = parse_const_int(t_sext, "count")
    check(sext_cnt == 3, "side_extended11 count")
    sext_rows = parse_brace_rows(t_sext, "window[count][12]")
    check(len(sext_rows) == 12 * sext_cnt, "side_extended11 table size")
    check("id==6 || id==8 || id==9" in t_sext, "side_extended11 unconstrained guard")
    check(parse_id_array(t_sext, "ordered_id") == ord_ref, "side_ext ordered_id")
    check(parse_id_array(t_sext, "reflected_ordered_id") == ref_ord, "side_ext ref_ordered")
    for k in range(sext_cnt):
        check(sext_rows[12 * k] == (0, 0, 0, 0, 0, 0), f"side_ext zero header {k}")
        for i in range(1, 12):
            xl, xh, yl, yh, lo, hi = sext_rows[12 * k + i]
            if i in (6, 8, 9):
                check((xl, xh, yl, yh, lo, hi) == (0, 0, 0, 0, 0, 0), f"side_ext zero {k},{i}")
                continue
            check(xl < xh and yl < yh, f"side_ext box {k},{i}")
            if i == 7:
                check(lo == 0 and hi == 0, f"side_ext gauge 7 at {k}")
            else:
                check(0 < hi - lo < 360_000, f"side_ext angle span {k},{i}")

    print("PASS seven terminal headers parsed and exact rational bounds verified")
    return {
        "funnel": funnel,
        "cross": cross,
        "distal": distal,
        "away": away,
        "fringe_ring": fring,
        "side_ext": [sext_rows[12 * k : 12 * (k + 1)] for k in range(sext_cnt)],
        "side_ext_count": sext_cnt,
    }


def audit_cert233_wiring(tables):
    t_side = read_header("side.hpp")
    side_cnt = parse_const_int(t_side, "count")
    t_tilt = read_header("tilt.hpp")
    tilt = parse_brace_rows(t_tilt, "window[12]")
    t_fringe = read_header("fringe.hpp")
    fringe = parse_brace_rows(t_fringe, "window[12]")
    side_rows = parse_brace_rows(t_side, "window[count][12]")

    src = read_cert233()
    check("static constexpr unsigned nwin=6+side11::count+side_extended11::count;" in src,
          "nwin formula changed")
    nwin = 6 + side_cnt + tables["side_ext_count"]
    check(nwin == 12 and (19 <= 32 - nwin), "31-bit window mask overflow")
    check("for(int j:{7,4,2,5,6,1,0,3})" in src, "outer loop order must keep j=3 (id=3) last")
    for sn in (
        "for(int j=0;j<side11::count;j++)if((active&(8u<<j))&&!side11::fits<N,deg>(j,id,r,l,h))active^=8u<<j;",
        "for(int k=0;k<side_extended11::count;k++){",
        "unsigned bit=8u<<(k+side11::count);",
        "if((active&bit)&&!side_extended11::fits<N,deg>(k,id,r,l,h))active^=bit;",
        "if((active&(extra>>2))&&!away11::fits<N,deg>(id,r,l,h))active^=extra>>2;",
        "if((active&(extra>>1))&&!fringe_ring11::fits<N,deg>(id,r,l,h))active^=extra>>1;",
        "if((active&extra)&&!fringe11::fits<N,deg>(id,r,l,h))active^=extra;",
    ):
        check(sn in src, f"test() bit wiring changed: {sn}")
    check("if(id!=3)W=good;" in src, "id==3 disjunction guard missing")
    check("int m=flip?(9-j)%8:j;" in src, "reflected outer slot permutation changed")
    check("int id=funnel11::inner_id[flip&&i<2?1-i:i];" in src, "reflected inner swap changed")
    check("if constexpr(flip){r=r.reflect();int t=l;l=-h;h=-t;}" in src, "flip transform changed")

    # Independent exact Python mirror of all 31 bits to verify boundary, +-1,
    # id==3 disjunction, and non-3 unified-bit witness configurations.
    N, D = 8192, 1024
    funnel = tables["funnel"]

    def spec_of_bit(bit, site):
        if bit == 0:
            x, y, ang, *_ = funnel[site]
            rx, ry, ra = tables["cross"][site]
            return (x - rx * 1000 + 1, x + rx * 1000 - 1,
                    y - ry * 1000 + 1, y + ry * 1000 - 1,
                    ang - ra * 57295 + 1, ang + ra * 57295 - 1, 1_000_000)
        if bit == 1:
            x, y, ang, *_ = funnel[site]
            rx, ry, ra = tables["distal"][site]
            return (x - rx * 1000 + 1, x + rx * 1000 - 1,
                    y - ry * 1000 + 1, y + ry * 1000 - 1,
                    ang - ra * 57295 + 1, ang + ra * 57295 - 1, 1_000_000)
        if bit == 2:
            x, y, ang, dx, dy, da = tilt[site]
            return (x - dx, x + dx, y - dy, y + dy, ang - da, ang + da, 1_000_000)
        if 3 <= bit < 3 + side_cnt:
            xl, xh, yl, yh, lo, hi = side_rows[12 * (bit - 3) + site]
            return (xl, xh, yl, yh, lo, hi, 1000)
        if 3 + side_cnt <= bit < 3 + side_cnt + tables["side_ext_count"]:
            if site in (6, 8, 9):
                return None
            xl, xh, yl, yh, lo, hi = tables["side_ext"][bit - 3 - side_cnt][site]
            return (xl, xh, yl, yh, lo, hi, 1000)
        if bit == nwin - 3:  # away11
            if site in (6, 8, 9):
                return None
            x, y, ang, *_ = funnel[site]
            x0, x1, y0, y1, a0, a1 = tables["away"][site]
            return (x + x0 * 1000 + 1, x + x1 * 1000 - 1,
                    y + y0 * 1000 + 1, y + y1 * 1000 - 1,
                    ang + angle_lower(a0), ang + angle_upper(a1), 1_000_000)
        if bit == nwin - 2:  # fringe_ring11
            if site in (6, 8, 9):
                return None
            xl, xh, yl, yh, lo, hi = tables["fringe_ring"][site]
            return (xl, xh, yl, yh, lo, hi, 1000)
        if bit == nwin - 1:  # fringe11
            xl, xh, yl, yh, lo, hi = fringe[site]
            return (xl, xh, yl, yh, lo, hi, 1000)
        r = bit - nwin
        if site in (6, 8, 9):
            return None
        x, y, ang, *_ = funnel[site]
        x0, x1, y0, y1, a0, a1 = offset_bounds(site, 50 + 10 * r)
        return (x + x0 * 1000 + 1, x + x1 * 1000 - 1,
                y + y0 * 1000 + 1, y + y1 * 1000 - 1,
                ang + angle_lower(a0), ang + angle_upper(a1), 1_000_000)

    def mask31(site, box, ang):
        m = 0
        for b in range(nwin + 19):
            if exact_contains(spec_of_bit(b, site), site, box, ang, ang, N, D, False):
                m |= 1 << b
        return m

    def to_grid(millionths):
        v = millionths * N
        return (v + 500_000) // 1_000_000 if v >= 0 else -((-v + 500_000) // 1_000_000)

    def to_ang(millionths_deg):
        v = millionths_deg * D
        return (v + 500_000) // 1_000_000 if v >= 0 else -((-v + 500_000) // 1_000_000)

    def fpt(site, dx=0, dy=0, da_mrad=0):
        x, y, ang, *_ = funnel[site]
        gx, gy = to_grid(x + dx * 1000), to_grid(y + dy * 1000)
        a = 0 if site == 7 else to_ang(ang) + to_ang(da_mrad * 57296)
        return (gx, gx, gy, gy), a

    # 1. Exact id==3 disjunction witness: upright (bits 0,1) vs tilted (bits 2,10,11).
    w10 = (1 << (nwin + 19)) - 1
    for i in range(1, 12):
        if i != 3:
            w10 &= mask31(i, *fpt(i))
    m_up = mask31(3, *fpt(3))
    tx3, ty3, ta3, *_ = tilt[3]
    m_ti = mask31(3, (to_grid(tx3), to_grid(tx3), to_grid(ty3), to_grid(ty3)), to_ang(ta3))
    check((w10 & m_up) != 0 and (w10 & m_ti) != 0 and (w10 & m_up & m_ti) == 0,
          "id==3 disjunction witness mismatch")

    # 2. Exact non-3 unified-bit witness: cross11 (bit 0) vs away11 (bit 9 = nwin-3) at id=10.
    base = {i: fpt(i) for i in range(1, 12)}
    base[5] = fpt(5, 0, 90, -70)
    base[11] = fpt(11, 0, 0, -60)
    base[4] = fpt(4, -40, 0, -70)
    w_other = (1 << (nwin + 19)) - 1
    for i in range(1, 12):
        if i != 10:
            w_other &= mask31(i, *base[i])
    m10_c = mask31(10, *fpt(10, 0, 50, 0))
    m10_a = mask31(10, *fpt(10, 0, -125, 0))
    check((w_other & m10_c) == 1 and (w_other & m10_a) == (1 << (nwin - 3)),
          "non-3 cross11/away11 witness mismatch")
    check((w_other & m10_c & m10_a) == 0, "non-3 mixed slot must have empty intersection")

    # 3. Exact offset11 bit-18 (k=230) witness.
    wild = ((to_grid(1_200_000), to_grid(1_200_000), 0, 0), to_ang(45_000_000))
    off18 = {
        7: fpt(7), 2: fpt(2), 1: fpt(1), 3: fpt(3),
        5: fpt(5, -20, 200, -237), 11: fpt(11, 0, 0, -140),
        4: fpt(4, -35, 0, -125), 10: fpt(10, 0, -132, 0),
        6: wild, 8: wild, 9: wild,
    }
    w_off = (1 << (nwin + 19)) - 1
    for i in range(1, 12):
        w_off &= mask31(i, *off18[i])
    check(w_off == (1 << (nwin + 18)), "offset11 bit-18 witness mismatch")

    print("PASS cert233.cpp 31-bit wiring and exact rational disjunction/non-3/offset18 witnesses")


def optional_algebraic_check(tables, pi_lo, pi_hi):
    """If certify11.py is present nearby, verify funnel.hpp centers/angles against R_*."""
    for d in (HERE,):
        if (d / "certify11.py").is_file():
            sys.path.insert(0, str(d))
            import certify11 as c11
            x = c11.root()
            Z, A, _ = c11.layout(x, F(-3, 8))
            turns = {7: 2, 2: -1, 8: 1, 6: -1, 9: -1, 1: 0, 3: 0, 5: 1, 11: 2, 4: 2, 10: 2}
            pi_iv = c11.I(pi_lo, pi_hi)
            for i in range(1, 12):
                xc, yc, phi, *_ = tables["funnel"][i]
                e0 = A[i][0]
                for _ in range(turns[i] % 4):
                    e0 = c11.rot(e0)
                e1 = c11.rot(e0)
                check((c11.dot(e0, Z[i]) * 1_000_000 - xc).mag() < 1, f"funnel x approx {i}")
                check((c11.dot(e1, Z[i]) * 1_000_000 - yc).mag() < 1, f"funnel y approx {i}")
                alpha = c11.I((90 * turns[i] - 180) % 360)
                if i in c11.GROUP:
                    t = x[21 + c11.GROUP[i]]
                    # 2*atan(t) in degrees using 20-term alternating series on |t| < 1/2.
                    t_mag = t.mag()
                    check(t_mag < F(1, 2), "group tangent range")
                    s = c11.I(0)
                    for j in reversed(range(20)):
                        s = c11.I(F((-1) ** j, 2 * j + 1)) + s * t * t
                    err = t_mag ** 41 / 41
                    at = s * t + c11.I(-err, err)
                    alpha += 360 * at / pi_iv
                if alpha.lo < 0 or i == 10:
                    alpha += 360
                check((alpha * 1_000_000 - phi).mag() < 1, f"funnel angle approx {i}")
            print("PASS funnel.hpp centers and angles verified within 1e-6 against certify11.root()")
            return
    raise FileNotFoundError("certify11.py is required")


def main():
    pi_lo, pi_hi = pi_interval()
    tables = audit_headers(pi_lo, pi_hi)
    audit_cert233_wiring(tables)
    optional_algebraic_check(tables, pi_lo, pi_hi)
    print("PASS audit_terminal.py all checks passed")


if __name__ == "__main__":
    main()
