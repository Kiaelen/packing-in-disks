// Independent reference audit for the seven terminal window families not
// covered by audit_adapters.cpp (funnel11, cross11, distal11, away11,
// fringe_ring11, side_extended11, offset11::mask) and live tests of the real
// cert::Network::covered<flip>() disjunction / unified-bit logic from cert233.cpp.
//
// Drop into checks/eleven/ and compile with C++17 (GCC/Clang, SSE4.1):
//   g++ -O2 -std=c++17 -march=native -fsanitize=undefined audit_terminal.cpp -o audit_terminal
// No files are written and no network or heavy search is executed.

#define CERT233_NO_MAIN
#include "cert233.cpp"

#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <random>
#include <string>
#include <vector>

namespace audit {

using I = std::int64_t;
using W128 = __int128_t;
using cert::Box;

void fail(const std::string& msg) {
    std::cerr << "FAIL: " << msg << "\n";
    std::exit(1);
}

void expect(bool ok, const std::string& msg) {
    if (!ok) fail(msg);
}

constexpr W128 floor_div(W128 a, W128 b) {
    return a >= 0 ? a / b : -((-a + b - 1) / b);
}

constexpr W128 ceil_div(W128 a, W128 b) {
    return -floor_div(-a, b);
}

constexpr bool has_multiple(W128 lo, W128 hi, W128 period) {
    return ceil_div(lo, period) <= floor_div(hi, period);
}

// Independent specification of one closed coordinate-and-angle window.
// All bounds are exact integers at scale `s` (1000 or 1000000).
struct Spec {
    bool unconstrained = false;
    I x0 = 0, x1 = 0, y0 = 0, y1 = 0;
    I a0 = 0, a1 = 0;
    I s = 1000000;
};

// Independent conversion from thousandths of a radian to millionths of a degree,
// shrunk inward by 1 millionth of a degree for the <1e-6 reference error.
constexpr I ref_ang_lo(int a) { return I(a) * (a >= 0 ? 57296 : 57295) + 1; }
constexpr I ref_ang_hi(int a) { return I(a) * (a >= 0 ? 57295 : 57296) - 1; }

enum Family {
    FAM_FUNNEL = 0,
    FAM_CROSS = 1,
    FAM_DISTAL = 2,
    FAM_AWAY = 3,
    FAM_FRINGE_RING = 4,
    FAM_SIDE_EXT0 = 5,
    FAM_SIDE_EXT1 = 6,
    FAM_SIDE_EXT2 = 7,
    FAM_COUNT = 8
};

constexpr const char* fam_name(int fam) {
    constexpr const char* names[FAM_COUNT] = {
        "funnel11", "cross11", "distal11", "away11",
        "fringe_ring11", "side_extended11[0]", "side_extended11[1]", "side_extended11[2]"
    };
    return names[fam];
}

constexpr Spec family_spec(int fam, int id) {
    if (fam == FAM_FUNNEL) {
        const auto w = funnel11::window[id];
        I dx = I(w.dx) * 1000 - 1, dy = I(w.dy) * 1000 - 1;
        I da = I(w.da) * 57295 - 1;
        return {false, w.x - dx, w.x + dx, w.y - dy, w.y + dy,
                w.angle - da, w.angle + da, 1000000};
    }
    if (fam == FAM_CROSS) {
        const auto w = funnel11::window[id];
        const auto r = cross11::width[id];
        I dx = I(r.x) * 1000 - 1, dy = I(r.y) * 1000 - 1;
        I da = I(r.a) * 57295 - 1;
        return {false, w.x - dx, w.x + dx, w.y - dy, w.y + dy,
                w.angle - da, w.angle + da, 1000000};
    }
    if (fam == FAM_DISTAL) {
        const auto w = funnel11::window[id];
        const auto r = distal11::width[id];
        I dx = I(r.x) * 1000 - 1, dy = I(r.y) * 1000 - 1;
        I da = I(r.a) * 57295 - 1;
        return {false, w.x - dx, w.x + dx, w.y - dy, w.y + dy,
                w.angle - da, w.angle + da, 1000000};
    }
    if (fam == FAM_AWAY) {
        if (id == 6 || id == 8 || id == 9) return {true};
        const auto w = funnel11::window[id];
        const auto h = away11::width[id];
        return {false,
                w.x + I(h.x0) * 1000 + 1, w.x + I(h.x1) * 1000 - 1,
                w.y + I(h.y0) * 1000 + 1, w.y + I(h.y1) * 1000 - 1,
                w.angle + ref_ang_lo(h.a0), w.angle + ref_ang_hi(h.a1),
                1000000};
    }
    if (fam == FAM_FRINGE_RING) {
        if (id == 6 || id == 8 || id == 9) return {true};
        const auto w = fringe_ring11::window[id];
        return {false, w.xl, w.xh, w.yl, w.yh, w.lo, w.hi, 1000};
    }
    if (id == 6 || id == 8 || id == 9) return {true};
    const auto w = side_extended11::window[fam - FAM_SIDE_EXT0][id];
    return {false, w.xl, w.xh, w.yl, w.yh, w.lo, w.hi, 1000};
}

constexpr Spec offset_spec(int r, int id) {
    if (id == 6 || id == 8 || id == 9) return {true};
    const auto w = funnel11::window[id];
    const int k = 50 + 10 * r;
    const auto h = offset11::bounds(id, k);
    return {false,
            w.x + I(h.x0) * 1000 + 1, w.x + I(h.x1) * 1000 - 1,
            w.y + I(h.y0) * 1000 + 1, w.y + I(h.y1) * 1000 - 1,
            w.angle + ref_ang_lo(h.a0), w.angle + ref_ang_hi(h.a1),
            1000000};
}

// Independent 4-corner + exact modular interval containment test using 128-bit math.
template <int N, int D>
bool ref_contains(const Spec& sp, int id, Box x, I low, I high, bool reflected) {
    if (id < 1 || id > 11 || x.a > x.b || x.c > x.d || low > high) return false;
    if (sp.unconstrained) return true;
    const W128 sig = reflected ? -1 : 1;
    const W128 a = reflected ? -W128(high) : W128(low);
    const W128 b = reflected ? -W128(low) : W128(high);
    constexpr int cs[4] = {1, 0, -1, 0};
    constexpr int sn[4] = {0, 1, 0, -1};
    const W128 s = sp.s;
    const W128 period = W128(360) * s * D;
    for (int q = 0; q < (id == 7 ? 1 : 4); ++q) {
        bool ok = true;
        for (I u : {x.a, x.b}) {
            for (I v : {x.c, x.d}) {
                W128 rx = (W128(cs[q]) * u + W128(sn[q]) * v * sig) * s;
                W128 ry = (W128(cs[q]) * v * sig - W128(sn[q]) * u) * s;
                if (rx < W128(sp.x0) * N || rx > W128(sp.x1) * N ||
                    ry < W128(sp.y0) * N || ry > W128(sp.y1) * N) {
                    ok = false;
                }
            }
        }
        if (!ok) continue;
        if (id == 7) return low == 0 && high == 0;
        // Require m in Z with sp.a0*D <= (a + 90*q*D)*s - m*period
        // and (b + 90*q*D)*s - m*period <= sp.a1*D.
        W128 L = (b + W128(q) * 90 * D) * s - W128(sp.a1) * D;
        W128 U = (a + W128(q) * 90 * D) * s - W128(sp.a0) * D;
        if (has_multiple(L, U, period)) return true;
    }
    return false;
}

template <int N, int D>
bool call_family(int fam, int id, Box x, int lo, int hi, bool reflected) {
    if (fam == FAM_FRINGE_RING) return fringe_ring11::fits<N, D>(id, x, lo, hi, reflected);
    if (fam == FAM_SIDE_EXT0) return side_extended11::fits<N, D>(0, id, x, lo, hi, reflected);
    if (fam == FAM_SIDE_EXT1) return side_extended11::fits<N, D>(1, id, x, lo, hi, reflected);
    if (fam == FAM_SIDE_EXT2) return side_extended11::fits<N, D>(2, id, x, lo, hi, reflected);
    // funnel11, cross11, distal11, away11 have no built-in reflect flag;
    // the caller pre-reflects the box and negates [lo, hi] exactly as cert233.cpp does.
    Box r = reflected ? Box{x.a, x.b, -x.d, -x.c} : x;
    int l = reflected ? -hi : lo;
    int h = reflected ? -lo : hi;
    if (fam == FAM_FUNNEL) return funnel11::fits<N, D>(id, r, l, h);
    if (fam == FAM_CROSS) return cross11::fits<N, D>(id, r, l, h);
    if (fam == FAM_DISTAL) return distal11::fits<N, D>(id, r, l, h);
    return away11::fits<N, D>(id, r, l, h);
}

template <int N, int D>
offset11::bits ref_offset_mask(int id, Box x, I lo, I hi, offset11::bits wanted) {
    if (id < 1 || id > 11 || x.a > x.b || x.c > x.d || lo > hi) return 0;
    wanted &= offset11::all;
    if (id == 6 || id == 8 || id == 9 || !wanted) return wanted;
    offset11::bits out = 0;
    for (int r = 0; r < 19; ++r) {
        offset11::bits bit = offset11::bits(1) << r;
        if (!(wanted & bit)) continue;
        if (ref_contains<N, D>(offset_spec(r, id), id, x, lo, hi, false)) out |= bit;
    }
    return out;
}

// Rotate a box by -q*90 degrees so that +q quarter-turns brings it back to canonical frame.
Box unrotate_box(Box b, int q) {
    for (int k = 0; k < q; ++k) {
        int na = -b.d, nb = -b.c, nc = b.a, nd = b.b;
        b = {na, nb, nc, nd};
    }
    return b;
}

std::mt19937_64 rng(982451653ULL);
I rnd(I m) { return I(rng() % std::uint64_t(m)); }

// Exact boundary, +-1 out-of-bounds, reflection, quarter-turn, wrap, and extreme tests.
template <int N, int D>
void test_seven_families(int per_site) {
    long long total = 0, accepted = 0;
    constexpr int I_MIN = std::numeric_limits<int>::min();
    constexpr int I_MAX = std::numeric_limits<int>::max();

    auto check_one = [&](int fam, int id, Box x, int lo, int hi, bool mirror, const char* tag) {
        // Avoid signed overflow when negating I_MIN for families without reflect parameter.
        if (mirror && fam < FAM_FRINGE_RING &&
            (x.c == I_MIN || x.d == I_MIN || lo == I_MIN || hi == I_MIN)) {
            return;
        }
        // Check the label before looking it up, including in the negative tests.
        bool want = id >= 1 && id <= 11 &&
                    ref_contains<N, D>(family_spec(fam, id), id, x, lo, hi, mirror);
        bool got = call_family<N, D>(fam, id, x, lo, hi, mirror);
        if (got != want) {
            fail(std::string(fam_name(fam)) + " mismatch (" + tag + ") N=" +
                 std::to_string(N) + " D=" + std::to_string(D) +
                 " id=" + std::to_string(id) + " mirror=" + std::to_string(mirror));
        }
        ++total;
        accepted += int(got);
    };

    for (int fam = 0; fam < FAM_COUNT; ++fam) {
        // Invalid IDs and invalid boxes.
        check_one(fam, 0, {0, 0, 0, 0}, 0, 0, false, "id=0");
        check_one(fam, 12, {0, 0, 0, 0}, 0, 0, true, "id=12");
        check_one(fam, 1, {5, 4, 0, 0}, 0, 0, false, "x0>x1");
        check_one(fam, 1, {0, 0, 5, 4}, 0, 0, false, "y0>y1");
        check_one(fam, 1, {0, 0, 0, 0}, 5, 4, false, "lo>hi");

        for (int id = 1; id <= 11; ++id) {
            const Spec sp = family_spec(fam, id);
            if (sp.unconstrained) {
                for (bool mirror : {false, true}) {
                    check_one(fam, id, {-100, 100, -100, 100}, -50000, 50000, mirror, "unconstrained");
                    check_one(fam, id, {10, 5, 0, 0}, 0, 0, mirror, "unconstrained-badx");
                    check_one(fam, id, {0, 0, 0, 0}, 10, 5, mirror, "unconstrained-badang");
                }
                continue;
            }
            I ax0 = I(ceil_div(W128(sp.x0) * N, sp.s));
            I ax1 = I(floor_div(W128(sp.x1) * N, sp.s));
            I ay0 = I(ceil_div(W128(sp.y0) * N, sp.s));
            I ay1 = I(floor_div(W128(sp.y1) * N, sp.s));
            I aa0 = (id == 7) ? 0 : I(ceil_div(W128(sp.a0) * D, sp.s));
            I aa1 = (id == 7) ? 0 : I(floor_div(W128(sp.a1) * D, sp.s));
            expect(ax0 <= ax1 && ay0 <= ay1 && aa0 <= aa1,
                   std::string("empty discrete interior in ") + fam_name(fam));

            // Exact tight boundary acceptance AND guaranteed 1-grid-unit out-of-bounds rejection.
            for (bool mirror : {false, true}) {
                for (int q = 0; q < (id == 7 ? 1 : 4); ++q) {
                    auto probe = [&](I x0, I x1, I y0, I y1, I l, I h, bool must_be, const char* tag) {
                        Box b = unrotate_box({int(x0), int(x1), int(y0), int(y1)}, q);
                        I off = (id == 7) ? 0 : (-90 * q + 360 * (q - 1)) * I(D);
                        I al = l + off, ah = h + off;
                        if (mirror) {
                            b = {b.a, b.b, -b.d, -b.c};
                            I t = al; al = -ah; ah = -t;
                        }
                        check_one(fam, id, b, int(al), int(ah), mirror, tag);
                        bool got = call_family<N, D>(fam, id, b, int(al), int(ah), mirror);
                        if (got != must_be) {
                            fail(std::string(fam_name(fam)) + " exact boundary failed (" + tag +
                                 ") id=" + std::to_string(id) + " q=" + std::to_string(q));
                        }
                    };
                    // Full tight box: MUST accept.
                    probe(ax0, ax1, ay0, ay1, aa0, aa1, true, "tight-in");
                    // Single-unit violation on each of the 6 endpoints: MUST reject.
                    probe(ax0 - 1, ax1, ay0, ay1, aa0, aa1, false, "x0-1");
                    probe(ax0, ax1 + 1, ay0, ay1, aa0, aa1, false, "x1+1");
                    probe(ax0, ax1, ay0 - 1, ay1, aa0, aa1, false, "y0-1");
                    probe(ax0, ax1, ay0, ay1 + 1, aa0, aa1, false, "y1+1");
                    probe(ax0, ax1, ay0, ay1, aa0 - 1, aa1, false, "lo-1");
                    probe(ax0, ax1, ay0, ay1, aa0, aa1 + 1, false, "hi+1");
                }
                if (id == 7) {
                    // Verify id==7 strictly rejects 360-degree wrap and quarter turns.
                    Box b7{int(ax0), int(ax1), int(ay0), int(ay1)};
                    if (mirror) b7 = {b7.a, b7.b, -b7.d, -b7.c};
                    expect(!call_family<N, D>(fam, 7, b7, 360 * D, 360 * D, mirror),
                           "id=7 must reject 360*D");
                    expect(!call_family<N, D>(fam, 7, b7, -360 * D, -360 * D, mirror),
                           "id=7 must reject -360*D");
                    Box rot7 = unrotate_box({int(ax0), int(ax1), int(ay0), int(ay1)}, 1);
                    if (mirror) rot7 = {rot7.a, rot7.b, -rot7.d, -rot7.c};
                    expect(!call_family<N, D>(fam, 7, rot7, 0, 0, mirror),
                           "id=7 must reject quarter-turned frame");
                }
                // Randomized stress near boundaries, seams, and extreme integers.
                for (int j = 0; j < per_site; ++j) {
                    int mode = int(rnd(3));
                    auto pick = [&](I lo_i, I hi_i, bool up) -> I {
                        I p = mode == 0 ? (lo_i + hi_i) / 2 : (up ? hi_i : lo_i);
                        return mode == 2 ? p + rnd(5) - 2 : p;
                    };
                    I x0 = pick(ax0, ax1, false), x1 = pick(ax0, ax1, true);
                    I y0 = pick(ay0, ay1, false), y1 = pick(ay0, ay1, true);
                    I l = pick(aa0, aa1, false), h = pick(aa0, aa1, true);
                    int q = (id == 7) ? 0 : int(rnd(4));
                    Box b = unrotate_box({int(x0), int(x1), int(y0), int(y1)}, q);
                    I off = (id == 7) ? 0 : (360 * (rnd(7) - 3) - 90 * q) * I(D);
                    l += off; h += off;
                    if (mirror) {
                        b = {b.a, b.b, -b.d, -b.c};
                        I t = l; l = -h; h = -t;
                    }
                    check_one(fam, id, b, int(l), int(h), mirror, "rand");
                }
                // Extreme integer non-overflow tests.
                Box mid{int((ax0 + ax1) / 2), int((ax0 + ax1) / 2),
                        int((ay0 + ay1) / 2), int((ay0 + ay1) / 2)};
                if (mirror) mid = {mid.a, mid.b, -mid.d, -mid.c};
                check_one(fam, id, mid, I_MIN + 1, I_MAX, mirror, "ext-ang");
                check_one(fam, id, mid, I_MAX, I_MIN + 1, mirror, "ext-rev");
                check_one(fam, id, {I_MIN + 1, I_MAX, I_MIN + 1, I_MAX}, 0, 0, mirror, "ext-box");
            }
        }
    }

    // Invalid window index k for side_extended11.
    expect(!side_extended11::fits<N, D>(-1, 1, Box{0, 0, 0, 0}, 0, 0, false), "side_ext k=-1");
    expect(!side_extended11::fits<N, D>(side_extended11::count, 1, Box{0, 0, 0, 0}, 0, 0, false),
           "side_ext k=count");

    expect(accepted > 0 && accepted < total, "degenerate acceptance ratio in families");
    std::cout << "PASS 8 families N=" << N << " D=" << D
              << " tests=" << total << " accepted=" << accepted << "\n";
}

// Exhaustive boundary, +-1 violation, wanted-mask, and 19-index test for offset11::mask.
template <int N, int D>
void test_offset_mask(int per_index) {
    long long total = 0, nonzero = 0;
    auto check_m = [&](int id, Box x, int lo, int hi, offset11::bits wanted, const char* tag) {
        auto want = ref_offset_mask<N, D>(id, x, lo, hi, wanted);
        auto got = offset11::mask<N, D>(id, x, lo, hi, wanted);
        if (got != want) {
            fail(std::string("offset11::mask mismatch (") + tag + ") N=" +
                 std::to_string(N) + " D=" + std::to_string(D) +
                 " id=" + std::to_string(id));
        }
        ++total;
        nonzero += int(got != 0);
    };

    // Guard & garbage-high-bits checks.
    check_m(0, {0, 0, 0, 0}, 0, 0, 0xFFFFFFFFu, "id=0");
    check_m(12, {0, 0, 0, 0}, 0, 0, 0xFFFFFFFFu, "id=12");
    check_m(1, {2, 1, 0, 0}, 0, 0, offset11::all, "x0>x1");
    check_m(1, {0, 0, 2, 1}, 0, 0, offset11::all, "y0>y1");
    check_m(1, {0, 0, 0, 0}, 2, 1, offset11::all, "lo>hi");
    for (int id : {6, 8, 9}) {
        check_m(id, {-50, 50, -50, 50}, -10000, 10000, 0xFFFFFFFFu, "unconstrained-all");
        check_m(id, {-50, 50, -50, 50}, -10000, 10000, 0x00055555u, "unconstrained-sub");
        check_m(id, {-50, 50, -50, 50}, -10000, 10000, 0u, "unconstrained-zero");
        check_m(id, {5, 4, 0, 0}, 0, 0, offset11::all, "unconstrained-badx");
    }

    // All 19 bit indices r = 0..18 and all 8 constrained labels.
    constexpr int constrained[8] = {7, 2, 1, 3, 5, 11, 4, 10};
    for (int r = 0; r < 19; ++r) {
        const offset11::bits rbit = offset11::bits(1) << r;
        const offset11::bits sub_masks[4] = {offset11::all, rbit, offset11::all ^ rbit, 0xFFFFFFFFu};
        for (int id : constrained) {
            const Spec sp = offset_spec(r, id);
            I ax0 = I(ceil_div(W128(sp.x0) * N, sp.s));
            I ax1 = I(floor_div(W128(sp.x1) * N, sp.s));
            I ay0 = I(ceil_div(W128(sp.y0) * N, sp.s));
            I ay1 = I(floor_div(W128(sp.y1) * N, sp.s));
            I aa0 = (id == 7) ? 0 : I(ceil_div(W128(sp.a0) * D, sp.s));
            I aa1 = (id == 7) ? 0 : I(floor_div(W128(sp.a1) * D, sp.s));
            expect(ax0 <= ax1 && ay0 <= ay1 && aa0 <= aa1, "empty discrete offset11 box");

            for (int q = 0; q < (id == 7 ? 1 : 4); ++q) {
                auto probe = [&](I x0, I x1, I y0, I y1, I l, I h, bool bit_must_be, const char* tag) {
                    Box b = unrotate_box({int(x0), int(x1), int(y0), int(y1)}, q);
                    I off = (id == 7) ? 0 : (360 * (q - 2) - 90 * q) * I(D);
                    for (auto wm : sub_masks) {
                        check_m(id, b, int(l + off), int(h + off), wm, tag);
                    }
                    auto got = offset11::mask<N, D>(id, b, int(l + off), int(h + off), rbit);
                    if ((got == rbit) != bit_must_be) {
                        fail(std::string("offset11 exact boundary failed (") + tag + ") r=" +
                             std::to_string(r) + " id=" + std::to_string(id));
                    }
                };
                probe(ax0, ax1, ay0, ay1, aa0, aa1, true, "tight-in");
                probe(ax0 - 1, ax1, ay0, ay1, aa0, aa1, false, "x0-1");
                probe(ax0, ax1 + 1, ay0, ay1, aa0, aa1, false, "x1+1");
                probe(ax0, ax1, ay0 - 1, ay1, aa0, aa1, false, "y0-1");
                probe(ax0, ax1, ay0, ay1 + 1, aa0, aa1, false, "y1+1");
                probe(ax0, ax1, ay0, ay1, aa0 - 1, aa1, false, "lo-1");
                probe(ax0, ax1, ay0, ay1, aa0, aa1 + 1, false, "hi+1");
            }
            for (int j = 0; j < per_index; ++j) {
                int mode = int(rnd(3));
                auto pick = [&](I lo_i, I hi_i, bool up) -> I {
                    I p = mode == 0 ? (lo_i + hi_i) / 2 : (up ? hi_i : lo_i);
                    return mode == 2 ? p + rnd(5) - 2 : p;
                };
                int q = (id == 7) ? 0 : int(rnd(4));
                Box b = unrotate_box({int(pick(ax0, ax1, false)), int(pick(ax0, ax1, true)),
                                      int(pick(ay0, ay1, false)), int(pick(ay0, ay1, true))}, q);
                I off = (id == 7) ? 0 : (360 * (rnd(7) - 3) - 90 * q) * I(D);
                I l = pick(aa0, aa1, false) + off, h = pick(aa0, aa1, true) + off;
                check_m(id, b, int(l), int(h), offset11::all, "rand");
            }
        }
    }
    expect(nonzero > 0 && nonzero < total, "degenerate offset11 ratio");
    std::cout << "PASS offset11::mask N=" << N << " D=" << D
              << " tests=" << total << " nonzero=" << nonzero << "\n";
}

// Helper: compute the exact 31-bit cert233 mask on one square (matching cert::Network::covered).
unsigned all_bits_for(int id, Box r, int l, int h) {
    constexpr int N = cert::N, D = cert::deg;
    constexpr unsigned nwin = cert::Network::nwin;
    constexpr unsigned extra = cert::Network::extra;
    unsigned W = ((1u << nwin) - 1) + (unsigned(offset11::all) << nwin);
    if ((W & 1u) && !cross11::fits<N, D>(id, r, l, h)) W ^= 1u;
    if ((W & 2u) && !distal11::fits<N, D>(id, r, l, h)) W ^= 2u;
    if ((W & 4u) && !tilt11::fits<N, D>(id, r, l, h)) W ^= 4u;
    for (int j = 0; j < side11::count; ++j)
        if ((W & (8u << j)) && !side11::fits<N, D>(j, id, r, l, h)) W ^= 8u << j;
    for (int k = 0; k < side_extended11::count; ++k) {
        unsigned bit = 8u << (k + side11::count);
        if ((W & bit) && !side_extended11::fits<N, D>(k, id, r, l, h)) W ^= bit;
    }
    if ((W & (extra >> 2)) && !away11::fits<N, D>(id, r, l, h)) W ^= extra >> 2;
    if ((W & (extra >> 1)) && !fringe_ring11::fits<N, D>(id, r, l, h)) W ^= extra >> 1;
    if ((W & extra) && !fringe11::fits<N, D>(id, r, l, h)) W ^= extra;
    if (W >> nwin) {
        W = (W & ((1u << nwin) - 1)) |
            (unsigned(offset11::mask<N, D>(id, r, l, h, W >> nwin)) << nwin);
    }
    return W;
}

struct Placement {
    Box b;
    int ang; // in units of cert::deg = 1024 per degree, relative to label 7
};

int to_grid(I millionths) {
    W128 num = W128(millionths) * cert::N;
    return int(num >= 0 ? (num + 500000) / 1000000 : -((-num + 500000) / 1000000));
}

int to_ang(I millionths_deg) {
    W128 num = W128(millionths_deg) * cert::deg;
    return int(num >= 0 ? (num + 500000) / 1000000 : -((-num + 500000) / 1000000));
}

int mrad_to_ang(int mrad) {
    // 1 mrad = 57295.7795... millionths of a degree.
    return to_ang(I(mrad) * 57296);
}

Placement funnel_center(int id, int dx_m = 0, int dy_m = 0, int da_mrad = 0) {
    const auto w = funnel11::window[id];
    int gx = to_grid(w.x + I(dx_m) * 1000);
    int gy = to_grid(w.y + I(dy_m) * 1000);
    int ang = (id == 7) ? 0 : to_ang(w.angle) + mrad_to_ang(da_mrad);
    return {{gx, gx, gy, gy}, ang};
}

// Build a real cert::Network from per-label state lists (indexed by label 1..11)
// in either direct (flip=false) or reflected (flip=true) gauge, at fine or coarse
// resolution, with nontrivial signed potentials, and invoke Network::covered<flip>().
template <bool flip>
bool run_real_covered(const std::array<std::vector<Placement>, 12>& by_id, bool at_fine, int conditional_mode = -1) {
    // Reset global outer tables to tiny test-only states (no production search run).
    cert::fine.clear();
    cert::fineValue.clear();
    cert::states.clear();
    cert::offLo.clear();
    cert::offHi.clear();

    // Inner labels: direct -> (7, 2, 8); reflected -> v[0]=2, v[1]=7, v[2]=8.
    const Placement p7 = by_id[7].at(0);
    const Placement p2 = by_id[2].at(0);
    const Placement p8 = by_id[8].at(0);

    std::vector<cert::Pose> inner_poses;
    inner_poses.reserve(3);
    int lo0 = 0, hi0 = 0, lo1 = 0, hi1 = 0, lo2 = 0, hi2 = 0;
    if constexpr (!flip) {
        inner_poses.emplace_back(p7.b);
        inner_poses.emplace_back(p2.b);
        inner_poses.emplace_back(p8.b);
        lo0 = hi0 = p2.ang;
        lo1 = hi1 = p8.ang - p2.ang;
        lo2 = hi2 = cert::turn - p8.ang;
    } else {
        inner_poses.emplace_back(p2.b.reflect());
        inner_poses.emplace_back(p7.b.reflect());
        inner_poses.emplace_back(p8.b.reflect());
        // In covered<true>(): a={-hi0,0,lo1}, b={-lo0,0,hi1}, then test negates:
        // i=0 (id=2) sees [lo0, hi0]; i=1 (id=7) sees [0,0]; i=2 (id=8) sees [-hi1, -lo1].
        lo0 = hi0 = p2.ang;
        lo1 = hi1 = -p8.ang;
        lo2 = hi2 = cert::turn - lo0 - lo1;
    }

    cert::Matrix dummy_out(32, 32);
    std::fill(dummy_out.data.begin(), dummy_out.data.end(), 2 * cert::turn);
    std::vector<int> coarse_val;
    cert::Network net(0, 1, 2, lo0, lo1, lo2, hi0, hi1, hi2, dummy_out, inner_poses, coarse_val);
    net.atfine = at_fine;

    const int base = flip ? 1 : 0;
    for (int j = 0; j < 8; ++j) {
        const int id = funnel11::outer_id[j];
        const int m = flip ? (9 - j) % 8 : j;
        expect(!by_id[id].empty(), "empty test outer slot");
        for (size_t s = 0; s < by_id[id].size(); ++s) {
            const Placement& pl = by_id[id][s];
            Box stored = flip ? pl.b.reflect() : pl.b;
            // Nontrivial signed potentials to verify shift cancellation in covered().
            int pot = ((j * 13 + int(s) * 7) % 2 == 0 ? 1 : -1) * (173 + 41 * j + 19 * int(s));
            int ang_pre = flip ? -pl.ang : pl.ang;
            int q = 0;
            cert::Network::Node node{};
            if (at_fine) {
                q = int(cert::fine.size());
                cert::fine.emplace_back(stored);
                cert::fineValue.push_back(pot);
                node.q = q;
                node.l[base] = ang_pre + pot;
                node.u[base] = ang_pre + pot;
            } else {
                q = int(cert::states.size());
                cert::states.emplace_back(stored);
                coarse_val.push_back(pot);
                // Small nonzero group offset spread [-2, +3] (~0.005 deg) within window margins.
                cert::offLo.push_back(-2);
                cert::offHi.push_back(3);
                node.q = q;
                node.l[base] = ang_pre + pot;
                node.u[base] = ang_pre + pot;
            }
            if (conditional_mode >= 0) {
                expect(!flip && q < 32, "conditional fixture range");
                node.l[1]=node.u[1]=node.l[0]-p2.ang;
                node.l[2]=node.u[2]=node.l[0]-p8.ang;
            }
            net.dom[m].push_back(node);
        }
    }
    if (conditional_mode >= 0) {
        if (!at_fine && by_id[3].size()==2) {
            // Verify the residual really reaches coarse edge propagation.
            auto probe=net;
            probe.dom[3].erase(probe.dom[3].begin());
            expect(probe.project(3,true), "residual must survive projection");
            expect(!probe.sparsepass<true>(2), "incompatible test edge must prune");
        }
        return conditional_mode ? net.conditional<true>() : net.conditional<false>();
    }
    return net.covered<flip>();
}

void test_real_network_conditional() {
    std::array<std::vector<Placement>,12> base;
    for (int i=1;i<=11;++i) base[i].push_back(funnel_center(i));
    for (bool fine : {true,false}) {
        for (int mode : {0,1}) {
            auto test=[&](const auto& cfg){return run_real_covered<false>(cfg,fine,mode);};
            expect(test(base),"all states inside the selected window");
            auto inner=base; inner[7][0]=funnel_center(7,150);
            expect(!test(inner),"uncovered inner state");
            auto width=base; width[6][0]=funnel_center(6,132);
            expect(test(width)==(mode==1),"cross and distal widths differ");
            auto outside=base; outside[6][0]=funnel_center(6,150);
            expect(!test(outside),"no inside state at this slot");
            if (!fine) {
                // The synthetic matrix makes every residual edge impossible.
                // The deliberately distinct domain sizes exercise both exits.
                auto extra=base; extra[3].push_back(funnel_center(3,250));
                expect(test(extra),"outside state eliminated by incompatible edge");
                extra[3].erase(extra[3].begin());
                expect(!test(extra),"a wholly outside slot is deferred");
            }
        }
    }
    std::cout << "PASS conditional<false/true> both widths, inner and outer rejection, coarse residual pruning\n";
}

void test_real_network_covered() {
    cert::init_trig();

    // Verify cert233.cpp bit-layout invariants directly.
    static_assert(cert::Network::nwin == 12, "expected 12 lower window bits");
    static_assert((offset11::all >> (32 - cert::Network::nwin)) == 0, "offset bits fit");

    // ------------------------------------------------------------------
    // Case 1: id==3 disjunction MUST accept when two states of id==3 are
    // covered by DISJOINT surviving bits (cross11 vs tilt11), and MUST
    // reject if an uncovered third state is added to id==3.
    // ------------------------------------------------------------------
    {
        std::array<std::vector<Placement>, 12> cfg;
        for (int id = 1; id <= 11; ++id) cfg[id].push_back(funnel_center(id));

        const Placement p3_upright = funnel_center(3);
        const auto tw3 = tilt11::window[3];
        const Placement p3_tilted{{to_grid(tw3.x), to_grid(tw3.x),
                                   to_grid(tw3.y), to_grid(tw3.y)},
                                  to_ang(tw3.angle)};

        // Independently verify that non-3 bits contain both groups and that
        // the two id==3 states share ZERO valid bits.
        unsigned w10 = ~0u;
        for (int id = 1; id <= 11; ++id) {
            if (id == 3) continue;
            const auto& pl = cfg[id][0];
            w10 &= all_bits_for(id, pl.b, pl.ang, pl.ang);
        }
        unsigned m_up = all_bits_for(3, p3_upright.b, p3_upright.ang, p3_upright.ang);
        unsigned m_ti = all_bits_for(3, p3_tilted.b, p3_tilted.ang, p3_tilted.ang);
        expect((w10 & m_up) != 0, "upright id=3 must have surviving bit");
        expect((w10 & m_ti) != 0, "tilted id=3 must have surviving bit");
        expect((w10 & m_up & m_ti) == 0, "two id=3 states must require distinct bits");

        cfg[3] = {p3_upright, p3_tilted};
        for (bool af : {true, false}) {
            expect(run_real_covered<false>(cfg, af), "id=3 disjunction direct must pass");
            expect(run_real_covered<true>(cfg, af), "id=3 disjunction reflected must pass");
        }
        // Adding one uncovered state to id==3 must fail.
        cfg[3].push_back({{to_grid(1200000), to_grid(1200000), 0, 0}, to_ang(45000000)});
        for (bool af : {true, false}) {
            expect(!run_real_covered<false>(cfg, af), "id=3 with bad state direct must fail");
            expect(!run_real_covered<true>(cfg, af), "id=3 with bad state reflected must fail");
        }
    }

    // ------------------------------------------------------------------
    // Case 2a & 2b: Non-3 labels MUST use one unified bit.
    // Construct a base configuration where ONLY bit 0 (cross11) and bit 9
    // (away11, i.e. nwin - 3) survive the other 10 squares, then:
    //   (2a) put two disjoint-bit states in ONE non-3 slot (id=10) -> MUST REJECT.
    //   (2b) splice two different non-3 slots (id=10 in away11 only, id=4 in cross11 only) -> MUST REJECT.
    // ------------------------------------------------------------------
    {
        std::array<std::vector<Placement>, 12> base_cfg;
        for (int id = 1; id <= 11; ++id) base_cfg[id].push_back(funnel_center(id));
        // Move id=5, 11, 4 into the exact intersection of cross11 and away11
        // (outside distal11 and all 19 offset11 bits).
        base_cfg[5][0] = funnel_center(5, 0, 90, -70);
        base_cfg[11][0] = funnel_center(11, 0, 0, -60);
        base_cfg[4][0] = funnel_center(4, -40, 0, -70);

        const Placement p10_cross_only = funnel_center(10, 0, 50, 0);
        const Placement p10_away_only = funnel_center(10, 0, -125, 0);

        unsigned w_other = ~0u;
        for (int id = 1; id <= 11; ++id) {
            if (id == 10) continue;
            w_other &= all_bits_for(id, base_cfg[id][0].b, base_cfg[id][0].ang, base_cfg[id][0].ang);
        }
        unsigned m10_c = all_bits_for(10, p10_cross_only.b, p10_cross_only.ang, p10_cross_only.ang);
        unsigned m10_a = all_bits_for(10, p10_away_only.b, p10_away_only.ang, p10_away_only.ang);
        expect((w_other & m10_c) == 1u, "p10_cross_only must match solely cross11");
        expect((w_other & m10_a) == (1u << (cert::Network::nwin - 3)), "p10_away_only must match solely away11");

        // Each single state passes individually.
        auto cfg_c = base_cfg; cfg_c[10] = {p10_cross_only};
        auto cfg_a = base_cfg; cfg_a[10] = {p10_away_only};
        for (bool af : {true, false}) {
            expect(run_real_covered<false>(cfg_c, af), "single cross11 direct must pass");
            expect(run_real_covered<true>(cfg_c, af), "single cross11 reflected must pass");
            expect(run_real_covered<false>(cfg_a, af), "single away11 direct must pass");
            expect(run_real_covered<true>(cfg_a, af), "single away11 reflected must pass");
        }
        // (2a) Two disjoint-bit states in non-3 slot id=10 MUST be rejected.
        auto cfg_mix_slot = base_cfg;
        cfg_mix_slot[10] = {p10_cross_only, p10_away_only};
        for (bool af : {true, false}) {
            expect(!run_real_covered<false>(cfg_mix_slot, af), "mixed non-3 slot direct must fail");
            expect(!run_real_covered<true>(cfg_mix_slot, af), "mixed non-3 slot reflected must fail");
        }
        // (2b) Cross-label splice: id=10 in away11-only, id=4 in cross11-only -> MUST reject.
        auto cfg_splice = base_cfg;
        cfg_splice[10] = {p10_away_only};
        cfg_splice[4] = {funnel_center(4, 0, 0, 0)};
        for (bool af : {true, false}) {
            expect(!run_real_covered<false>(cfg_splice, af), "cross-label splice direct must fail");
            expect(!run_real_covered<true>(cfg_splice, af), "cross-label splice reflected must fail");
        }
        // (2c) Wrong-chirality check: direct-valid config must NOT pass reflected gauge.
        {
            // Build network directly (flip=false layout) and call covered<true>() on the SAME network.
            cert::fine.clear(); cert::fineValue.clear();
            std::vector<cert::Pose> ip;
            for (int label : {7, 2, 8}) ip.emplace_back(cfg_c[label][0].b);
            cert::Matrix dm(1, 1); std::vector<int> cv;
            cert::Network net(0, 1, 2, cfg_c[2][0].ang, cfg_c[8][0].ang - cfg_c[2][0].ang,
                              cert::turn - cfg_c[8][0].ang, cfg_c[2][0].ang,
                              cfg_c[8][0].ang - cfg_c[2][0].ang, cert::turn - cfg_c[8][0].ang,
                              dm, ip, cv);
            net.atfine = true;
            for (int j = 0; j < 8; ++j) {
                int id = funnel11::outer_id[j];
                int q = int(cert::fine.size());
                cert::fine.emplace_back(cfg_c[id][0].b);
                cert::fineValue.push_back(0);
                net.dom[j].push_back({q, {cfg_c[id][0].ang, cfg_c[id][0].ang - cfg_c[2][0].ang, 0},
                                         {cfg_c[id][0].ang, cfg_c[id][0].ang - cfg_c[2][0].ang, 0}});
            }
            expect(net.covered<false>(), "direct gauge must accept direct layout");
            expect(!net.covered<true>(), "reflected gauge must reject unreflected layout");
        }
    }

    // ------------------------------------------------------------------
    // Case 3: Real offset11 bit-18 (k=230) exclusive closure with wild
    // unconstrained labels 6, 8, 9, and rejection when id=5 shifts out.
    // ------------------------------------------------------------------
    {
        std::array<std::vector<Placement>, 12> cfg;
        const Placement wild{{to_grid(1200000), to_grid(1200000), 0, 0}, to_ang(45000000)};
        cfg[7] = {funnel_center(7)};
        cfg[2] = {funnel_center(2)};
        cfg[1] = {funnel_center(1)};
        cfg[3] = {funnel_center(3)};
        cfg[5] = {funnel_center(5, -20, 200, -237)};
        cfg[11] = {funnel_center(11, 0, 0, -140)};
        cfg[4] = {funnel_center(4, -35, 0, -125)};
        cfg[10] = {funnel_center(10, 0, -132, 0)};
        cfg[6] = {wild}; cfg[8] = {wild}; cfg[9] = {wild};

        unsigned w = ~0u;
        for (int id = 1; id <= 11; ++id)
            w &= all_bits_for(id, cfg[id][0].b, cfg[id][0].ang, cfg[id][0].ang);
        expect(w == (1u << (cert::Network::nwin + 18)), "must match solely offset11 bit 18");
        for (bool af : {true, false}) {
            expect(run_real_covered<false>(cfg, af), "offset11 bit-18 direct must pass");
            expect(run_real_covered<true>(cfg, af), "offset11 bit-18 reflected must pass");
        }
        cfg[5] = {funnel_center(5, -20, 200, -246)};
        expect(!run_real_covered<false>(cfg, true), "offset11 bit-18 shifted out must fail");
    }

    // ------------------------------------------------------------------
    // Case 4: Real side_extended11[1] exclusive closure with wild 6, 8, 9.
    // ------------------------------------------------------------------
    {
        std::array<std::vector<Placement>, 12> cfg;
        const Placement wild{{to_grid(1200000), to_grid(1200000), 0, 0}, to_ang(45000000)};
        for (int id = 1; id <= 11; ++id) {
            if (id == 6 || id == 8 || id == 9) { cfg[id] = {wild}; continue; }
            const auto w = side_extended11::window[1][id];
            int gx = to_grid(I(w.xl + w.xh) * 500);
            int gy = to_grid(I(w.yl + w.yh) * 500);
            int ang = (id == 7) ? 0 : to_ang(I(w.lo + w.hi) * 500);
            cfg[id] = {{{gx, gx, gy, gy}, ang}};
        }
        // Push id=7 to x=0.580 so it exits cross11/distal11/away11/offset11.
        cfg[7][0].b = {to_grid(580000), to_grid(580000), to_grid(350000), to_grid(350000)};
        unsigned w = ~0u;
        for (int id = 1; id <= 11; ++id)
            w &= all_bits_for(id, cfg[id][0].b, cfg[id][0].ang, cfg[id][0].ang);
        expect(w == (8u << (side11::count + 1)), "must match solely side_extended11[1]");
        for (bool af : {true, false}) {
            expect(run_real_covered<false>(cfg, af), "side_extended11[1] direct must pass");
            expect(run_real_covered<true>(cfg, af), "side_extended11[1] reflected must pass");
        }
        cfg[5][0].ang += 2 * cert::deg;
        expect(!run_real_covered<false>(cfg, true), "side_extended11[1] shifted out must fail");
    }

    // Case 5: Real side_extended11[2] exclusive closure with wild 6, 8, 9.
    // ------------------------------------------------------------------
    {
        std::array<std::vector<Placement>, 12> cfg;
        const Placement wild{{to_grid(1200000), to_grid(1200000), 0, 0}, to_ang(45000000)};
        for (int id = 1; id <= 11; ++id) {
            if (id == 6 || id == 8 || id == 9) { cfg[id] = {wild}; continue; }
            const auto w = side_extended11::window[2][id];
            int gx = to_grid(I(w.xl + w.xh) * 500);
            int gy = to_grid(I(w.yl + w.yh) * 500);
            int ang = (id == 7) ? 0 : to_ang(I(w.lo + w.hi) * 500);
            cfg[id] = {{{gx, gx, gy, gy}, ang}};
        }
        // A 0.75 degree shift stays in window 2 but excludes away and offset windows.
        cfg[3][0].ang += (3 * cert::deg) / 4;
        unsigned w = ~0u;
        for (int id = 1; id <= 11; ++id)
            w &= all_bits_for(id, cfg[id][0].b, cfg[id][0].ang, cfg[id][0].ang);
        expect(w == (8u << (side11::count + 2)), "must match solely side_extended11[2]");
        for (bool af : {true, false}) {
            expect(run_real_covered<false>(cfg, af), "side_extended11[2] direct must pass");
            expect(run_real_covered<true>(cfg, af), "side_extended11[2] reflected must pass");
        }
        cfg[5][0].ang += 10 * cert::deg;
        expect(!run_real_covered<false>(cfg, true), "side_extended11[2] shifted out must fail");
    }

    std::cout << "PASS real cert::Network::covered<flip>() disjunction, unified non-3, "
                 "reflection, offset11[18], and side_extended11[1..2]\n";
}

void test_label_tables() {
    constexpr int ord[11] = {7, 6, 9, 2, 1, 3, 5, 8, 11, 4, 10};
    constexpr int inn[3] = {7, 2, 8};
    constexpr int out[8] = {6, 9, 1, 3, 5, 11, 4, 10};
    for (int i = 0; i < 11; ++i) {
        int r = ord[(11 - i) % 11];
        expect(funnel11::ordered_id[i] == ord[i], "funnel11 ordered_id");
        expect(fringe_ring11::ordered_id[i] == ord[i], "fringe_ring11 ordered_id");
        expect(side_extended11::ordered_id[i] == ord[i], "side_extended11 ordered_id");
        expect(fringe_ring11::reflected_ordered_id[i] == r, "fringe_ring11 reflected_ordered_id");
        expect(side_extended11::reflected_ordered_id[i] == r, "side_extended11 reflected_ordered_id");
    }
    for (int i = 0; i < 3; ++i) {
        expect(funnel11::inner_id[i] == inn[i] && fringe_ring11::inner_id[i] == inn[i] &&
               side_extended11::inner_id[i] == inn[i], "inner_id mismatch");
    }
    for (int i = 0; i < 8; ++i) {
        expect(funnel11::outer_id[i] == out[i] && fringe_ring11::outer_id[i] == out[i] &&
               side_extended11::outer_id[i] == out[i], "outer_id mismatch");
    }
    // Verify pi conversion bracket 57295*pi < 180000 < 57296*pi using Machin enclosure.
    expect(W128(57295) * 3141592654LL < W128(180000) * 1000000000LL, "57295 lower bound");
    expect(W128(57296) * 3141592653LL > W128(180000) * 1000000000LL, "57296 upper bound");
    std::cout << "PASS label tables and radian-to-degree conversion bounds\n";
}

} // namespace audit

int main() {
    audit::test_label_tables();
    audit::test_seven_families<8192, 1024>(1000);
    audit::test_seven_families<1000000, 1000000>(300);
    audit::test_seven_families<1000, 1000>(300);
    audit::test_seven_families<11393, 1739>(300);
    audit::test_offset_mask<8192, 1024>(200);
    audit::test_offset_mask<1000000, 1000000>(60);
    audit::test_offset_mask<1000, 1000>(60);
    audit::test_offset_mask<11393, 1739>(60);
    audit::test_real_network_covered();
    audit::test_real_network_conditional();
    std::cout << "PASS audit_terminal.cpp all checks passed\n";
    return 0;
}

