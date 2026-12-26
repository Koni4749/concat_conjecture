"""Zero-float closure of all 10 surviving one-digit mixed-sign singletons across
6 <= e3 <= 500 (all k >= 1 -> inf).

Uses:
  - m = 6..13: raw exact CRT modulo lcm(2^e2 * 5^e5, R) across all valid mixed-sign
    tuples for the 10 pairs.
  - m = 14..500: exact 2-adic Hensel root pinning, exact 5-adic residue pinning,
    a 12-prime modular quadratic-residue C kernel (`qr_sieve_12p`), and exact
    arbitrary-precision Python `isqrt(d0)` verification on every survivor.

100% self-contained (Python stdlib + compiled `qr_sieve_12p` C kernel), zero floats.
"""
import argparse
import ctypes
import os
import sys
import time
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path

VERIFY_DIR = Path(__file__).resolve().parent
ROOT_DIR = VERIFY_DIR.parent
KERNELS_DIR = VERIFY_DIR / "kernels"

if str(KERNELS_DIR) not in sys.path:
    sys.path.insert(0, str(KERNELS_DIR))
from build_kernels import build_all, lib_ext  # noqa: E402

QR_PRIMES = (3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)
SINGLETON_PAIRS = (
    (1, 7), (1, 9), (2, 9), (4, 7), (5, 9),
    (7, 1), (7, 4), (7, 5), (9, 2), (9, 4),
)

MAX_OUT = 200000
_OUT_Q = (ctypes.c_uint32 * MAX_OUT)()
_A_ARR = (ctypes.c_uint32 * 12)()
_B_ARR = (ctypes.c_uint32 * 12)()
_C_ARR = (ctypes.c_uint32 * 12)()
_LIB = None


def load_kernel():
    global _LIB
    if _LIB is not None:
        return _LIB
    lib_path = KERNELS_DIR / f"qr_sieve_12p{lib_ext()}"
    if not lib_path.is_file():
        build_all()
    lib = ctypes.CDLL(str(lib_path))
    lib.init_qr12.argtypes = []
    lib.init_qr12.restype = ctypes.c_int
    assert lib.init_qr12() == 12
    lib.sieve_quad_12p.argtypes = [
        ctypes.c_uint32,
        ctypes.POINTER(ctypes.c_uint32),
        ctypes.POINTER(ctypes.c_uint32),
        ctypes.POINTER(ctypes.c_uint32),
        ctypes.POINTER(ctypes.c_uint32),
        ctypes.c_int,
    ]
    lib.sieve_quad_12p.restype = ctypes.c_int
    _LIB = lib
    return _LIB


# ---------------------------------------------------------------------------
# Exact integer utilities (inlined for standalone execution)
# ---------------------------------------------------------------------------

def vp(n: int, p: int) -> int:
    assert n != 0
    n = abs(n)
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def odd_part_25(n: int) -> int:
    return n // ((2 ** vp(n, 2)) * (5 ** vp(n, 5)))


def lcm(a: int, b: int) -> int:
    return a // gcd(a, b) * b


def prime_factors(n: int) -> set[int]:
    f = set()
    d = 2
    while d * d <= n:
        while n % d == 0:
            f.add(d)
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f.add(n)
    return f


def is_sq(n: int) -> bool:
    if n < 0:
        return False
    r = isqrt(n)
    return r * r == n


def passes_reduced_mod9(i: int, j: int, h: int) -> bool:
    g3 = min(vp(i, 3), vp(j, 3), vp(h, 3))
    ir, jr, hr = i // (3 ** g3), j // (3 ** g3), h // (3 ** g3)
    return (ir * jr + (ir + jr) * hr) % 9 not in (3, 6)


def check_dyadic_laws(v2i: int, v2j: int, v2h: int) -> bool:
    if v2h == 0 and (v2i != 0 or v2j != 0):
        return False
    vs = sorted([v2i, v2j, v2h])
    if vs[2] == vs[1] and vs[2] > 0 and vs[0] != vs[2]:
        return False
    if vs[2] >= 2 and vs[1] == vs[2] - 1 and vs[0] <= vs[2] - 2:
        return False
    return True


def valid_tuples_m_ge6(m: int):
    T = 10 ** m
    res = []
    for i in range(1, 10):
        for j in range(1, 10):
            M = 10 * i + j
            MT = M * T
            v2i, v2j = vp(i, 2), vp(j, 2)
            v5i, v5j = vp(i, 5), vp(j, 5)
            for t in range(M + 1, 10 * M + 1):
                if t % 2 != 0 or MT % t != 0:
                    continue
                h = MT // t
                if not (T // 10 <= h < T):
                    continue
                s = t + 1
                B = h * s
                L = lcm(lcm(i, j), h)
                if B % L != 0:
                    continue
                v2h, v5h = vp(h, 2), vp(h, 5)
                if v5h <= max(v5i, v5j):
                    continue
                if vp(B, 5) != v5h or vp(B, 2) != max(v2i, v2j, v2h):
                    continue
                if not check_dyadic_laws(v2i, v2j, v2h):
                    continue
                is_odd_h = (v2h == 0)
                if not is_odd_h:
                    if v2h <= max(v2i, v2j) or v2h > m + vp(M, 2) - 1:
                        continue
                ok = True
                for p in prime_factors(i * j * h):
                    if p % 4 == 3:
                        vs = sorted([vp(i, p), vp(j, p), vp(h, p)])
                        if vs[2] > vs[1] and vs[0] != vs[1]:
                            ok = False
                            break
                        if vs[2] == vs[1] and vs[2] > 0 and vs[0] != vs[2]:
                            ok = False
                            break
                if not ok:
                    continue
                if (i * j + (i + j) * h) % 9 in (3, 6):
                    continue
                if not passes_reduced_mod9(i, j, h):
                    continue
                if t % 10 == 0:
                    sigma5, d3_max_5 = 1, min(3, vp(t, 5))
                elif t % 10 == 8:
                    sigma5, d3_max_5 = -1, min(3, vp(t + 2, 5))
                else:
                    continue
                res.append((i, j, t, sigma5, d3_max_5, is_odd_h))
    return res


def z_allowed_mod4_lock(z: int, i: int, j: int, h_odd: int, L_over_h_odd: int, sigma2: int) -> bool:
    for g in range(1, z + 1):
        if z % g == 0 and gcd(g, i) == 1 and gcd(g, j) == 1 and gcd(g, h_odd) == 1:
            if (L_over_h_odd * sigma2 * (z // g)) % 4 == 1:
                return True
    return False


# ---------------------------------------------------------------------------
# Exact discriminant verification, Hensel pinning, and 12-prime QR sieve
# ---------------------------------------------------------------------------

def check_d0_exact(i: int, j: int, h: int, s: int, F: int, R: int, P: int, I_ex: int, z: int, m: int, k: int, X: int) -> bool:
    if X <= 0 or X % R != 0:
        return False
    r_R = X // R
    C0 = I_ex * j * z - s * r_R
    d0 = (i * r_R * P) ** 2 - F * ((I_ex * j * z) ** 2 * F - 2 * h * r_R * C0 - F * r_R * r_R)
    if not is_sq(d0):
        return False
    sq = isqrt(d0)
    denom = h * I_ex * j * F
    num_base = i * r_R * P
    B = h * s
    d3 = len(str(R)) - 1
    a2_lo = 10 ** (m + k - d3)
    a2_hi = 10 ** (m + 1 + k - d3)
    for cand in (i * (num_base + sq), i * (num_base - sq)):
        if cand > 0 and cand % denom == 0:
            a1 = cand // denom
            if gcd(a1, i) == 1:
                num_a2 = I_ex * j * P * a1 + C0
                if num_a2 > 0 and num_a2 % (I_ex * F) == 0:
                    a2 = num_a2 // (I_ex * F)
                    if a2_lo <= a2 < a2_hi and gcd(a2, j) == 1:
                        A_val = a1 * P + R * a2 + z
                        if (a1 * a1 * j * j * h * h + a2 * a2 * i * i * h * h + z * z * i * i * j * j) * B * B == A_val * A_val * i * i * j * j * h * h:
                            return True
    return False


def hensel_root_2adic(F: int, U: int, h: int, I_ex: int, z: int, s2: int, prec: int) -> int:
    a_c = F + 2 * U
    b_c = -2 * h * U * I_ex * z
    c_c = (I_ex * U * z) ** 2 * F
    x = s2 * I_ex * U * z
    vdf = vp(2 * a_c * x + b_c, 2)
    target_f = prec + vdf
    mod_f = 1 << target_f
    mod_x = 1 << prec
    x %= mod_f
    cur = vp(a_c * x * x + b_c * x + c_c, 2) - vdf
    assert cur > vdf
    while cur < prec:
        next_cur = min(prec, 2 * cur - vdf)
        mod_step = 1 << next_cur
        fx = a_c * x * x + b_c * x + c_c
        dfx = 2 * a_c * x + b_c
        step = ((fx >> vdf) * pow((dfx >> vdf) % mod_step, -1, mod_step)) % mod_step
        x = (x - step) % mod_f
        cur = next_cur
    x %= mod_x
    assert (a_c * x * x + b_c * x + c_c) % mod_f == 0
    return x


def compute_c8_closed(i: int, h: int, I_ex: int, U: int, F: int, z: int, X_star: int) -> int:
    num = (h * I_ex * U) ** 2 * F
    den = i * i * (2 * (F + 2 * U) * X_star - 2 * h * U * I_ex * z)
    num_odd = num >> vp(num, 2)
    den_odd = den >> vp(den, 2)
    return ((-num_odd) * pow(den_odd % 8, -1, 8)) % 8


def allowed_u_5adic(i: int, j: int, t: int, s5: int, d3: int, z: int, m: int, k: int, mk5: int):
    if k < mk5 + 1:
        return 1, (0,)
    M = 10 * i + j
    h = (M * (10 ** m)) // t
    s = t + 1
    L = lcm(lcm(i, j), h)
    I_ex = gcd(s, odd_part_25(L // gcd(L, j * h)))
    U = j * (10 ** d3)
    r5 = t if s5 == 1 else (t + 2)
    v5i, v5j, v5h, v5U, v5r5 = vp(i, 5), vp(j, 5), vp(h, 5), vp(U, 5), vp(r5, 5)
    U5 = U // (5 ** v5U)
    h5 = h // (5 ** v5h)
    r5_5 = r5 // (5 ** v5r5)
    i5 = i // (5 ** v5i)
    if v5i == 0 and v5j == 1:
        if k >= mk5 + 2:
            rhs = (I_ex * z * (h5 * r5_5) ** 2) % 25
            return 25, ((rhs * pow((2 * s5 * U5) % 25, -1, 25)) % 25,)
        rhs = (I_ex * z * (h5 * r5_5) ** 2) % 5
        return 5, ((rhs * pow((2 * s5 * U5) % 5, -1, 5)) % 5,)
    elif v5i == 1 and v5j == 0:
        return 5, tuple(sorted({
            ((h5 * h5 * I_ex * U5 * a1sq) * pow((2 * s5 * i5 * i5 * z) % 5, -1, 5)) % 5
            for a1sq in (1, 4)
        }))
    elif v5i == 1 and v5j == 1:
        return 5, tuple(sorted({
            (((h5 * I_ex * U5) ** 2 * U5 * a1sq + i5 * i5 * U5 * (I_ex * z * h5 * r5_5) ** 2)
             * pow((i5 * i5 * 2 * s5 * I_ex * z * U5 * U5) % 5, -1, 5)) % 5
            for a1sq in (1, 4)
        }))
    else:
        c0_term = (i * i * U5 * (I_ex * z * h5 * r5_5) ** 2) if (v5r5 == d3) else 0
        return 5, tuple(sorted({
            (((h5 * I_ex * U5) ** 2 * U5 * a1sq + c0_term)
             * pow((i * i * 2 * s5 * I_ex * z * U5 * U5) % 5, -1, 5)) % 5
            for a1sq in (0, 1, 4)
        }))


def build_2adic_branches(i: int, V0: int, rc: int, X_star: int, c8: int):
    assert rc >= 3
    if i % 2 == 0:
        mod2 = 1 << (V0 + 3)
        rem2 = (X_star + (c8 << V0)) % mod2
        return [(rem2, mod2)]
    branches = []
    for r in range(rc - 2):
        mod2 = 1 << (V0 + 2 * r + 3)
        rem2 = (X_star + (c8 << (V0 + 2 * r))) % mod2
        branches.append((rem2, mod2))
    mod_tail = 1 << (V0 + 2 * (rc - 2))
    branches.append((X_star % mod_tail, mod_tail))
    return branches


def sieve_progression_12p(
    X0: int, step: int, X_max: int,
    i: int, j: int, h: int, s: int, F: int, U: int, R: int, P: int, I_ex: int, z: int, m: int, k: int,
):
    lib = load_kernel()
    if X0 == 0:
        X0 = step
    if X0 > X_max:
        return 0, 0, 0
    assert X0 % R == 0 and step % R == 0
    q_count = (X_max - X0) // step + 1
    r0 = X0 // R
    Sr = step // R

    for idx, p in enumerate(QR_PRIMES):
        ip_m = (i * (P % p)) % p
        F_m = F % p
        U_m = U % p
        h_m = h % p
        I_m = I_ex % p
        j_m = j % p
        z_m = z % p
        a2_m = (ip_m * ip_m - F_m * (F_m + 2 * U_m)) % p
        a1_m = (2 * F_m * h_m * I_m * j_m * z_m) % p
        t0_m = (I_m * j_m * z_m * F_m) % p
        a0_m = (t0_m * t0_m) % p
        r0_m = r0 % p
        Sr_m = Sr % p
        _A_ARR[idx] = (a2_m * Sr_m * Sr_m) % p
        _B_ARR[idx] = (((2 * a2_m * r0_m + a1_m) % p) * Sr_m) % p
        _C_ARR[idx] = (a2_m * r0_m * r0_m + a1_m * r0_m - a0_m) % p

    ns = lib.sieve_quad_12p(q_count, _A_ARR, _B_ARR, _C_ARR, _OUT_Q, MAX_OUT)
    assert ns <= MAX_OUT, f"MAX_OUT exceeded: {ns}"
    hits = 0
    for s_idx in range(ns):
        X = X0 + int(_OUT_Q[s_idx]) * step
        if check_d0_exact(i, j, h, s, F, R, P, I_ex, z, m, k, X):
            hits += 1
    return q_count, ns, hits


def run_mandatory_selftests():
    lib = load_kernel()
    t_st = time.time()

    # Self-Test 1: Round-trip recovery of (24, 70, 743) / (27, 9, 180)
    i, j, h, a1_true, a2_true, z = 27, 9, 180, 24, 70, 743
    R, P, B = 1000, 100000, 279180
    s = B // h
    U = j * R
    F = B - U
    L = lcm(lcm(i, j), h)
    I_full = gcd(s, L // gcd(L, j * h))
    A_true = a1_true * P + R * a2_true + z
    r_R_true = (I_full * j * A_true) // s - I_full * h * a2_true
    X_true = r_R_true * R
    step_st = 7 * R
    X0_st = X_true - 17 * step_st
    assert X0_st > 0
    for idx, p in enumerate(QR_PRIMES):
        ip_m = (i * (P % p)) % p
        F_m = F % p; U_m = U % p; h_m = h % p; I_m = I_full % p; j_m = j % p; z_m = z % p
        a2_m = (ip_m * ip_m - F_m * (F_m + 2 * U_m)) % p
        a1_m = (2 * F_m * h_m * I_m * j_m * z_m) % p
        t0_m = (I_m * j_m * z_m * F_m) % p
        a0_m = (t0_m * t0_m) % p
        r0_m = (X0_st // R) % p
        Sr_m = (step_st // R) % p
        _A_ARR[idx] = (a2_m * Sr_m * Sr_m) % p
        _B_ARR[idx] = (((2 * a2_m * r0_m + a1_m) % p) * Sr_m) % p
        _C_ARR[idx] = (a2_m * r0_m * r0_m + a1_m * r0_m - a0_m) % p
    ns = lib.sieve_quad_12p(50, _A_ARR, _B_ARR, _C_ARR, _OUT_Q, MAX_OUT)
    surv_qs = [int(_OUT_Q[idx]) for idx in range(ns)]
    assert 17 in surv_qs, f"Self-test 1 failed: q=17 dropped! surv={surv_qs}"
    C0_st = I_full * j * z - s * r_R_true
    d0_st = (i * r_R_true * P) ** 2 - F * ((I_full * j * z) ** 2 * F - 2 * h * r_R_true * C0_st - F * r_R_true * r_R_true)
    assert is_sq(d0_st)
    sq_st = isqrt(d0_st)
    denom_st = h * I_full * j * F
    roots_a1 = [c // denom_st for c in (i * (i * r_R_true * P + sq_st), i * (i * r_R_true * P - sq_st)) if c > 0 and c % denom_st == 0]
    assert a1_true in roots_a1 and (I_full * j * P * a1_true + C0_st) == I_full * F * a2_true

    # Self-Test 2: 2-adic Hensel branch coverage on 5 representative singletons at m=14, k=1
    for (ti, tj, tt, td3, tz, ts5) in (
        (7, 5, 160, 1, 1, 1),
        (2, 9, 80, 1, 3, 1),
        (4, 7, 160, 1, 1, 1),
        (7, 4, 160, 1, 1, 1),
        (9, 4, 800, 1, 3, 1),
    ):
        ts2 = -ts5
        m_t, k_t = 14, 1
        h_t = ((10 * ti + tj) * (10 ** m_t)) // tt
        s_t = tt + 1; B_t = h_t * s_t; U_t = tj * (10 ** td3); F_t = B_t - U_t
        P_t = 10 ** (m_t + 1 + k_t)
        L_t = lcm(lcm(ti, tj), h_t)
        I_t = gcd(s_t, odd_part_25(L_t // gcd(L_t, tj * h_t)))
        v2i, v2h, v2U = vp(ti, 2), vp(h_t, 2), vp(U_t, 2)
        V0 = 2 * v2h + v2U - 2 * v2i - 1
        rc = m_t + 2 + k_t + 2 * v2i - v2h - v2U
        prec = V0 + 2 * rc + 16
        X_star = hensel_root_2adic(F_t, U_t, h_t, I_t, tz, ts2, prec)
        c8 = compute_c8_closed(ti, h_t, I_t, U_t, F_t, tz, X_star)
        branches = build_2adic_branches(ti, V0, rc, X_star, c8)
        a_c = ti * ti * (F_t + 2 * U_t)
        for rr in range(rc + 3):
            if ti % 2 == 0 and rr > 0:
                continue
            for a1_odd in (1, 3, 5, 7):
                a1 = (1 << rr) * a1_odd
                b_c = -2 * ti * ti * h_t * I_t * U_t * (tz + P_t * a1)
                c_c = ti * ti * (I_t * U_t * tz) ** 2 * F_t + (h_t * I_t * U_t) ** 2 * F_t * a1 * a1
                x = X_star
                vdf = vp(2 * a_c * x + b_c, 2)
                for _ in range(12):
                    fx = a_c * x * x + b_c * x + c_c
                    if fx % (1 << prec) == 0:
                        break
                    dfx = 2 * a_c * x + b_c
                    x = (x - ((fx >> vdf) * pow((dfx >> vdf) % (1 << prec), -1, 1 << prec))) % (1 << prec)
                assert (a_c * x * x + b_c * x + c_c) % (1 << (prec - 4)) == 0
                hits_b = sum(1 for (rem2, mod2) in branches if x % mod2 == rem2)
                assert hits_b == 1, f"Coverage fail on ({ti},{tj}) r={rr}: hits_b={hits_b}"

    # Self-Test 3: Exact progression equivalence vs raw CRT on (7,5) and (2,9) at m=14, k=1
    for (ti, tj, tt, td3, tz, ts5) in ((7, 5, 160, 1, 1, 1), (2, 9, 80, 1, 3, 1)):
        ts2 = -ts5; m_t, k_t = 14, 1
        M_t = 10 * ti + tj; h_t = (M_t * (10 ** m_t)) // tt; s_t = tt + 1; B_t = h_t * s_t
        R_t = 10 ** td3; U_t = tj * R_t; F_t = B_t - U_t
        L_t = lcm(lcm(ti, tj), h_t)
        I_t = gcd(s_t, odd_part_25(L_t // gcd(L_t, tj * h_t)))
        v2i, v2j, v2h, v2U = vp(ti, 2), vp(tj, 2), vp(h_t, 2), vp(U_t, 2)
        v5i, v5j, v5h, v5U = vp(ti, 5), vp(tj, 5), vp(h_t, 5), vp(U_t, 5)
        lam2 = max(2, 2 * v2h - 2 * max(v2i, v2j) - (0 if (v2i == v2j and v2i >= 1) else 1))
        lam5 = 2 * v5h - 2 * max(v5i, v5j)
        e2 = min(v2U + lam2, v2h + m_t + 2)
        e5 = min(v5U + lam5, v5h + m_t + 2)
        mk5 = v5U + lam5 - v5h - m_t - 1
        V0 = 2 * v2h + v2U - 2 * v2i - 1
        rc = m_t + 2 + k_t + 2 * v2i - v2h - v2U
        prec = V0 + 2 * rc + 10
        X_star = hensel_root_2adic(F_t, U_t, h_t, I_t, tz, ts2, prec)
        c8 = compute_c8_closed(ti, h_t, I_t, U_t, F_t, tz, X_star)
        branches = build_2adic_branches(ti, V0, rc, X_star, c8)
        mod5_u, allow_u = allowed_u_5adic(ti, tj, tt, ts5, td3, tz, m_t, k_t, mk5)
        rho1 = Fraction(M_t * s_t, 100 * ti * tt)
        rho3 = Fraction(ti * (R_t - 1), h_t)
        dl = rho1 * rho1 * (1 + rho3 * rho3)
        X_max = int(I_t * Fraction((10 ** (m_t + 2)) * h_t) * dl / (2 * (1 - dl)))
        M2, M5 = 1 << e2, 5 ** e5
        X5_base = I_t * (h_t - ts5 * F_t) * tz
        r2_r = (I_t * (h_t - ts2 * F_t) * tz) % M2
        r5_r = X5_base % M5
        x_raw0 = r2_r + M2 * (((r5_r - r2_r) * pow(M2, -1, M5)) % M5)
        if x_raw0 == 0:
            x_raw0 = M2 * M5
        raw_set = set()
        for X in range(x_raw0, X_max + 1, M2 * M5):
            if X % R_t != 0:
                continue
            u_val = (X - X5_base) // M5
            if (u_val % mod5_u) not in allow_u:
                continue
            if any(X % m2 == r2b for (r2b, m2) in branches):
                raw_set.add(X)
        prog_set = set()
        M5_ext = M5 * mod5_u
        for (rem2, mod2) in branches:
            inv2 = pow(mod2, -1, M5_ext)
            for u_res in allow_u:
                rem5 = (X5_base + M5 * u_res) % M5_ext
                x0 = rem2 + mod2 * (((rem5 - rem2) * inv2) % M5_ext)
                step = mod2 * M5_ext
                if x0 == 0:
                    x0 = step
                for X in range(x0, X_max + 1, step):
                    prog_set.add(X)
        assert raw_set == prog_set, f"Cross-check mismatch on ({ti},{tj})"

    print(
        f"[PASS] Singletons10 self-tests OK (round-trip recovery, 5x Hensel coverage, "
        f"2x raw-CRT cross-check; {time.time() - t_st:.2f}s, ZERO FLOATS).",
        flush=True,
    )


def main() -> int:
    parser = argparse.ArgumentParser(description="Zero-float closure of all 10 mixed-sign singletons (6 <= e3 <= 500)")
    parser.add_argument("--selftest-only", action="store_true", help="Run built-in self-tests only (~0.5s)")
    parser.add_argument("--max-e3", type=int, default=500, help="Upper bound on e3 (default: 500)")
    args = parser.parse_args()

    run_mandatory_selftests()
    if args.selftest_only:
        return 0

    t0 = time.time()
    stats = {p: {"small_checks": 0, "pre_qr": 0, "qr_surv": 0, "hits": 0} for p in SINGLETON_PAIRS}
    sing_set = set(SINGLETON_PAIRS)

    # 1. Pre-stabilization m = 6..13
    for m in range(6, min(14, args.max_e3 + 1)):
        T = 10 ** m
        for (i, j, t, s5, _, is_odd_h) in valid_tuples_m_ge6(m):
            if (i, j) not in sing_set:
                continue
            M = 10 * i + j; h = (M * T) // t; s = t + 1; B = h * s
            L = lcm(lcm(i, j), h); L_over_h = L // h
            I_ex = gcd(s, odd_part_25(L // gcd(L, j * h)))
            h_odd = odd_part_25(M) // gcd(odd_part_25(M), odd_part_25(t))
            v2i, v2j, v2h = vp(i, 2), vp(j, 2), vp(h, 2)
            v5i, v5j, v5h = vp(i, 5), vp(j, 5), vp(h, 5)
            s2 = -s5
            r5 = t if s5 == 1 else (t + 2)
            r2v = t if s2 == 1 else (t + 2)
            lam2 = 0 if is_odd_h else max(2, 2 * v2h - 2 * max(v2i, v2j) - (0 if (v2i == v2j and v2i >= 1) else 1))
            lam5 = 2 * v5h - 2 * max(v5i, v5j)
            use_f6 = (v2h >= max(v2i, v2j) + 2)
            for d3 in range(1, min(3, vp(r5, 5), vp(r2v, 2) if not is_odd_h else 3) + 1):
                if j == 5 and d3 != vp(r5, 5):
                    continue
                if j % 2 == 0 and (not is_odd_h) and lam2 > d3 and d3 != vp(r2v, 2):
                    continue
                R = 10 ** d3; U = j * R; F = B - U
                z_lo = 1 if d3 == 1 else 10 ** (d3 - 1)
                surv_z = [
                    z for z in range(z_lo, R)
                    if gcd(z, 10) == 1 and gcd(z, h_odd) == 1
                    and (not use_f6 or z_allowed_mod4_lock(z, i, j, h_odd, L_over_h, s2))
                ]
                if not surv_z:
                    continue
                rho1_0 = Fraction(M * s, 10 * i * t)
                rho3 = Fraction(i * (R - 1), h)
                k = 1
                while True:
                    P = 10 ** (m + 1 + k)
                    rho1 = rho1_0 / (10 ** k)
                    dl = rho1 * rho1 * (1 + rho3 * rho3)
                    X_max = int(I_ex * Fraction(P * h) * dl / (2 * (1 - dl)))
                    if X_max < R:
                        break
                    e2 = 0 if is_odd_h else min(vp(F, 2) + lam2, v2h + m + 1 + k)
                    e5 = min(vp(F, 5) + lam5, v5h + m + 1 + k)
                    M2, M5 = 1 << e2, 5 ** e5
                    M25 = M2 * M5
                    g_mod = gcd(M25, R)
                    R_r = R // g_mod
                    step = M25 * R_r
                    inv2 = pow(M2, -1, M5) if M5 > 1 else 0
                    inv_m = pow(M25 // g_mod, -1, R_r) if R_r > 1 else 0
                    for z in surv_z:
                        r2_r = (I_ex * (h - s2 * F) * z) % M2 if e2 > 0 else 0
                        r5_r = (I_ex * (h - s5 * F) * z) % M5 if e5 > 0 else 0
                        r25 = r2_r + M2 * (((r5_r - r2_r) * inv2) % M5)
                        if r25 % g_mod != 0:
                            continue
                        t_step = ((-(r25 // g_mod)) * inv_m) % R_r
                        x0 = r25 + M25 * t_step
                        if x0 == 0:
                            x0 = step
                        if x0 <= X_max:
                            c_pre, c_surv, c_hits = sieve_progression_12p(
                                x0, step, X_max, i, j, h, s, F, U, R, P, I_ex, z, m, k
                            )
                            stats[(i, j)]["small_checks"] += c_pre
                            stats[(i, j)]["qr_surv"] += c_surv
                            stats[(i, j)]["hits"] += c_hits
                    k += 1

    # 2. Stabilized m = 14..max_e3
    sing_tuples = []
    for (i, j, t, s5, _, _) in valid_tuples_m_ge6(14):
        if (i, j) not in sing_set:
            continue
        M = 10 * i + j; h14 = (M * (10 ** 14)) // t; s = t + 1
        L14 = lcm(lcm(i, j), h14); L_over_h = L14 // h14
        I_ex = gcd(s, odd_part_25(L14 // gcd(L14, j * h14)))
        h_odd = odd_part_25(M) // gcd(odd_part_25(M), odd_part_25(t))
        s2 = -s5
        r5 = t if s5 == 1 else (t + 2)
        r2v = t if s2 == 1 else (t + 2)
        for d3 in range(1, min(3, vp(r5, 5), vp(r2v, 2)) + 1):
            if j % 2 == 0 and d3 != vp(r2v, 2):
                continue
            if j == 5 and d3 != vp(r5, 5):
                continue
            R = 10 ** d3; z_lo = 1 if d3 == 1 else 10 ** (d3 - 1)
            surv_z = [
                z for z in range(z_lo, R)
                if gcd(z, 10) == 1 and gcd(z, h_odd) == 1
                and z_allowed_mod4_lock(z, i, j, h_odd, L_over_h, s2)
            ]
            if surv_z:
                sing_tuples.append((i, j, t, s5, s2, d3, I_ex, surv_z))
    assert len(sing_tuples) == 10

    for (i, j, t, s5, s2, d3, I_ex, surv_z) in sing_tuples:
        M = 10 * i + j; s = t + 1; R = 10 ** d3; U = j * R
        v2i, v2j, v2U = vp(i, 2), vp(j, 2), vp(U, 2)
        v5i, v5j, v5U = vp(i, 5), vp(j, 5), vp(U, 5)
        rho1_0 = Fraction(M * s, 10 * i * t)

        for m in range(14, args.max_e3 + 1):
            T = 10 ** m; h = (M * T) // t; B = h * s; F = B - U
            v2h = vp(h, 2); v5h = vp(h, 5)
            lam2 = max(2, 2 * v2h - 2 * max(v2i, v2j) - (0 if (v2i == v2j and v2i >= 1) else 1))
            lam5 = 2 * v5h - 2 * max(v5i, v5j)
            mk2 = v2U + lam2 - v2h - m - 1
            mk5 = v5U + lam5 - v5h - m - 1
            k_stable = max(4, mk2 + 2, mk5 + 2)
            V0 = 2 * v2h + v2U - 2 * v2i - 1
            rc1 = m + 3 + 2 * v2i - v2h - v2U
            prec = V0 + 2 * (rc1 + k_stable + 2) + 8
            rho3 = Fraction(i * (R - 1), h)

            for z in surv_z:
                X_star = hensel_root_2adic(F, U, h, I_ex, z, s2, prec)
                c8 = compute_c8_closed(i, h, I_ex, U, F, z, X_star)
                X5_base = I_ex * (h - s5 * F) * z
                k = 1
                while True:
                    P = 10 ** (m + 1 + k)
                    rho1 = rho1_0 / (10 ** k)
                    dl = rho1 * rho1 * (1 + rho3 * rho3)
                    X_max = int(I_ex * Fraction(P * h) * dl / (2 * (1 - dl)))
                    if X_max < R:
                        break
                    rc_use = min(rc1 + (k - 1), rc1 + k_stable)
                    branches = build_2adic_branches(i, V0, rc_use, X_star, c8)
                    e5 = min(v5U + lam5, v5h + m + 1 + k)
                    M5 = 5 ** e5
                    mod5_u, allow_u = allowed_u_5adic(i, j, t, s5, d3, z, m, k, mk5)
                    M5_ext = M5 * mod5_u

                    any_cand_this_k = False
                    for (rem2, mod2) in branches:
                        inv2 = pow(mod2, -1, M5_ext)
                        step = mod2 * M5_ext
                        for u_res in allow_u:
                            rem5 = (X5_base + M5 * u_res) % M5_ext
                            x0 = rem2 + mod2 * (((rem5 - rem2) * inv2) % M5_ext)
                            if x0 == 0:
                                x0 = step
                            if x0 <= X_max:
                                any_cand_this_k = True
                                c_pre, c_surv, c_hits = sieve_progression_12p(
                                    x0, step, X_max, i, j, h, s, F, U, R, P, I_ex, z, m, k
                                )
                                stats[(i, j)]["pre_qr"] += c_pre
                                stats[(i, j)]["qr_surv"] += c_surv
                                stats[(i, j)]["hits"] += c_hits
                    if k >= k_stable and not any_cand_this_k:
                        break
                    k += 1

    dt = time.time() - t0
    tot_small = sum(s["small_checks"] for s in stats.values())
    tot_pre = sum(s["pre_qr"] for s in stats.values())
    tot_surv = sum(s["qr_surv"] for s in stats.values())
    tot_hits = sum(s["hits"] for s in stats.values())
    assert tot_hits == 0

    print(
        f"[PASS] All 10 singletons closed for 6 <= e3 <= {args.max_e3}: "
        f"raw={tot_small:,}, pre_qr={tot_pre:,}, qr_surv={tot_surv:,}, hits=0 ({dt:.2f}s, ZERO FLOATS)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
