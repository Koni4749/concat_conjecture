"""Zero-float closure of base-10 Branch A2 at b1 = 2, m3 = 4 (all m2 >= 2 -> inf).

Covers all three subcases with 100% exact integer / Fraction arithmetic:
  - Case A2 & Case B: 9 surviving (m2, b2, b3) triples (< 0.1s).
  - Case A1, Part 1 (2 <= m2 <= 11): 195 admissible b3, exact quadratic check (< 1s).
  - Case A1, Part 2 (m2 >= 12 -> inf): 315 admissible (b3, c2) pairs (49 with D3 = 1,
    266 with D3 > 1) via the `cover_sieve_m34` C kernel + exact period-10080 prime chains
    and exact discrete logarithms mod q0.

Usage:
  python verify/verify_a2_b1_2_m3_4.py --selftest-only   # Case A2/B + 315 CRT invariants + C kernel (~1s)
  python verify/verify_a2_b1_2_m3_4.py --workers 6       # Full closure across all m2 >= 2 (~16 min)
"""
import argparse
import ctypes
import json
import math
import os
import sys
import time
from fractions import Fraction
from multiprocessing import Pool, cpu_count
from pathlib import Path

VERIFY_DIR = Path(__file__).resolve().parent
KERNELS_DIR = VERIFY_DIR / "kernels"

if str(KERNELS_DIR) not in sys.path:
    sys.path.insert(0, str(KERNELS_DIR))
from build_kernels import build_all, lib_ext  # noqa: E402

LIB_PATH = str(KERNELS_DIR / f"cover_sieve_m34{lib_ext()}")
CKPT_PATH = str(VERIFY_DIR / "a2_b1_2_m3_4_checkpoint.json")

W2_MAX = {
    5: Fraction(11008, 10000),
    7: Fraction(13015, 10000),
    9: Fraction(2515, 1764),
    11: Fraction(275, 196),
    13: Fraction(43, 36),
}


def ensure_compiled():
    if not os.path.isfile(LIB_PATH):
        build_all()


def vp(n: int, p: int) -> int:
    c = 0
    while n > 0 and n % p == 0:
        n //= p
        c += 1
    return c


def _is_prime_64(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _pollard_rho(n: int) -> int:
    if (n & 1) == 0:
        return 2
    if n % 3 == 0:
        return 3
    c = 1
    while True:
        x = 2
        y = 2
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if d != n:
            return d
        c += 1


def factor_int(n: int) -> dict[int, int]:
    res: dict[int, int] = {}
    if n <= 1:
        return res
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97):
        if n % p == 0:
            c = 0
            while n % p == 0:
                n //= p
                c += 1
            res[p] = c
    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if _is_prime_64(m):
            res[m] = res.get(m, 0) + 1
        else:
            d = _pollard_rho(m)
            stack.append(d)
            stack.append(m // d)
    return res


def bounded_divisors_from_fac(fac_items, lo: int, hi: int):
    if lo > hi:
        return []
    n = len(fac_items)
    suf = [1] * (n + 1)
    for i in range(n - 1, -1, -1):
        p, e = fac_items[i]
        suf[i] = suf[i + 1] * (p ** e)
    out = []

    def dfs(idx, cur):
        if cur > hi or cur * suf[idx] < lo:
            return
        if idx == n:
            if cur >= lo:
                out.append(cur)
            return
        p, e = fac_items[idx]
        v = cur
        for _ in range(e + 1):
            if v > hi:
                break
            dfs(idx + 1, v)
            v *= p

    dfs(0, 1)
    return out


def run_case_a2_and_b():
    """Exact closure of all 9 surviving (m2, b2, b3) triples in Case A2 and Case B."""
    cases = [
        ("B", 4, 1024, 8704),
        ("B", 5, 14336, 9216),
        ("B", 5, 18432, 9216),
        ("A2", 2, 16, 8768),
        ("A2", 2, 16, 9280),
        ("A2", 2, 16, 9536),
        ("A2", 2, 16, 9792),
        ("A2", 4, 1472, 9472),
        ("A2", 5, 18496, 9472),
    ]
    surv = []
    for kind, m2, b2, b3 in cases:
        B = 2 * (10 ** (m2 + 4)) + b2 * 10000 + b3
        L = math.lcm(2, b2, b3)
        t1, t2, t3 = 2 * (10 ** (m2 + 4)), b2 * 100000, b3
        Delta = t1 * t1 + t2 * t2 + t3 * t3 - B * B
        if Delta <= 0:
            continue
        facD = factor_int(Delta)
        if any(p % 4 == 3 and e % 2 == 1 for p, e in facD.items()):
            continue
        bad14 = False
        for p in set(factor_int(b2)) | set(factor_int(b3)):
            if p % 4 == 3:
                vs = sorted([0, vp(b2, p), vp(b3, p)])
                if vs[2] > 0 and ((vs[2] == vs[1] and vs[1] > vs[0]) or (vs[2] > vs[1] and vp(B, p) < vs[2])):
                    bad14 = True
                    break
        if bad14:
            continue
        L1, L2, L3 = L // 2, L // b2, L // b3
        qa = (B * L2) ** 2 - (L * 100000) ** 2
        lo_a2, hi_a2 = 10 ** (m2 - 2), 10 ** (m2 - 1) - 1
        for a1 in (5, 7, 9, 11, 13):
            wn, wd = W2_MAX[a1].numerator, W2_MAX[a1].denominator
            a3_hi = math.isqrt((b3 * b3 * wn) // wd)
            for a3 in range(10000, a3_hi + 1):
                if math.gcd(a3, b3) != 1:
                    continue
                S0 = a1 * (10 ** (m2 + 4)) + a3
                qb_half = (L * 100000) * (L * S0)
                qc = (B * B) * ((L1 * a1) ** 2 + (L3 * a3) ** 2) - (L * S0) ** 2
                disc4 = qb_half * qb_half - qa * qc
                if disc4 < 0:
                    continue
                r = math.isqrt(disc4)
                if r * r != disc4:
                    continue
                for num in (qb_half + r, qb_half - r):
                    if num > 0 and num % qa == 0:
                        a2 = num // qa
                        if lo_a2 <= a2 <= hi_a2 and math.gcd(a2, b2) == 1:
                            surv.append((kind, m2, b2, b3, a1, a2, a3))
    assert len(surv) == 0, f"Unexpected Case A2/B survivors: {surv}"
    return len(cases)


_EXTRA_CHAIN = None


def _build_extra_chain():
    global _EXTRA_CHAIN
    if _EXTRA_CHAIN is not None:
        return _EXTRA_CHAIN
    stages = [
        (240, [(17, 16), (5882353, 16), (99990001, 24)]),
        (720, [(19, 18), (52579, 18), (333667, 9), (3169, 72), (181, 180), (8929, 144), (29611, 90), (999999000001, 36)]),
        (1440, [(353, 32), (449, 32), (641, 32), (1409, 32), (69857, 32), (97, 96), (1676321, 40), (5964848081, 40)]),
        (10080, [(239, 7), (4649, 7), (909091, 14), (43, 21), (1933, 21), (29, 28), (281, 28), (121499449, 28),
                 (127, 42), (2689, 42), (459691, 42), (71, 35), (123551, 35), (211, 30)]),
    ]
    standalone = [
        (22, [(23, 22), (4093, 22), (8779, 22), (21649, 11), (513239, 11), (11, 2)]),
        (26, [(53, 13), (79, 13), (265371653, 13), (859, 26), (1058313049, 26), (11, 2)]),
        (34, [(103, 34), (4013, 34), (2071723, 17), (11, 2)]),
    ]
    for L, plist in stages + standalone:
        for p, op in plist:
            assert L % op == 0 and _is_prime_64(p) and pow(10, op, p) == 1
    _EXTRA_CHAIN = (stages, standalone)
    return _EXTRA_CHAIN


def compute_q_progression(b3: int, c2: int, c2_odd: int, D3: int, M2: int, M5: int):
    f = M2 - 3
    pow2 = 1 << M2
    pow5 = 5 ** M5
    U = 10000 * c2
    if f == 0:
        mod_pin = 8
        rhs = (4 - pow5 * D3) % mod_pin
    elif f == 1:
        mod_pin = 32
        rhs = (16 - pow5 * D3) % mod_pin
    else:
        mod_pin = 32
        rhs = (-pow5 * D3) % mod_pin
    b2star_pin = (rhs * pow(625, -1, mod_pin)) % mod_pin
    q0_pin = (c2_odd * D3 * pow(b2star_pin, -1, mod_pin)) % mod_pin
    mod_25 = pow2 * pow5 * mod_pin
    rem_25 = (pow2 * pow5 * q0_pin) % mod_25
    step = mod_25 * D3
    if D3 == 1:
        r0 = rem_25
    else:
        rem_D3 = (-U) % D3
        r0 = rem_25 + mod_25 * (((rem_D3 - rem_25) * pow(mod_25, -1, D3)) % D3)
    return r0, step, mod_pin, q0_pin


def run_part1(b3_list):
    t0 = time.time()
    tested_triples = 0
    quad_triples = 0
    surv = []
    for b3 in b3_list:
        M2 = vp(b3, 2)
        f_req = M2 - 3
        fac_b3 = factor_int(b3)
        for m2 in range(2, 12):
            if f_req >= m2 + 1:
                continue
            lo_b2 = 10 ** (m2 - 1)
            hi_b2 = 2 * (10 ** (m2 - 1)) - 1
            E_val = 2 * (10 ** (m2 + 4)) + b3
            fac_E = factor_int(E_val)
            fac_L = dict(fac_b3)
            for p, e in fac_E.items():
                if e > fac_L.get(p, 0):
                    fac_L[p] = e
            if fac_L.get(2, 0) < f_req:
                continue
            pow2f = 1 << f_req
            odd_fac = [(p, e) for p, e in sorted(fac_L.items()) if p not in (2, 5)]
            lo_odd = (lo_b2 + pow2f - 1) // pow2f
            hi_odd = hi_b2 // pow2f
            for b2_odd in bounded_divisors_from_fac(odd_fac, lo_odd, hi_odd):
                b2 = b2_odd * pow2f
                tested_triples += 1
                B = 2 * (10 ** (m2 + 4)) + b2 * 10000 + b3
                if vp(B, 2) != M2:
                    continue
                if (2 * b2 + (2 + b2) * b3) % 9 in (3, 6):
                    continue
                fac_b2 = factor_int(b2)
                bad14 = False
                for p in set(fac_b2) | set(fac_b3):
                    if p % 4 == 3:
                        vs = sorted([0, fac_b2.get(p, 0), fac_b3.get(p, 0)])
                        if vs[2] > 0 and ((vs[2] == vs[1] and vs[1] > vs[0]) or (vs[2] > vs[1] and vp(B, p) < vs[2])):
                            bad14 = True
                            break
                if bad14:
                    continue
                t1, t2, t3 = 2 * (10 ** (m2 + 4)), b2 * 100000, b3
                Delta = t1 * t1 + t2 * t2 + t3 * t3 - B * B
                if Delta <= 0:
                    continue
                oddD = Delta >> ((Delta & -Delta).bit_length() - 1)
                if (oddD & 3) == 3:
                    continue
                quad_triples += 1
                L = math.lcm(2, b2, b3)
                L1, L2, L3 = L // 2, L // b2, L // b3
                qa = (B * L2) ** 2 - (L * 100000) ** 2
                lo_a2, hi_a2 = 10 ** (m2 - 2), 10 ** (m2 - 1) - 1
                for a1 in (5, 7, 9, 11, 13):
                    wn, wd = W2_MAX[a1].numerator, W2_MAX[a1].denominator
                    a3_hi = math.isqrt((b3 * b3 * wn) // wd)
                    for a3 in range(10000, a3_hi + 1):
                        if math.gcd(a3, b3) != 1:
                            continue
                        S0 = a1 * (10 ** (m2 + 4)) + a3
                        qb_half = (L * 100000) * (L * S0)
                        qc = (B * B) * ((L1 * a1) ** 2 + (L3 * a3) ** 2) - (L * S0) ** 2
                        disc4 = qb_half * qb_half - qa * qc
                        if disc4 < 0:
                            continue
                        r = math.isqrt(disc4)
                        if r * r != disc4:
                            continue
                        for num in (qb_half + r, qb_half - r):
                            if num > 0 and num % qa == 0:
                                a2 = num // qa
                                if lo_a2 <= a2 <= hi_a2 and math.gcd(a2, b2) == 1:
                                    surv.append((m2, b2, b3, a1, a2, a3))
    return tested_triples, quad_triples, surv, time.time() - t0


def _worker_init():
    global _LIB, _OUT_Q, _OUT_A3, _OUT_LO, _OUT_HI
    _build_extra_chain()
    _LIB = ctypes.CDLL(LIB_PATH)
    _LIB.init_tables.argtypes = []
    _LIB.init_tables.restype = ctypes.c_int
    assert _LIB.init_tables() > 0
    _LIB.sieve_q_range_m34.argtypes = [
        ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64,
        ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint64, ctypes.c_uint64,
        ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64,
        ctypes.POINTER(ctypes.c_uint32), ctypes.c_int,
        ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint32),
        ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
        ctypes.c_int,
        ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
    ]
    _LIB.sieve_q_range_m34.restype = ctypes.c_int
    _OUT_Q = (ctypes.c_uint64 * 500000)()
    _OUT_A3 = (ctypes.c_uint32 * 500000)()
    _OUT_LO = (ctypes.c_uint64 * 500000)()
    _OUT_HI = (ctypes.c_uint64 * 500000)()


def kill_survivor_exact(b1: int, b3: int, c2: int, a1: int, q: int, a3: int, mlo: int, mhi: int, M2: int, M5: int) -> bool:
    U = 10000 * c2
    S0 = 100000 * c2
    T = q + U
    D = S0 * S0 - T * T
    K = a1 * a1 * b3 * b3 + b1 * b1 * a3 * a3
    DK = D * K
    qb = q * b1 * b3
    qb2 = qb * qb
    C_c = qb2 * a3 * a3 + b3 * b3 * DK

    if C_c != 0:
        v2c = (C_c & -C_c).bit_length() - 1
        if v2c < 16:
            if (v2c & 1) == 1:
                return True
            if v2c <= 12 and (((C_c >> v2c) & 7) != 1):
                return True
            if v2c == 14 and (((C_c >> 14) & 3) != 1):
                return True
        v5c = vp(C_c, 5)
        if v5c < 16:
            if (v5c & 1) == 1 or ((C_c // (5 ** v5c)) % 5 not in (1, 4)):
                return True

    allowed_120 = mlo | (mhi << 60)
    A_c = qb2 * a1 * a1 + b1 * b1 * DK
    B_c = 2 * qb2 * a1 * a3 + 2 * b1 * b3 * DK

    dlog_constraints = []
    q0 = q // ((1 << M2) * (5 ** M5))
    if q0 > 1:
        for p in sorted(factor_int(q0)):
            if p <= 5:
                continue
            target = ((-b3) * pow(b1, -1, p)) % p
            ord_p = p - 1
            for qf in factor_int(p - 1):
                while ord_p % qf == 0 and pow(10, ord_p // qf, p) == 1:
                    ord_p //= qf
            if pow(target, ord_p, p) != 1:
                return True
            if ord_p <= 100000:
                cur = 1
                r_hit = -1
                for step_i in range(ord_p):
                    if cur == target:
                        r_hit = step_i
                        break
                    cur = (cur * 10) % p
                if r_hit == -1:
                    return True
                dlog_constraints.append((r_hit, ord_p))
                g = math.gcd(ord_p, 120)
                r_g = r_hit % g
                new_mask = 0
                for x in range(r_g, 120, g):
                    if (allowed_120 >> x) & 1:
                        new_mask |= (1 << x)
                allowed_120 = new_mask
                if allowed_120 == 0:
                    return True

    stages, standalone = _build_extra_chain()
    active = {x for x in range(120) if (allowed_120 >> x) & 1}
    cur_L = 120
    for next_L, plist in stages:
        mult = next_L // cur_L
        new_active = set()
        for r in active:
            for k in range(mult):
                cand = r + k * cur_L
                if all((cand - r_hit) % math.gcd(ord_p, next_L) == 0 for r_hit, ord_p in dlog_constraints):
                    new_active.add(cand)
        active = new_active
        cur_L = next_L
        if not active:
            return True
        for p, op in plist:
            Ap, Bp, Cp = A_c % p, B_c % p, C_c % p
            exp = (p - 1) >> 1
            dead = set()
            for r in {x % op for x in active}:
                t10 = pow(10, r, p)
                val = (Ap * t10 * t10 + Bp * t10 + Cp) % p
                if val != 0 and pow(val, exp, p) == p - 1:
                    dead.add(r)
            if dead:
                active = {x for x in active if (x % op) not in dead}
                if not active:
                    return True

    for M_st, plist in standalone:
        g_cur = math.gcd(cur_L, M_st)
        allowed_g = {x % g_cur for x in active}
        st_act = {x for x in range(M_st) if (x % g_cur) in allowed_g}
        for p, op in plist:
            Ap, Bp, Cp = A_c % p, B_c % p, C_c % p
            exp = (p - 1) >> 1
            dead = set()
            for r in {x % op for x in st_act}:
                t10 = pow(10, r, p)
                val = (Ap * t10 * t10 + Bp * t10 + Cp) % p
                if val != 0 and pow(val, exp, p) == p - 1:
                    dead.add(r)
            if dead:
                st_act = {x for x in st_act if (x % op) not in dead}
                if not st_act:
                    return True
    return False


def worker_pair(pair_args):
    t0 = time.time()
    b3, c2, c2_odd, D3, M2, M5 = pair_args
    b1 = 2
    pow2 = 1 << M2
    pow5 = 5 ** M5
    U = 10000 * c2
    r0, step, _, _ = compute_q_progression(b3, c2, c2_odd, D3, M2, M5)
    q_hi = 20 * U + 1

    pair_qs = 0
    pair_tuples = 0
    pair_dll_surv = 0
    pair_real_surv = []

    for a1 in (5, 7, 9, 11, 13):
        wn, wd = W2_MAX[a1].numerator, W2_MAX[a1].denominator
        a3_hi = math.isqrt((b3 * b3 * wn) // wd)
        if a3_hi < 10000:
            continue
        a3_list = [a3 for a3 in range(10000, a3_hi + 1) if math.gcd(a3, b3) == 1]
        if not a3_list:
            continue
        q_lo = max(1, a1 * U)
        if q_lo > q_hi:
            continue
        start_q = q_lo + ((r0 - q_lo) % step)
        if start_q > q_hi:
            continue

        a3_arr = (ctypes.c_uint32 * len(a3_list))(*a3_list)
        qs_p = ctypes.c_uint64(0)
        tup_p = ctypes.c_uint64(0)
        ns = _LIB.sieve_q_range_m34(
            b1, b3, c2, a1, M2, M5, pow2, pow5,
            start_q, q_hi, step,
            a3_arr, len(a3_list),
            _OUT_Q, _OUT_A3, _OUT_LO, _OUT_HI, 500000,
            ctypes.byref(qs_p), ctypes.byref(tup_p),
        )
        assert ns <= 500000
        pair_qs += qs_p.value
        pair_tuples += tup_p.value
        pair_dll_surv += ns
        for idx in range(ns):
            q_val = int(_OUT_Q[idx])
            a3_val = int(_OUT_A3[idx])
            mlo = int(_OUT_LO[idx])
            mhi = int(_OUT_HI[idx])
            if not kill_survivor_exact(b1, b3, c2, a1, q_val, a3_val, mlo, mhi, M2, M5):
                pair_real_surv.append((b3, c2, a1, q_val, a3_val, mlo, mhi))

    return b3, c2, pair_qs, pair_tuples, pair_dll_surv, pair_real_surv, time.time() - t0


def build_all_315_pairs():
    b3_list = [b3 for b3 in range(8376, 10000) if b3 % 8 == 0 and b3 % 25 != 0]
    assert len(b3_list) == 195
    pairs = []
    for b3 in b3_list:
        M2 = vp(b3, 2)
        M5 = vp(b3, 5)
        f = M2 - 3
        b3_rest = b3 // ((1 << M2) * (5 ** M5))
        fac_rest = factor_int(b3_rest)
        p1_list = [p ** e for p, e in sorted(fac_rest.items()) if p % 4 == 1 and p >= 13]
        c2_odds = [1]
        for pe in p1_list:
            c2_odds = c2_odds + [x * pe for x in c2_odds]
        for c2_odd in c2_odds:
            c2 = (1 << f) * c2_odd
            D3 = b3_rest // c2_odd
            pairs.append((b3, c2, c2_odd, D3, M2, M5))
    assert len(pairs) == 315
    return b3_list, pairs


def run_selftest():
    t0 = time.time()
    n_a2b = run_case_a2_and_b()
    ensure_compiled()
    _worker_init()
    b3_list, pairs = build_all_315_pairs()

    for (b3, c2, c2_odd, D3, M2, M5) in pairs:
        r0, step, mod_pin, q0_pin = compute_q_progression(b3, c2, c2_odd, D3, M2, M5)
        pow2, pow5 = 1 << M2, 5 ** M5
        U = 10000 * c2
        assert r0 % pow2 == 0 and (r0 // pow2) % 2 == 1
        assert r0 % pow5 == 0
        assert (r0 // (pow2 * pow5)) % mod_pin == q0_pin
        assert (r0 + U) % D3 == 0
        assert math.gcd(r0 // (pow2 * pow5), D3) == 1

    d3_gt1_pairs = [p for p in pairs if p[3] > 1 and 5000 <= (110000 * p[1]) // ((1 << p[4]) * (5 ** p[5]) * (8 if p[4] == 3 else 32) * p[3]) <= 40000]
    test_p = d3_gt1_pairs[0]
    b3, c2, pqs, ptup, pdll, preal, dt = worker_pair(test_p)
    assert pqs > 0 and ptup > 0 and len(preal) == 0

    print(
        f"[PASS] Branch A2 b1=2, m3=4 self-test OK (Case A2/B {n_a2b}/9 closed, "
        f"315/315 CRT progressions verified, sample D3>1 pair (b3={b3}, c2={c2}): "
        f"tup={ptup:,}, dll_surv={pdll}, real=0; {time.time() - t0:.2f}s, ZERO FLOATS).",
        flush=True,
    )


def main() -> int:
    parser = argparse.ArgumentParser(description="Branch A2 b1=2, m3=4 zero-float closure (all m2 >= 2)")
    parser.add_argument("--workers", type=int, default=min(6, cpu_count() or 4))
    parser.add_argument("--selftest-only", action="store_true")
    parser.add_argument("--fresh", action="store_true")
    args = parser.parse_args()

    if args.selftest_only:
        run_selftest()
        return 0

    t_all = time.time()
    n_a2b = run_case_a2_and_b()
    ensure_compiled()
    _build_extra_chain()
    b3_list, pairs = build_all_315_pairs()

    p1_tested, p1_quad, p1_surv, p1_dt = run_part1(b3_list)
    print(f"[Case A1 Part 1 (2 <= m2 <= 11)] b2_tested={p1_tested}, quad={p1_quad}, surv={len(p1_surv)} ({p1_dt:.2f}s)", flush=True)
    assert len(p1_surv) == 0

    pairs.sort(key=lambda p: -(110000 * p[1]) // ((1 << p[4]) * (5 ** p[5]) * (8 if p[4] == 3 else 32) * p[3]))
    ckpt = {"done": {}, "real_surv": []}
    if not args.fresh and os.path.exists(CKPT_PATH):
        with open(CKPT_PATH, "r", encoding="utf-8") as f:
            ckpt = json.load(f)

    done = ckpt["done"]
    real_surv = list(ckpt["real_surv"])
    todo = [p for p in pairs if f"{p[0]}_{p[1]}" not in done]
    print(f"[Case A1 Part 2 (m2 >= 12 -> inf)] total=315, remaining={len(todo)}, workers={args.workers}", flush=True)

    completed_since_flush = 0
    if todo:
        with Pool(args.workers, initializer=_worker_init) as pool:
            for b3, c2, pqs, ptup, pdll, preal, dt in pool.imap_unordered(worker_pair, todo):
                done[f"{b3}_{c2}"] = [pqs, ptup, pdll]
                real_surv.extend(preal)
                completed_since_flush += 1
                if completed_since_flush >= 10 or len(done) == 315 or preal:
                    tmp = CKPT_PATH + ".tmp"
                    with open(tmp, "w", encoding="utf-8") as f:
                        json.dump({"done": done, "real_surv": real_surv}, f)
                    os.replace(tmp, CKPT_PATH)
                    completed_since_flush = 0
                if len(done) % 25 == 0 or len(done) == 315 or preal:
                    print(f"  done={len(done)}/315 (b3={b3}, c2={c2}, tup={ptup:,}, real={len(preal)}, {dt:.2f}s)", flush=True)

    assert len(real_surv) == 0
    tot_tuples = sum(v[1] for v in done.values())
    print(
        f"[PASS] Branch A2 b1=2, m3=4 fully closed (Case A2/B={n_a2b}/9, Part 1=0, "
        f"Part 2=315/315 pairs, tuples={tot_tuples:,}, real_surv=0, {time.time() - t_all:.2f}s, ZERO FLOATS)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
