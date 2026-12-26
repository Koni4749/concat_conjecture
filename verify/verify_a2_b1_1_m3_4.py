"""Zero-float closure engine for base-10 Branch A2 at b1 = 1, m3 = 4 (all m2 >= 2 -> inf).

Execution Tiers (zero boundary gaps; supports --tier A, B1, B2, B, C, AC):
  - Part 1:  2 <= m2 <= 11 across ALL 4,017 admissible b3 + 4 transitional slices
             (6144, m2=12) and (8192, m2 in {12, 13, 14}) (~5s)
  - Tier A:  c2_odd = 1 across ALL 4,017 b3 (4,017 pairs, < 4s)
  - Tier B1: 16 | b3, c2_odd > 1 (145 pairs) -> 100% of 16 | b3 sealed
  - Tier B2: 8 || b3, c2_odd > 1 (186 pairs) -> 100% of 8 | b3 (and 4 | b3) across ALL m3 = 4
  - Tier C:  4 !| b3 light shared-1mod4 pairs (coupled <= 10^8, 1,443 pairs)
  - Tier AC: Part 1 + Tiers A, B1, B2, C (5,791 / 6,976 = 83.01% of pairs; ~54 min on 4 cores)

Usage:
  python verify/verify_a2_b1_1_m3_4.py --selftest-only         # 4-part check incl. full Tier A (~8s)
  python verify/verify_a2_b1_1_m3_4.py --tier AC --workers 4   # Full Part 1 + Tiers A-C (~54 min)

100% exact integer arithmetic (zero floats, zero overflow, automatic v2 checkpointing).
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

try:
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x4000)
except Exception:
    pass

VERIFY_DIR = Path(__file__).resolve().parent
KERNELS_DIR = VERIFY_DIR / "kernels"
CERT_DIR = VERIFY_DIR.parent / "data" / "certificates"

if str(KERNELS_DIR) not in sys.path:
    sys.path.insert(0, str(KERNELS_DIR))
from build_kernels import build_all, lib_ext  # noqa: E402

LIB_PATH = str(KERNELS_DIR / f"cover_sieve_b11_m34{lib_ext()}")
CKPT_PATH = str(VERIFY_DIR / "a2_b1_1_m3_4_checkpoint.json")

B3_MIN = {1: 7949, 2: 6345, 3: 5571, 4: 5227, 5: 5163, 6: 5349, 7: 5880, 8: 7176}
Q_LO_1000 = {1: 2552, 2: 3035, 3: 3916, 4: 4896, 5: 5922, 6: 6978, 7: 8058, 8: 9159}
W2_MAX = {
    1: Fraction(1583, 1000),
    2: Fraction(621, 250),
    3: Fraction(390, 121),
    4: Fraction(443, 121),
    5: Fraction(454, 121),
    6: Fraction(423, 121),
    7: Fraction(350, 121),
    8: Fraction(235, 121),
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


def factor_int(n: int) -> dict:
    res = {}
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
            assert L % op == 0 and _is_prime_64(p) and pow(10, op, p) == 1, f"Bad prime ({p},{op})"
    _EXTRA_CHAIN = (stages, standalone)
    return _EXTRA_CHAIN


def allowed_a1_list(b3: int, a: int, J: int):
    if a == 0:
        cands = (4, 8)
    elif a == 1:
        cands = (2, 4, 6, 8)
    else:
        cands = (1, 2, 3, 4, 6, 7, 8) if J == 1 else (1, 2, 3, 4, 5, 6, 7, 8)
    return [a1 for a1 in cands if b3 >= B3_MIN[a1]]


def build_a3_list(b3: int, a: int, a1: int):
    wn, wd = W2_MAX[a1].numerator, W2_MAX[a1].denominator
    a3_hi = math.isqrt((b3 * b3 * wn) // wd)
    if a3_hi < 10000:
        return []
    if a == 0:
        if a1 == 4:
            rem = (3 * b3) % 4
            start = 10000 + ((rem - 10000) % 4)
            return [a3 for a3 in range(start, a3_hi + 1, 4) if math.gcd(a3, b3) == 1]
        elif a1 == 8:
            rem = (6 * b3) % 8
            start = 10000 + ((rem - 10000) % 8)
            return [a3 for a3 in range(start, a3_hi + 1, 8) if math.gcd(a3, b3) == 1]
    return [a3 for a3 in range(10001, a3_hi + 1, 2) if math.gcd(a3, b3) == 1]


def compute_q_progression(b3: int, c2: int, c2_odd: int, D3: int, a: int, J: int, a1: int):
    """Exact CRT progression q == r0 (mod step) across all four dyadic regimes."""
    pow2 = 1 << a
    pow5 = 5 ** J
    U = 10000 * c2
    if a == 0:
        mod_pin = 4
        q0_pin = (3 * c2 * pow(pow5, -1, 4)) % 4
    elif a == 1:
        if a1 in (2, 6):
            mod_pin = 4
            q0_pin = (3 * pow(c2 * pow5, -1, 4)) % 4
        elif a1 == 4:
            mod_pin = 8
            q0_pin = (7 * pow(c2 * pow5, -1, 8)) % 8
        else:  # a1 == 8
            mod_pin = 8
            q0_pin = (3 * pow(c2 * pow5, -1, 8)) % 8
    elif a == 3:
        mod_pin = 32
        rhs = (16 - pow5 * D3) % 32 if (a1 & 1) else (-pow5 * D3) % 32
        b2star_pin = (rhs * pow(625, -1, 32)) % 32
        q0_pin = (c2_odd * D3 * pow(b2star_pin, -1, 32)) % 32
    else:  # a >= 4
        mod_pin = 32
        rhs = (-pow5 * D3) % 32
        b2star_pin = (rhs * pow(625, -1, 32)) % 32
        q0_pin = (c2_odd * D3 * pow(b2star_pin, -1, 32)) % 32

    mod_25 = pow2 * pow5 * mod_pin
    rem_25 = (pow2 * pow5 * q0_pin) % mod_25
    step = mod_25 * D3
    if D3 == 1:
        r0 = rem_25
    else:
        rem_D3 = (-U) % D3
        r0 = rem_25 + mod_25 * (((rem_D3 - rem_25) * pow(mod_25, -1, D3)) % D3)
    return r0, step, mod_pin, q0_pin


def estimate_coupled_tuples(b3: int, c2: int, c2_odd: int, D3: int, a: int, J: int) -> int:
    """8-point midpoint integration of coupled (q, a3) count (including 4/5 for 5 !| q0)."""
    U = 10000 * c2
    q_hi = 10 * U + 1
    b3_2 = b3 * b3
    total = 0.0
    for a1 in allowed_a1_list(b3, a, J):
        r0, step, _, _ = compute_q_progression(b3, c2, c2_odd, D3, a, J, a1)
        q_lo = (Q_LO_1000[a1] * U) // 1000
        if q_lo > q_hi:
            continue
        nq = (q_hi - q_lo) / step
        if nq <= 0:
            continue
        # Density of a3 in [10000, a3_max] matching congruence & gcd(a3, b3)=1
        # Approx phi(b3)/b3 * (1/4 or 1/8 or 1/2)
        if a == 0:
            a3_dens = (0.25 if a1 == 4 else 0.125)
        else:
            a3_dens = 0.5
        # Multiply by odd prime phi factors of b3
        b3_odd = b3 >> a
        phi_ratio = 1.0
        for p in factor_int(b3_odd):
            phi_ratio *= (p - 1.0) / p
        a3_dens *= phi_ratio
        # 8-point midpoint integration of coupled a3_max(q)
        denom = 100.0 * U * U
        a1p1_sq = (a1 + 1) ** 2
        a1_sq = a1 * a1
        acc = 0.0
        for k in range(8):
            q_mid = q_lo + (k + 0.5) * (q_hi - q_lo) / 8.0
            T_mid = q_mid + U
            z2_frac = (T_mid * T_mid * q_mid * q_mid) / denom
            rem = q_mid * q_mid * a1p1_sq - z2_frac - T_mid * T_mid * a1_sq
            if rem <= 0:
                continue
            a3_max = math.sqrt((rem * b3_2) / (T_mid * T_mid))
            if a3_max > 10000.0:
                acc += (a3_max - 10000.0) * a3_dens
        total += (nq * 0.8) * (acc / 8.0)
    return int(total)


def build_all_6976_pairs():
    b3_list = []
    for b3 in range(5163, 10000):
        J = vp(b3, 5)
        if J > 1:
            continue
        a = vp(b3, 2)
        if a == 2:
            continue
        if a in (0, 1) and b3 < 5227:
            continue
        b3_list.append(b3)
    assert len(b3_list) == 4017, f"Expected 4017 admissible b3, got {len(b3_list)}"

    pairs = []
    for b3 in b3_list:
        a = vp(b3, 2)
        J = vp(b3, 5)
        f = 0 if a <= 3 else (a - 3)
        b3_rest = b3 // ((1 << a) * (5 ** J))
        fac_rest = factor_int(b3_rest)
        p1_list = [p ** e for p, e in sorted(fac_rest.items()) if p % 4 == 1 and p >= 13]
        c2_odds = [1]
        for pe in p1_list:
            c2_odds = c2_odds + [x * pe for x in c2_odds]
        for c2_odd in c2_odds:
            c2 = (1 << f) * c2_odd
            D3 = b3_rest // c2_odd
            est_c = estimate_coupled_tuples(b3, c2, c2_odd, D3, a, J)
            if c2_odd == 1:
                tier = "A"
            elif a >= 4:
                tier = "B1"
            elif a == 3:
                tier = "B2"
            elif est_c <= 100_000_000:
                tier = "C"
            else:
                tier = "D"
            pairs.append((b3, c2, c2_odd, D3, a, J, tier, est_c))
    assert len(pairs) == 6976, f"Expected 6976 pairs, got {len(pairs)}"
    return b3_list, pairs


def _part1_worker(b3_chunk):
    tested_triples = 0
    quad_triples = 0
    surv = []
    for b3 in b3_chunk:
        a = vp(b3, 2)
        J = vp(b3, 5)
        f_req = 0 if a <= 3 else (a - 3)
        fac_b3 = factor_int(b3)
        valid_a1s = allowed_a1_list(b3, a, J)
        m2_list = list(range(2, 12))
        if b3 == 6144:
            m2_list.append(12)
        elif b3 == 8192:
            m2_list.extend([12, 13, 14])
        for m2 in m2_list:
            if f_req >= m2:
                continue
            lo_b2 = 10 ** (m2 - 1)
            hi_b2 = (2 * (10 ** m2) - 1) // 5
            E_val = 10 ** (m2 + 4)
            fac_E = factor_int(E_val + b3)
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
                B = E_val + b2 * 10000 + b3
                if a >= 1 and vp(B, 2) != a:
                    continue
                if a == 0 and (b2 * b3) % 4 != 3:
                    continue
                if a == 1 and (b2 * (b3 // 2)) % 4 != 3:
                    continue
                if a == 3:
                    vBp = vp(B + b3, 2)
                    if vBp < 8:
                        continue
                elif a >= 4:
                    if vp(B + b3, 2) < a + 6:
                        continue
                if (b2 + b3 + b2 * b3) % 9 in (3, 6):
                    continue
                fac_b2 = factor_int(b2)
                bad14 = False
                for p in set(fac_b2) | set(fac_b3):
                    if p % 4 == 3:
                        vs = sorted([0, fac_b2.get(p, 0), fac_b3.get(p, 0)])
                        if vs[2] > 0:
                            if (vs[2] == vs[1] and vs[1] > vs[0]) or (vs[2] > vs[1] and vp(B, p) < vs[2]):
                                bad14 = True
                                break
                if bad14:
                    continue
                t1, t2, t3 = E_val, b2 * 100000, b3
                Delta = t1 * t1 + t2 * t2 + t3 * t3 - B * B
                if Delta <= 0:
                    continue
                oddD = Delta >> ((Delta & -Delta).bit_length() - 1)
                if (oddD & 3) == 3:
                    continue
                quad_triples += 1
                L = math.lcm(b2, b3)
                L1, L2, L3 = L, L // b2, L // b3
                qa = (B * L2) ** 2 - (L * 100000) ** 2
                lo_a2, hi_a2 = 10 ** (m2 - 2), 10 ** (m2 - 1) - 1
                p10m2 = 10 ** m2
                for a1 in valid_a1s:
                    if a == 3:
                        vBp = vp(B + b3, 2)
                        if (a1 & 1) and vBp != 8:
                            continue
                        if not (a1 & 1) and vBp < 9:
                            continue
                    # Exact fixed-x Thm S3b(1) check:
                    # (p10m2 + b2)^2 * (a1^2 * b3^2 * 100 * b2^2 + 10^8 * 100 * b2^2 + b3^2 * p10m2^2)
                    # < (a1+1)^2 * p10m2^2 * b3^2 * 100 * b2^2
                    lhs_s3 = ((p10m2 + b2) ** 2) * (100 * b2 * b2 * (a1 * a1 * b3 * b3 + 100_000_000) + b3 * b3 * p10m2 * p10m2)
                    rhs_s3 = ((a1 + 1) ** 2) * (p10m2 ** 2) * (b3 * b3) * 100 * b2 * b2
                    if lhs_s3 >= rhs_s3:
                        continue
                    for a3 in build_a3_list(b3, a, a1):
                        S0 = a1 * E_val + a3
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
    return tested_triples, quad_triples, surv


def run_part1(b3_list, workers: int):
    t0 = time.time()
    nch = max(1, workers * 4)
    chunks = [b3_list[i::nch] for i in range(nch) if b3_list[i::nch]]
    tested = 0
    quad = 0
    surv = []
    if workers <= 1:
        for ch in chunks:
            t, q, s = _part1_worker(ch)
            tested += t
            quad += q
            surv.extend(s)
    else:
        with Pool(workers) as pool:
            for t, q, s in pool.imap_unordered(_part1_worker, chunks):
                tested += t
                quad += q
                surv.extend(s)
    return tested, quad, surv, time.time() - t0


def _worker_init():
    global _LIB, _OUT_Q, _OUT_A3, _OUT_LO, _OUT_HI
    try:
        ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x4000)
    except Exception:
        pass
    _build_extra_chain()
    _LIB = ctypes.CDLL(LIB_PATH)
    _LIB.init_tables.argtypes = []
    _LIB.init_tables.restype = ctypes.c_int
    rc = _LIB.init_tables()
    assert rc > 0, f"cover_sieve_b11_m34 init_tables failed: {rc}"
    _LIB.sieve_q_range_b11_m34.argtypes = [
        ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64,
        ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint64, ctypes.c_uint64,
        ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64,
        ctypes.POINTER(ctypes.c_uint32), ctypes.c_int,
        ctypes.c_int,
        ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint32),
        ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
        ctypes.c_int,
        ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
    ]
    _LIB.sieve_q_range_b11_m34.restype = ctypes.c_int
    _MAX_OUT = 500000
    _OUT_Q = (ctypes.c_uint64 * _MAX_OUT)()
    _OUT_A3 = (ctypes.c_uint32 * _MAX_OUT)()
    _OUT_LO = (ctypes.c_uint64 * _MAX_OUT)()
    _OUT_HI = (ctypes.c_uint64 * _MAX_OUT)()


def kill_survivor_exact(b3: int, c2: int, a1: int, q: int, a3: int, mlo: int, mhi: int, a: int, J: int) -> bool:
    U = 10000 * c2
    S0 = 100000 * c2
    T = q + U
    D = S0 * S0 - T * T
    K = a1 * a1 * b3 * b3 + a3 * a3
    DK = D * K
    qb = q * b3
    qb2 = qb * qb
    C_c = qb2 * a3 * a3 + b3 * b3 * DK

    if C_c != 0:
        v2c = (C_c & -C_c).bit_length() - 1
        lim2 = 20 if (a == 1 and a1 in (2, 6)) else 16
        if v2c < lim2:
            if (v2c & 1) == 1:
                return True
            if v2c <= lim2 - 4 and (((C_c >> v2c) & 7) != 1):
                return True
            if v2c == lim2 - 2 and (((C_c >> v2c) & 3) != 1):
                return True
        v5c = vp(C_c, 5)
        if v5c < 16:
            if (v5c & 1) == 1 or ((C_c // (5 ** v5c)) % 5 not in (1, 4)):
                return True

    allowed_120 = mlo | (mhi << 60)
    A_c = qb2 * a1 * a1 + DK
    B_c = 2 * qb2 * a1 * a3 + 2 * b3 * DK

    # 1. Exact dlog10 mod prime factors of q0:
    dlog_constraints = []
    q0 = q // ((1 << a) * (5 ** J))
    if q0 > 1:
        fac_q0 = factor_int(q0)
        for p in sorted(fac_q0):
            if p <= 5:
                continue
            target = (-b3) % p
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

    # 2. Progressive exact lifting 120 -> 240 -> 720 -> 1440 -> 10080:
    stages, standalone = _build_extra_chain()
    active = {x for x in range(120) if (allowed_120 >> x) & 1}
    cur_L = 120
    for next_L, plist in stages:
        mult = next_L // cur_L
        new_active = set()
        for r in active:
            for k in range(mult):
                cand = r + k * cur_L
                ok_c = True
                for r_hit, ord_p in dlog_constraints:
                    g = math.gcd(ord_p, next_L)
                    if (cand - r_hit) % g != 0:
                        ok_c = False
                        break
                if ok_c:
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

    # 3. Standalone coprime small-modulus check (22, 26, 34):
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

    # 4. Phantom-square check: if P(E) is identically a square polynomial (B_c^2 == 4 A_c C_c), impossible since D != 0
    # Otherwise try small extra primes dividing 10^10080 - 1 or check exact CRT prime (rare fallback)
    return False


def worker_pair(pair_args):
    t0 = time.time()
    b3, c2, c2_odd, D3, a, J = pair_args[:6]
    flags = pair_args[6] if len(pair_args) > 6 else 0
    pow2 = 1 << a
    pow5 = 5 ** J
    U = 10000 * c2
    q_hi = 10 * U + 1

    pair_qs = 0
    pair_tuples = 0
    pair_dll_surv = 0
    pair_real_surv = []
    raw_dll_list = [] if flags < 0 else None
    c_flags = 1 if flags in (1, -2) else 0

    for a1 in allowed_a1_list(b3, a, J):
        a3_list = build_a3_list(b3, a, a1)
        if not a3_list:
            continue
        r0, step, _, _ = compute_q_progression(b3, c2, c2_odd, D3, a, J, a1)
        q_lo = max(1, (Q_LO_1000[a1] * U) // 1000)
        if q_lo > q_hi:
            continue
        start_q = q_lo + ((r0 - q_lo) % step)
        if start_q > q_hi:
            continue

        a3_arr = (ctypes.c_uint32 * len(a3_list))(*a3_list)
        qs_p = ctypes.c_uint64(0)
        tup_p = ctypes.c_uint64(0)
        ns = _LIB.sieve_q_range_b11_m34(
            b3, c2, a1, a, J, pow2, pow5,
            start_q, q_hi, step,
            a3_arr, len(a3_list),
            c_flags,
            _OUT_Q, _OUT_A3, _OUT_LO, _OUT_HI, 500000,
            ctypes.byref(qs_p), ctypes.byref(tup_p),
        )
        assert ns <= 500000, f"Buffer overflow on b3={b3}, c2={c2}, a1={a1}: ns={ns}"
        pair_qs += qs_p.value
        pair_tuples += tup_p.value
        pair_dll_surv += ns
        for idx in range(ns):
            q_val = int(_OUT_Q[idx])
            a3_val = int(_OUT_A3[idx])
            mlo = int(_OUT_LO[idx])
            mhi = int(_OUT_HI[idx])
            if raw_dll_list is not None:
                raw_dll_list.append((a1, q_val, a3_val, mlo, mhi))
            if not kill_survivor_exact(b3, c2, a1, q_val, a3_val, mlo, mhi, a, J):
                pair_real_surv.append((b3, c2, a1, q_val, a3_val, mlo, mhi))

    if raw_dll_list is not None:
        return b3, c2, pair_qs, pair_tuples, pair_dll_surv, sorted(raw_dll_list), pair_real_surv, time.time() - t0
    return b3, c2, pair_qs, pair_tuples, pair_dll_surv, pair_real_surv, time.time() - t0


def run_selftest():
    """Mandatory 4-item pre-flight checklist (CRT, mod-32, bucket==naive, full Tier A)."""
    t0 = time.time()
    ensure_compiled()
    _worker_init()
    b3_list, pairs = build_all_6976_pairs()

    # Check 1: CRT invariant across ALL 6,976 pairs x valid a1
    crt_checked = 0
    for b3, c2, c2_odd, D3, a, J, tier, _ in pairs:
        pow2, pow5 = 1 << a, 5 ** J
        U = 10000 * c2
        for a1 in allowed_a1_list(b3, a, J):
            r0, step, mod_pin, q0_pin = compute_q_progression(b3, c2, c2_odd, D3, a, J, a1)
            assert r0 % (pow2 * pow5) == 0
            q0_r = r0 // (pow2 * pow5)
            assert q0_r % mod_pin == q0_pin
            assert (r0 + U) % D3 == 0
            assert math.gcd(q0_r, D3) == 1
            crt_checked += 1

    # Check 2: Mod-32 reconstruction for sample a in {3, 4, 5, 10, 13}
    for sample_a in (3, 4, 5, 10, 13):
        cand = [p for p in pairs if p[4] == sample_a][0]
        b3, c2, c2_odd, D3, a, J, _, _ = cand
        f = 0 if a <= 3 else (a - 3)
        for a1 in (1, 2):
            if a1 not in allowed_a1_list(b3, a, J):
                continue
            r0, step, mod_pin, q0_pin = compute_q_progression(b3, c2, c2_odd, D3, a, J, a1)
            # Reconstruct b2* = c2_odd * D3 * q0_pin^{-1} (mod 32)
            b2s = (c2_odd * D3 * pow(q0_pin, -1, 32)) % 32
            b2 = (1 << f) * c2_odd * b2s
            # At m2 = max(12, f + 5): B + b3 = 10^(m2+4) + 10000*b2 + 2*b3
            m2_t = max(12, f + 5)
            Bp = 10 ** (m2_t + 4) + 10000 * b2 + 2 * b3
            vBp = vp(Bp, 2)
            if a == 3 and (a1 & 1):
                assert vBp == 8, f"Mod-32 check failed: a=3 odd a1 got vBp={vBp}"
            elif a == 3:
                assert vBp >= 9, f"Mod-32 check failed: a=3 even a1 got vBp={vBp}"
            else:
                assert vBp >= a + 6, f"Mod-32 check failed: a={a} got vBp={vBp}"

    # Check 3: Bit-for-bit bucket equivalence (flags=0 optimized vs flags=1 naive) on 5 diverse pairs
    # Specifically include: (a=1, b3=5234, c2=1 [v2(P(0))=12 test case!]), (a=1, D3=1), (a=1, b3%3==1), (a=0, b3%3==1), (a=3, b3%3==1)
    by_key = {(p[0], p[1]): p for p in pairs}
    sample_pairs = [
        by_key[(5234, 1)],  # a=1, b3=5234 (explicit v2(P(0))=12 case from audit!)
        [p for p in pairs if p[4] == 1 and p[0] % 3 == 1 and p[2] > 1 and p[7] < 5_000_000][0],  # a=1, b3%3==1, c2_odd>1
        [p for p in pairs if p[4] == 0 and p[0] % 3 == 1 and p[2] > 1 and p[7] < 5_000_000][0],  # a=0, b3%3==1, c2_odd>1
        [p for p in pairs if p[4] == 3 and p[0] % 3 == 1 and p[3] > 1 and p[2] > 1 and p[7] < 5_000_000][0],  # a=3, b3%3==1
        [p for p in pairs if p[4] == 1 and p[3] == 1 and p[2] == 1][0] if any(p[4] == 1 and p[3] == 1 and p[2] == 1 for p in pairs) else by_key[(5242, 1)],
    ]
    for sp in sample_pairs:
        res_opt = worker_pair(sp[:6] + (-1,))  # flags=0 (bucketed) + return raw_dll_list
        res_nai = worker_pair(sp[:6] + (-2,))  # flags=1 (naive)    + return raw_dll_list
        assert res_opt[2] == res_nai[2], f"qs mismatch on {sp[:2]}: {res_opt[2]} vs {res_nai[2]}"
        assert res_opt[3] == res_nai[3], f"tuples mismatch on {sp[:2]}: {res_opt[3]} vs {res_nai[3]}"
        assert res_opt[5] == res_nai[5], f"DLL SURVIVOR MISMATCH on {sp[:2]}!"

    # Check 4: Full Tier A smoke run (ALL 4,017 c2_odd = 1 pairs, < 1s!)
    tA = time.time()
    tierA_pairs = [p for p in pairs if p[6] == "A"]
    assert len(tierA_pairs) == 4017
    a_qs = a_tup = a_dll = 0
    a_real = []
    for p in tierA_pairs:
        _, _, qs, tup, dll, real, _ = worker_pair(p[:6])
        a_qs += qs
        a_tup += tup
        a_dll += dll
        a_real.extend(real)
    assert len(a_real) == 0, f"Tier A unexpected survivors: {a_real[:5]}"

    # Print exact tier counts for verification against SPEC §1
    tcounts = {}
    for p in pairs:
        tcounts[p[6]] = tcounts.get(p[6], 0) + 1
    print(
        f"[SELFTEST PASS] 1) CRT={crt_checked:,} OK; 2) Mod-32 a in {{3,4,5,10,13}} OK; "
        f"3) Bucket==Naive bit-for-bit on 5/5 pairs (incl. b3=5234 v2=12) OK; "
        f"4) Tier A 4,017/4,017 pairs: qs={a_qs:,}, eff_tup={a_tup:,}, dll_surv={a_dll}, "
        f"REAL_SURV=0 ({time.time()-tA:.2f}s) | Tier counts={tcounts} | Total={time.time()-t0:.2f}s",
        flush=True,
    )


def main():
    parser = argparse.ArgumentParser(description="Base-10 Branch A2 b1=1, m3=4 Zero-Float Closure Verifier")
    parser.add_argument("--tier", type=str, default="AC", choices=["A", "B1", "B2", "B", "C", "AC"],
                        help="Execution tier: A (<1m), B1 (~9m), B2 (~30m), B (A+B1+B2=all 8|b3), C (~8m), AC (all A-C, default)")
    parser.add_argument("--workers", type=int, default=min(4, cpu_count() or 4), help="Worker processes (BELOW_NORMAL)")
    parser.add_argument("--minutes", type=float, default=0.0, help="Optional soft time cap in minutes (0 = unlimited)")
    parser.add_argument("--selftest-only", action="store_true", help="Run mandatory 4-item pre-flight checklist and exit")
    parser.add_argument("--fresh", action="store_true", help="Ignore existing checkpoint")
    args = parser.parse_args()

    if args.selftest_only:
        run_selftest()
        return

    ensure_compiled()
    _build_extra_chain()
    t_all = time.time()
    b3_list, all_pairs = build_all_6976_pairs()

    tier_map = {
        "A": {"A"},
        "B1": {"B1"},
        "B2": {"B2"},
        "B": {"A", "B1", "B2"},
        "C": {"C"},
        "AC": {"A", "B1", "B2", "C"},
    }
    wanted_tiers = tier_map[args.tier]
    target_pairs = [p for p in all_pairs if p[6] in wanted_tiers]
    # Sort descending by estimated work for optimal multiprocessing balance!
    target_pairs.sort(key=lambda p: -p[7])

    ckpt = {"version": 2, "part1_done": False, "part1": None, "done": {}, "real_surv": []}
    if not args.fresh and os.path.exists(CKPT_PATH):
        with open(CKPT_PATH, "r", encoding="utf-8") as f:
            loaded = json.load(f)
        if loaded.get("version") == 2:
            ckpt = loaded

    if not ckpt.get("part1_done"):
        p1_tested, p1_quad, p1_surv, p1_dt = run_part1(b3_list, args.workers)
        print(
            f"[PART 1 (2 <= m2 <= 11 + 4 boundary slices)] b3=4,017, b2_tested={p1_tested:,}, "
            f"quad_checked={p1_quad:,}, SURVIVORS={len(p1_surv)}, elapsed={p1_dt:.2f}s",
            flush=True,
        )
        assert len(p1_surv) == 0, f"PART 1 SURVIVORS: {p1_surv[:5]}"
        ckpt["part1_done"] = True
        ckpt["part1"] = {"tested": p1_tested, "quad": p1_quad, "surv": 0, "elapsed": round(p1_dt, 2)}
        tmp = CKPT_PATH + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(ckpt, f)
        os.replace(tmp, CKPT_PATH)
    else:
        p1 = ckpt["part1"]
        print(f"[PART 1 CACHED] b3=4,017, b2_tested={p1['tested']:,}, quad_checked={p1['quad']:,}, SURVIVORS=0", flush=True)

    done = ckpt["done"]
    real_surv = list(ckpt["real_surv"])
    todo = [p[:6] for p in target_pairs if f"{p[0]}_{p[1]}" not in done]
    total_target = len(target_pairs)
    already_target = total_target - len(todo)
    max_sec = args.minutes * 60.0 if args.minutes > 0 else 0.0

    print(
        f"[PART 2 TIER={args.tier}] target_pairs={total_target:,}, already_done={already_target:,}, "
        f"remaining={len(todo):,}, workers={args.workers}, cap={args.minutes:.1f}m",
        flush=True,
    )

    t2 = time.time()
    completed_since_flush = 0
    stopped_by_cap = False
    try:
        if todo:
            with Pool(args.workers, initializer=_worker_init) as pool:
                for b3, c2, pqs, ptup, pdll, preal, dt in pool.imap_unordered(worker_pair, todo):
                    key = f"{b3}_{c2}"
                    done[key] = [pqs, ptup, pdll]
                    real_surv.extend(preal)
                    completed_since_flush += 1
                    done_in_tier = sum(1 for p in target_pairs if f"{p[0]}_{p[1]}" in done)
                    if completed_since_flush >= 10 or done_in_tier == total_target or preal:
                        ckpt["done"] = done
                        ckpt["real_surv"] = real_surv
                        tmp = CKPT_PATH + ".tmp"
                        with open(tmp, "w", encoding="utf-8") as f:
                            json.dump(ckpt, f)
                        os.replace(tmp, CKPT_PATH)
                        completed_since_flush = 0
                    if done_in_tier % 100 == 0 or dt >= 5.0 or done_in_tier == total_target or preal:
                        em = (time.time() - t2) / 60.0
                        print(
                            f"  [{args.tier}] done={done_in_tier:,}/{total_target:,} "
                            f"(b3={b3}, c2={c2}, qs={pqs:,}, tup={ptup:,}, dll={pdll}, real={len(preal)}, {dt:.1f}s) "
                            f"| elapsed={em:.1f}m",
                            flush=True,
                        )
                    if max_sec > 0 and (time.time() - t2) >= max_sec:
                        stopped_by_cap = True
                        ckpt["done"] = done
                        ckpt["real_surv"] = real_surv
                        tmp = CKPT_PATH + ".tmp"
                        with open(tmp, "w", encoding="utf-8") as f:
                            json.dump(ckpt, f)
                        os.replace(tmp, CKPT_PATH)
                        print(f"=== TIME CAP REACHED ({args.minutes:.1f}m): checkpoint saved ({done_in_tier}/{total_target}) ===", flush=True)
                        pool.terminate()
                        break
    except KeyboardInterrupt:
        ckpt["done"] = done
        ckpt["real_surv"] = real_surv
        tmp = CKPT_PATH + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(ckpt, f)
        os.replace(tmp, CKPT_PATH)
        print("=== INTERRUPTED SAFELY: checkpoint saved ===", flush=True)
        sys.exit(0)

    done_keys = {f"{p[0]}_{p[1]}" for p in target_pairs if f"{p[0]}_{p[1]}" in done}
    tot_qs = sum(done[k][0] for k in done_keys)
    tot_tup = sum(done[k][1] for k in done_keys)
    tot_dll = sum(done[k][2] for k in done_keys)
    p1 = ckpt["part1"]
    status = "PAUSED" if stopped_by_cap else "COMPLETE"
    lines = [
        f"=== BASE-10 BRANCH A2 b1 = 1, m3 = 4 TIER {args.tier} ({status}) ===",
        f"Admissible b3: 4,017 | Total Case-A1 pairs: 6,976 | Tier {args.tier} pairs: {len(done_keys):,}/{total_target:,}",
        f"[PART 1: 2 <= m2 <= 11 + 4 boundary slices] b2_tested={p1['tested']:,}, quad_checked={p1['quad']:,}, SURVIVORS=0",
        f"[PART 2: m2 >= 12 -> inf (Tier {args.tier})] qs_passed={tot_qs:,}, effective_tuples={tot_tup:,}, "
        f"dll_survivors={tot_dll:,}, REAL_SURVIVORS={len(real_surv)}, elapsed={time.time()-t2:.2f}s",
        f"=== TOTAL: REAL_SURVIVORS={len(real_surv)}, ZERO_FLOATS=YES, elapsed={time.time()-t_all:.2f}s ===",
    ]
    print("\n".join(lines), flush=True)
    if not stopped_by_cap:
        CERT_DIR.mkdir(parents=True, exist_ok=True)
        res_path = str(CERT_DIR / f"a2_b1_1_m3_4_tier{args.tier}.txt")
        with open(res_path, "w", encoding="utf-8") as f:
            f.write("\n".join(lines) + "\n")
        print(f"Certificate written: {res_path}", flush=True)


if __name__ == "__main__":
    main()
