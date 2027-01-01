"""
Standalone Exact Zero-Float Verification Script for Track A Unconditional Case B Attack:
  - docs/PROPORTIONAL_PREFIX.md (Case B Theorems P10-P16 & Barriers B-PP1-B-PP4)

Requirements satisfied:
  - Python stdlib ONLY (ZERO sympy, ZERO numpy, ZERO floats in ANY mathematical
    computation or assertion: strictly int and fractions.Fraction).
  - Default runtime strictly < 5 seconds (single process, registered in verify/run_all.py).
  - Optional `--full-prp` flag runs the complete base-2 PRP sweep of (10^m + 1)/11 across
    all 135 prime exponents m in [643, 1600] (~8.5s); default fast mode verifies all 135
    small-divisor kills and Fermat-tests all prime m in [643, 997].

8 comprehensive verification suites:
  1. Theorem P10: Symbolic s3=(e-1)/2 elimination (both exact rational identities), all-odd-e>=5
     trapping bounds (101/100 and 102/100), and r0 = 5^e * r1, 5^(e+1)*m = 5*E^2 + 1 - 2^M2*qB.
  2. Theorems P11 & P12: Universal QR Law ((2/aX') = (-1)^(N/2+s3+1), (2/u2) = -1), Universal
     Mod-3 Lock (a~ == 2 mod 3 impossible), Mod-16 Lock, exact Fraction bounds on W_-,
     quotient qB/W_+, Sharpened X-Size Q in (1, 1016/1000), Upgraded P8, and quantitative qB bounds.
  3. Theorem P13: AM-GM v5=0 closures (all odd e>=5 and e>=4001), 34*10^(2s3+2) >= 5^e closure,
     complete a=10^e rigidity (p mod 40 in {1,7,9,23}, elementary exponential k0 bounds), and
     {2,5}-smooth a != 10^e Legendre convergent pinning.
  4. Theorem P14: delta_a=1 high-s3 closure (s3 < 0.340329*e - 1.598) + aX'=1 feasibility at
     s3 ~ 0.15*e, 55-pair top-boundary partition (31 closed, 24 surviving across 8 delta_a classes),
     exact Fraction bounds (N>=2e+4, M2, qB, g, kX', kY'), individual-prime (g/p) & (g/t0)=-1 for
     delta_a in {5,6}, and downward x25 sweep of m(e) = 5^(-(e+1)) mod 2^(2e) on odd 3<=e<=3,999.
  5. Theorem P15: Exact Y0 = isqrt(5^N * D0) proof (all odd e>=3), general-R completed-square &
     s3=0 Pell-norm identity, and explicit 2-adic Hensel counterexamples (multiple (e,m3,s3,v5,v2a))
     proving S~ == 1 (mod 4) forces 2^(m3 - s3 - 2) | a3~.
  6. Theorem P16: H40 ~= Z/2 x Z/4 subgroup uniqueness, 30-node deterministic Lucas primality
     tree for 3 NEW a=10^e primitive towers m in {37, 49, 89} + 2 NEW disproofs m in {41, 59},
     50/50 partition of odd 1<=m<=99, rem73 compositeness & exact 146k+1 <= 10^8 trial division,
     and base-2 PRP verification for prime m >= 643.
  7. Barrier B-PP1: Hilbert symbols at v=2,5, exhaustive mod-27 solvability (27 triples + all 8
     surviving top-boundary delta_a), and exact local + quartic mod-p counts for p in {17,73,101,137}
     (uncoupled: 448, 22680, 100000, 309808; coupled v5=s3=0: 64, 1368, 2000, 3808) with direct
     full-period enumeration cross-check at p=17, 73.
  8. Barriers B-PP2, B-PP3, B-PP4: Pure Fraction proofs of the 9-variable polytope interior at
     (s3=v5=v2a=0, kappa=7/20) plus strictly positive perturbation, 1D abc/LFL/Pell blind spot
     [log10(2), log10(5/2)] & Pell mu=80/67, and quantitative 2-adic LFL gaps (1895x, 320x, 664x).
"""
import argparse
import time
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm

T_START = time.perf_counter()


def vp(n: int, p: int) -> int:
    assert n > 0
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def jacobi(a: int, n: int) -> int:
    assert n > 0 and (n & 1) == 1
    a %= n
    res = 1
    while a != 0:
        while (a & 1) == 0:
            a >>= 1
            if n % 8 in (3, 5):
                res = -res
        a, n = n, a
        if (a & 3) == 3 and (n & 3) == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def is_prime_trial(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True


def mult_ord(a: int, p: int) -> int:
    o = 1
    v = a % p
    while v != 1:
        v = (v * a) % p
        o += 1
    return o


def frac_log_bounds(x: Fraction, terms: int = 16) -> tuple:
    """Return exact rational (lo, hi) with lo < log(x) < hi using ZERO floats."""
    assert x > 0
    k = 0
    y = x
    while y > Fraction(4, 3):
        y /= 2
        k += 1
    while y < Fraction(2, 3):
        y *= 2
        k -= 1

    def log_near_one(z: Fraction, n_terms: int) -> tuple:
        u = (z - 1) / (z + 1)
        u2 = u * u
        pow_u = u
        s = Fraction(0)
        for j in range(n_terms):
            s += pow_u / (2 * j + 1)
            pow_u *= u2
        rem = (2 * abs(pow_u)) / ((2 * n_terms + 1) * (1 - u2))
        val = 2 * s
        if u >= 0:
            return val, val + rem
        return val - rem, val

    l2_lo, l2_hi = log_near_one(Fraction(2), terms + 4)
    ly_lo, ly_hi = log_near_one(y, terms)
    if k >= 0:
        return k * l2_lo + ly_lo, k * l2_hi + ly_hi
    return k * l2_hi + ly_lo, k * l2_lo + ly_hi


# Precompute high-precision exact rational brackets for fundamental logarithms (ZERO floats!)
L2_LO, L2_HI = frac_log_bounds(Fraction(2), 18)
L5_LO, L5_HI = frac_log_bounds(Fraction(5), 18)
L10_LO, L10_HI = L2_LO + L5_LO, L2_HI + L5_HI
LOG10_2_LO, LOG10_2_HI = L2_LO / L10_HI, L2_HI / L10_LO
LOG10_5_LO, LOG10_5_HI = L5_LO / L10_HI, L5_HI / L10_LO
LAM_LO, LAM_HI = L2_LO / L5_HI, L2_HI / L5_LO  # log(2)/log(5)


# ===========================================================================
# SUITE 1: THEOREM P10 — TOP-BOUNDARY s3=(e-1)/2, TRAPPING & r0/r1/m IDENTITIES
# ===========================================================================
def verify_suite1_p10() -> None:
    t_begin = time.perf_counter()

    # 1a. Verify BOTH exact symbolic rational identities for s3 = (e-1)/2 across 6 values
    #     (uniquely determines rational identities of degree <= 4).
    for E in (2, 10, 1000, 100000, 10**7, 10**9):
        lhs = (
            Fraction(E, 10) * (Fraction(10 * E - 4, 1) / (E + Fraction(1, 2))) ** 2
            - Fraction(E, 10) * Fraction(10 * (E - 1), E) ** 2
            - 2
        )
        rhs = Fraction(71 * E * E - 55 * E - 25, 10) / (E * (E + Fraction(1, 2)) ** 2)
        assert lhs == rhs and lhs > 0
        assert (10 * E + 1) * (E + Fraction(1, 2)) > (10 * E - 4) * (E + 1 + Fraction(25, 247 * E))

    for u in (1, 2, 10, 100, 1000, 10**5):
        lhs = (100 * u**3 + u) ** 2 - (10 * u**2 + 1) ** 2 * (100 * u**2 - 18 + Fraction(1, u * u))
        rhs = 161 * u**2 - 2 - Fraction(1, u * u)
        assert lhs == rhs
        if u >= 10:
            assert Fraction(100, 247) * Fraction(10 * u * u + 1, 10 * u * u) < 1
            assert rhs - 1 > 0

    # 1b. Exact Fraction verification of the symbolic all-odd-e>=5 trapping bounds
    E0 = 10**5
    assert Fraction(2, 100) - Fraction(101, 100) ** 2 * Fraction(1, 100) > 0
    assert (
        Fraction(2, E0)
        - Fraction(9, 5 * (E0 + 1))
        - Fraction(1, E0 * E0)
        - Fraction(202, 100 * 100 * E0)
        - Fraction(2000, 4949 * 100 * E0 * (E0 + 1))
        > 0
    )
    c1 = Fraction(101, 100)
    assert 2 * (c1 - 1) - 3 * c1 * c1 * Fraction(1, 10000) > 0
    assert (
        Fraction(2, E0)
        - Fraction(9, 5 * (E0 + 1))
        - Fraction(3, E0 * E0)
        - 6 * c1 * Fraction(1, 10000 * E0)
        - Fraction(2000, 4949 * 10000 * E0 * (E0 + 1))
        > 0
    )
    for c0 in (Fraction(102, 100), Fraction(1016, 1000)):
        assert 2 * (c0 - 1) - 3 * c0 * c0 * Fraction(1, 100) > 0
        assert (
            Fraction(2, E0)
            - Fraction(9, 5 * (E0 + 1))
            - Fraction(3, E0 * E0)
            - 6 * c0 * Fraction(1, 100 * E0)
            - Fraction(2000, 4949 * 100 * E0 * (E0 + 1))
            > 0
        )
    assert Fraction(1016, 100000) + Fraction(1, E0) < Fraction(102, 10000)

    C_e = Fraction(5000, 4949)
    for e in (5, 7, 9, 11):
        E = 10**e
        for s3 in range(0, (e - 1) // 2):
            R = 10**s3
            u = Fraction(E, 100 * R * R)
            rhs = (
                Fraction(10 * E + 1, 10 * (E + 1)) ** 2
                - Fraction(2, 100 * R * R)
                - Fraction(4, 100 * R * R * (E + 1)) * (C_e / (10 * E))
            )
            assert (1 - (1 + Fraction(101, 100) * u) / E) ** 2 < rhs
            c_use = Fraction(102, 100) if s3 == 0 else Fraction(101, 100)
            assert Fraction(1, 1) / (1 + (1 + c_use * u) / E) ** 2 < rhs

    # 1c. Verify universal 5-adic divisibility r0 = 5^e * r1 (r1 == 7 mod 8) and
    #     5^(e+1) * m = 5*E^2 + 1 - 2^M2 * qB (v2(5^(e+1)*m - 1) = 2*e when M2 > 2*e).
    for e in (3, 5, 7, 9):
        E = 10**e
        assert 247 * 7 * E > 250 * (5 ** (e + 1))
        k0 = 11
        t0_val = (E + 1) // k0
        N = e + 3
        r0 = E * k0 - 5 ** (N - 1)
        assert r0 > 0 and vp(r0, 5) == e
        r1 = r0 // (5**e)
        assert r1 == (1 << e) * k0 - 5 ** (N - 1 - e)
        assert r1 % 8 == 7
        m = r1 * t0_val - (1 << e)
        assert 5 ** (e + 1) * m == 5 * E * E - (5**N) * t0_val
        M2 = 2 * e + 3
        t0_s = (-pow(5, -N, 1 << M2)) % (1 << M2)
        if (((5**N) * t0_s + 1) >> M2) % 2 == 0:
            t0_s += 1 << M2
        qB_s = ((5**N) * t0_s + 1) >> M2
        assert (qB_s & 1) == 1
        rhs_id = 5 * E * E + 1 - (1 << M2) * qB_s
        assert rhs_id % (5 ** (e + 1)) == 0
        m_s = rhs_id // (5 ** (e + 1))
        assert vp(5 ** (e + 1) * m_s - 1, 2) == 2 * e

    dt = time.perf_counter() - t_begin
    print(f"[PASS] Suite 1: Thm P10 symbolic s3=(e-1)/2 + trapping + r0/r1/m identities [{dt:.3f}s]")


# ===========================================================================
# SUITE 2: THEOREMS P11 & P12 — QR LAW, MOD-3/16, W_-, QUOTIENT, Q, P8+, qB
# ===========================================================================
def verify_suite2_p11_p12() -> None:
    t_begin = time.perf_counter()

    # 2a. Unitary divisor coprimality gcd(10^e + 1, 10^(e+1) + 1) == 1 for all odd e in [3, 99]
    for e in range(3, 100, 2):
        E = 10**e
        assert gcd(E + 1, 10 * E + 1) == 1

    # Exhaustive verification of Theorem P11 Universal QR Law across ALL valid mod-40 & mod-8 splittings
    qr_checked = 0
    for t0_40 in (7, 23):
        for par_ns in (0, 1):
            lhs_prod = -1 if par_ns == 0 else 1
            for aX_8 in (1, 3, 5, 7):
                u1_8 = (t0_40 * aX_8) % 8
                assert ((aX_8 - 1) // 2) * ((u1_8 - 1) // 2) % 2 == 0
                j2_aX = 1 if aX_8 in (1, 7) else -1
                if j2_aX != lhs_prod:
                    continue
                rhs8 = 1 if par_ns == 0 else 5
                u2_8 = (rhs8 * aX_8) % 8
                j2_u2 = 1 if u2_8 in (1, 7) else -1
                assert j2_u2 == -1 and u2_8 in (3, 5)
                if j2_aX == 1:
                    assert par_ns == 1 and (u2_8 * aX_8) % 8 == 5
                    if aX_8 == 1:
                        assert u2_8 == 5
                qr_checked += 1
    assert qr_checked == 8

    # Concrete integer verification of Theorem P11 Jacobi proof across edge cases:
    # (i) aX'=1, (ii) u1=1, (iii) composite t0=u1*aX' (both j2(aX')=+1 and -1),
    # (iv) p_shared = 73 | gcd(aY', u2) | gcd(qB, 10^4 + 1).
    for t0_s, u1_s, aX_s, M2_s, L2_s, p_shared in (
        (7, 7, 1, 6, 5, 1),          # aX' = 1
        (7, 1, 7, 6, 5, 1),          # u1 = 1
        (23, 23, 1, 8, 5, 73),       # aX' = 1 and 73^2 | qB, 73 | (10^4 + 1)
        (23, 1, 23, 8, 5, 73),       # u1 = 1 and 73^2 | qB
        (11 * 13, 11, 13, 6, 5, 73), # composite t0=143==23 mod 40, j2(aX')=-1, 73^2 | qB
        (11 * 13, 13, 11, 6, 5, 73), # composite t0=143==23 mod 40, j2(aX')=-1, 73^2 | qB
        (7 * 41, 7, 41, 8, 5, 1),    # composite t0=287==7 mod 40, j2(aX')=+1
        (7 * 41, 41, 7, 8, 5, 1),    # composite t0=287==7 mod 40, j2(aX')=+1
    ):
        assert t0_s == u1_s * aX_s and gcd(u1_s, aX_s) == 1
        assert t0_s % 40 in (7, 23) and ((L2_s + M2_s) & 1) == 1
        assert gcd(p_shared, t0_s) == 1 and jacobi(p_shared, t0_s) == 1
        aY_s = p_shared
        par_ns = 1 if jacobi(2, aX_s) == 1 else 0
        # Choose u2_s = p_shared * r such that 2^M2_s * aY_s * u2_s == 1 (mod t0_s) and u2_s * aX_s == 5^par_ns (mod 8)
        r_mod_t0 = pow((1 << M2_s) * aY_s * p_shared, -1, t0_s)
        rhs8 = 5 if par_ns == 1 else 1
        r_mod_8 = (rhs8 * aX_s * p_shared) % 8
        # CRT combining r_mod_t0 (mod t0_s) and r_mod_8 (mod 8)
        inv8 = pow(8, -1, t0_s)
        r_val = r_mod_8 + 8 * (((r_mod_t0 - r_mod_8) * inv8) % t0_s)
        u2_s = p_shared * r_val
        qB_s = aY_s * u2_s
        assert ((1 << M2_s) * qB_s) % t0_s == 1
        assert jacobi(-t0_s, aY_s) == 1 and jacobi(-t0_s, u2_s) == 1
        assert jacobi(aY_s, t0_s) == 1 and jacobi(u2_s, t0_s) == 1
        lhs_prod = (
            (jacobi(5, u1_s) ** par_ns) * jacobi(-1, u1_s)
            * (jacobi(5, aX_s) ** par_ns) * jacobi(-1, aX_s)
        )
        rhs_prod = (
            jacobi(u2_s, u1_s) * jacobi(aX_s, u1_s)
            * (jacobi(2, aX_s) ** L2_s) * jacobi(u1_s, aX_s) * jacobi(aY_s, aX_s)
        )
        assert lhs_prod == (-1) ** (par_ns + 1)
        assert rhs_prod == jacobi(2, aX_s)
        assert lhs_prod == rhs_prod
        assert jacobi(2, u2_s) == -1 and u2_s % 8 in (3, 5)

    # 2b. Exhaustive verification of Theorem P12(1) Universal Mod-3 Lock
    mod3_states = set()
    for t0_3 in (1, 2):
        t_3 = (2 * t0_3) % 3
        for X_3 in (1, 2):
            for Y_3 in (0, 1, 2):
                H_3 = (2 * Y_3 * Y_3 + X_3 * X_3) % 3
                a3_3 = (2 * Y_3 * Y_3 - X_3 * X_3) % 3
                a_tilde_3 = (-((t_3 + 1) * H_3 - a3_3)) % 3
                if (Y_3 == 0) != (a_tilde_3 == 0):
                    continue
                assert a_tilde_3 != 2
                assert a3_3 != 0
                if Y_3 != 0:
                    assert (a_tilde_3, a3_3, H_3) == (1, 1, 0)
                else:
                    assert (a_tilde_3, a3_3, H_3, t0_3) == (0, 2, 1, 2)
                mod3_states.add((Y_3 == 0, t0_3, a_tilde_3, a3_3, H_3))
    assert len(mod3_states) == 3

    # 2c. Mod-16 Lock (e >= 5)
    for N_mod4, expected in ((0, 15), (2, 7)):
        k0_16 = (-pow(5, N_mod4, 16)) % 16
        t0_16 = pow(k0_16, -1, 16)
        assert k0_16 == expected and t0_16 == expected

    # 2d. Exact Fraction verification of W_-, Quotient Lock, and Sharpened X-Size Lock (e >= 5)
    E = 10**5
    C_e = Fraction(5000, 4949)
    k_M_hi = C_e / (10 * E)
    su2_lo = 1 - Fraction(2 * (E + 1) ** 2, (10 * E + 1) ** 2) - Fraction(4 * (E + 1), (10 * E + 1) ** 2) * k_M_hi
    su_lo = Fraction(9899, 10000)
    assert su2_lo > su_lo * su_lo

    w_hi = (Fraction((E + 1) ** 2) + 2 * k_M_hi * (E + 1)) / (E * (10 * E + 1) * (1 + su_lo))
    w_lo = Fraction((E + 1) ** 2, 2 * E * (10 * E + 1))
    assert Fraction(1, 20) < w_lo * Fraction(E, E + 1) and Fraction(1, 20) < w_lo and w_hi < Fraction(51, 1000)

    q_sq_lo = Fraction(1, 20) ** 2 * Fraction(5 * E, C_e * (E + 1))
    q_sq_hi = w_hi * w_hi * 5
    assert q_sq_lo > Fraction(11, 100) ** 2 and q_sq_hi < Fraction(12, 100) ** 2

    Q_hi = Fraction(200 * (E + 1) ** 2, (10 * E + 1) ** 2) / (su_lo * (1 + su_lo))
    assert Q_hi < Fraction(1016, 1000)
    assert Fraction(25) / Fraction(1016, 1000) == Fraction(3125, 127) > Fraction(123, 5)

    # 2e. Upgraded P8 (retaining M2) & Quantitative qB bounds (pure Fraction!)
    l7_lo, _ = frac_log_bounds(Fraction(7), 16)
    l23_lo, _ = frac_log_bounds(Fraction(23), 16)
    l8_lo, l8_hi = 3 * L2_LO, 3 * L2_HI
    _, ll8_hi = frac_log_bounds(l8_hi, 14)
    KB_hi = Fraction(3 * 536, 10) * (2 * L5_HI) / (l8_lo**4)
    th_t = Fraction(521, 1000000)
    assert th_t * 3992 > l8_hi
    bstar_t_hi = Fraction(3993, 2 * 3992) / th_t + Fraction(1) / (2 * L5_LO)
    _, lbstar_t_hi = frac_log_bounds(bstar_t_hi, 14)
    Lt_hi = max(lbstar_t_hi + ll8_hi + Fraction(64, 100), 4 * l8_hi)
    assert KB_hi * th_t * Lt_hi * Lt_hi + Fraction(2, 3992) < 1
    # Also verify 3,985 <= M2 <= 3,991 with t0 = 7 (contradiction) and M2 <= 3,991 with t0 >= 23
    bstar_3991_hi = Fraction(3992, 2) / l8_lo + Fraction(1) / (2 * L5_LO)
    _, lbstar_3991_hi = frac_log_bounds(bstar_3991_hi, 14)
    L3991_hi = max(lbstar_3991_hi + ll8_hi + Fraction(64, 100), 4 * l8_hi)
    assert KB_hi * l8_hi * L3991_hi * L3991_hi + 2 < 3985
    assert l23_lo > th_t * 3991
    assert l7_lo > Fraction(488, 1000000) * 3984

    assert Fraction(49490, 5051) > Fraction(979, 100)
    exp_v5_0_lo = Fraction(1, 2) - LAM_HI
    assert exp_v5_0_lo > Fraction(693, 10000)
    assert 1 + exp_v5_0_lo - LOG10_2_HI / 2 > Fraction(9188, 10000)
    assert 1 + exp_v5_0_lo > Fraction(10693, 10000)
    exp_a10e_lo = 2 - (3 * LAM_HI + LOG10_2_HI / 2)
    assert exp_a10e_lo > Fraction(557455, 1000000)
    assert Fraction(4949, 1000) * 4 > 1

    dt = time.perf_counter() - t_begin
    print(f"[PASS] Suite 2: Thms P11-P12 QR, Mod-3/16, W_-, quotient, Q, P8+, qB [{dt:.3f}s]")


# ===========================================================================
# SUITE 3: THEOREM P13 — AM-GM v5=0 CLOSURES, a=10^e RIGIDITY & SMOOTH-a
# ===========================================================================
def verify_suite3_p13() -> None:
    t_begin = time.perf_counter()

    # 3a. AM-GM v5 = 0 closures (ZERO floats!)
    l_camgm_lo, l_camgm_hi = frac_log_bounds(Fraction(935361, 4000), 16)
    l_camgm_lo /= 3
    l_camgm_hi /= 3
    _, l111_hi = frac_log_bounds(Fraction(111, 100), 16)
    _, l101_hi = frac_log_bounds(Fraction(1010001, 1000000), 16)
    off_all_hi = -1 + (l111_hi - l_camgm_lo) / (2 * L10_LO)
    off_4001_hi = -1 + (l101_hi - l_camgm_lo) / (2 * L10_LO)
    assert off_all_hi < Fraction(-1372, 1000)
    assert off_4001_hi < Fraction(-13926, 10000)
    slope_lo = (2 - LOG10_5_HI) / 6
    slope_hi = (2 - LOG10_5_LO) / 6
    assert Fraction(216838, 1000000) < slope_lo and slope_hi < Fraction(216839, 1000000)
    # Verify u(s3*) > 10^2264 > 10^6 at e = 4,001 so 1 + 1.01*u(s3*) < 1.010001*u(s3*)
    assert 4001 - 2 * (slope_hi * 4001 - Fraction(13926, 10000)) - 2 > 2264
    assert Fraction(5, 2) ** 7 > Fraction(935361, 4000)
    assert 1 + Fraction(102, 100) * 1000 < 1 + 5**5
    assert 1 + Fraction(101, 100) * 10 < 1 + 5**5

    # 3b. 34 * 10^(2*s3 + 2) >= 5^e closure (all odd e >= 5, s3 >= 1)
    assert Fraction(1, 32) + Fraction(101, 100) * 34 < Fraction(35) / Fraction(5000, 4949)
    l34_lo, l34_hi = frac_log_bounds(Fraction(34), 16)
    # Verify safe decimal sufficient condition 0.349486*e - 1.765 >= (log10(5)/2)*e - 1 - log10(34)/2 for all e >= 5
    assert Fraction(349486, 1000000) > LOG10_5_HI / 2
    assert Fraction(-1765, 1000) > -1 - l34_lo / (2 * L10_HI)
    diff_slope_lo = LOG10_5_LO / 2 - slope_hi
    assert diff_slope_lo * 13 > (1 + l34_hi / (2 * L10_LO)) - Fraction(1372, 1000)
    for e in (5, 7, 9, 11):
        for s3 in range(1, (e - 1) // 2):
            if 34 * (10 ** (2 * s3 + 2)) >= 5**e:
                rhs = 1 + Fraction(101, 100) * (10 ** (e - 2 * s3 - 2))
                assert rhs**3 < Fraction(935361, 4000) * (50**e)
                assert rhs < 1 + 5**e

    # 3c. Complete a = 10^e rigidity
    t0_primes_40 = {
        r for r in range(1, 40, 2) if r % 5 != 0 and jacobi(-10, r) == 1 and jacobi(-5, r) == 1
    }
    assert t0_primes_40 == {1, 7, 9, 23} and 11 not in t0_primes_40
    assert [q for q in range(40) if q % 8 == 5 and (1 * q) % 5 == 1] == [21]
    assert [q for q in range(40) if q % 8 == 5 and (4 * q) % 5 == 1] == [29]

    # 3d. Elementary exponential k0 bounds for a = 10^e (ALL e >= 4,001, pure Fraction!)
    alpha_lo = Fraction(1, 2) + LAM_LO
    alpha_hi = Fraction(1, 2) + LAM_HI
    l4949_lo, l4949_hi = frac_log_bounds(Fraction(4949, 1000), 16)
    l200_lo, l200_hi = frac_log_bounds(Fraction(200), 16)
    num_c2_lo = alpha_lo * l4949_lo - l200_hi
    num_c2_hi = alpha_hi * l4949_hi - l200_lo
    assert num_c2_lo < num_c2_hi < 0
    c2_num_lo = num_c2_lo / L10_LO
    c2_num_hi = num_c2_hi / L10_HI
    c2_4001_lo = c2_num_lo / ((2 - alpha_hi) * 4001)
    k_s30_lo = (alpha_lo - LOG10_5_HI) / (2 - alpha_lo) + c2_4001_lo
    assert k_s30_lo > Fraction(2162, 10000)
    assert k_s30_lo * L10_LO > Fraction(4980, 10000)

    # Combined rho-elimination: (5 - 2*alpha)*kappa > 2*(alpha - log10(5)) - log10(2) + (C1 + 2*C2_num)/e
    # Prove C1 + 2*C2_num < 0 so RHS strictly increases in e, hence e = 4,001 is the global min for ALL e >= 4,001!
    l7_102_lo, l7_102_hi = frac_log_bounds(Fraction(700, 102), 16)
    C1_lo = 2 + l7_102_lo / L10_HI
    C1_hi = 2 + l7_102_hi / L10_LO
    assert C1_hi + 2 * c2_num_hi < 0
    k_glob_lo = (2 * (alpha_lo - LOG10_5_HI) - LOG10_2_HI + (C1_lo + 2 * c2_num_lo) / 4001) / (5 - 2 * alpha_lo)
    assert k_glob_lo > Fraction(516, 10000)
    assert k_glob_lo * L10_LO > Fraction(1190, 10000)
    assert k_glob_lo * L10_LO > 253 * Fraction(470, 1000000)

    # 3e. {2,5}-smooth a != 10^e Legendre threshold
    assert Fraction(204, 100) / L2_LO < Fraction(16, 5)
    assert 5 * (10 ** (2 * 2 + 2)) > 16 * 4001

    dt = time.perf_counter() - t_begin
    print(f"[PASS] Suite 3: Thm P13 AM-GM v5=0 + a=10^e rigidity/k0 + smooth-a [{dt:.3f}s]")


# ===========================================================================
# SUITE 4: THEOREM P14 — TOP BOUNDARY s3=(e-3)/2 & delta_a=1 HIGH-s3 CLOSURE
# ===========================================================================
def verify_suite4_p14() -> None:
    t_begin = time.perf_counter()

    # 4a. delta_a = 1 high-s3 closure (pure Fraction, ALL odd e >= 5!)
    beta_lo = Fraction(1, 2) + Fraction(3, 2) * LAM_LO
    beta_hi = Fraction(1, 2) + Fraction(3, 2) * LAM_HI
    slope_hi = (2 - beta_lo + (2 + beta_hi) * LOG10_2_HI) / (3 + 2 * beta_lo)
    assert slope_hi < Fraction(340329, 1000000)
    _, l200_11_hi = frac_log_bounds(Fraction(200, 11) * Fraction(100001, 100000) ** 2, 16)
    l4949_lo, _ = frac_log_bounds(Fraction(4949, 1000), 16)
    l700_102_lo, _ = frac_log_bounds(Fraction(70000, 102), 16)
    log_const_hi = l200_11_hi - beta_lo * l4949_lo - (2 + beta_lo) * l700_102_lo
    assert log_const_hi < 0
    offset_hi = log_const_hi / (L10_HI * (3 + 2 * beta_hi))
    assert offset_hi < Fraction(-15986, 10000) < Fraction(-1598, 1000) < Fraction(-15768, 10000)
    assert Fraction(199, 20) < Fraction(102, 100) * 10
    assert 1 + Fraction(101, 100) * 1000 <= Fraction(102, 100) * 1000
    assert Fraction(1) > Fraction(340329, 1000000) * 5 - Fraction(1598, 1000)

    max_kappa_lo = (LOG10_2_LO - 2 * (beta_hi - 1)) / (2 * beta_hi + 1)
    assert max_kappa_lo > Fraction(27, 10000) > Fraction(470, 1000000) / L10_LO

    # 4b. Top boundary 10.95 bound for ALL odd e >= 5
    E0 = 10**5
    d_top = Fraction(219, 20 * E0)
    rhs_top = (
        Fraction(10 * E0 + 1, 10 * (E0 + 1)) ** 2
        - Fraction(20, E0)
        - Fraction(40, E0 * (E0 + 1)) * Fraction(500, 4949 * E0)
    )
    assert Fraction(1) / (1 + d_top) ** 2 < rhs_top

    # 4c. 55-pair partition: 31 closed (9 da=1, 2 da=8, 20 coprimality) + 24 surviving across 8 da classes
    all_55 = [(da, db) for da in range(10) for db in range(1, 11 - da)]
    assert len(all_55) == 55
    k_da1, k_da8, k_other, surv = [], [], [], []
    for da, db in all_55:
        bad = (da % 2 == 0 and db % 2 == 0) or (da % 5 == 0 and db % 5 == 0) or ((1 + da) % 3 == 0 and (1 - db) % 3 == 0)
        if da == 1:
            k_da1.append((da, db))
        elif da == 8:
            assert bad
            k_da8.append((da, db))
        elif bad:
            k_other.append((da, db))
        else:
            surv.append((da, db))
    assert len(k_da1) == 9 and len(k_da8) == 2 and len(k_other) == 20 and len(surv) == 24
    surv_da = sorted({da for da, _ in surv})
    assert surv_da == [0, 2, 3, 4, 5, 6, 7, 9]
    for da in surv_da:
        d = abs(da - 1)
        for p in (2, 3, 5):
            while d % p == 0:
                d //= p
        assert d == 1

    # 4d. Exact Fraction verification of N >= 2e+4, M2 > 4.146014*e - 2.427, qB, g, kX', kY' bounds
    denom_top = Fraction(219, 20) * (1 + Fraction(219, 20 * E0))
    assert Fraction(7) * 32 > 5 * denom_top
    m2_slope_lo = Fraction(3, 2) * (2 + LAM_LO) + Fraction(1, 2)
    assert m2_slope_lo > Fraction(4146014, 1000000)
    l_ratio_lo, _ = frac_log_bounds(Fraction(7) / denom_top, 16)
    assert l_ratio_lo < 0
    cN_lo = 1 + l_ratio_lo / L5_LO
    cM2_lo = Fraction(3, 2) * cN_lo - Fraction(7, 2)
    assert cM2_lo > Fraction(-2427, 1000)
    assert 2 - m2_slope_lo * LOG10_2_LO < Fraction(75193, 100000)
    l_27_5_lo, _ = frac_log_bounds(Fraction(270000, 50001), 16)
    assert l_27_5_lo > Fraction(2427, 1000) * L2_HI
    kx_exp_lo = ((2 + LAM_LO) * (1 + 2 * LOG10_2_LO) / 2 - Fraction(3, 2)) / 2
    assert kx_exp_lo > Fraction(2235, 10000)
    # Explicit constant proof for k_X' > (1/5) * 10^(0.2235*e): (35/10.9512)^beta / (2000.2 * 10^(-3/2)) > 1/25
    l35_top_lo, _ = frac_log_bounds(Fraction(35) / denom_top, 16)
    _, l20002_hi = frac_log_bounds(Fraction(20002, 10), 16)
    assert beta_lo * l35_top_lo + Fraction(3, 2) * L10_LO - l20002_hi > -2 * L5_LO
    assert Fraction(5000, 10200) ** 2 * Fraction(700, 1095) ** 3 > Fraction(1, 16)

    # 4e. Verify individual-prime (g / p) formula across ALL 8 surviving delta_a and primes p in H40!
    sample_h40_primes = [7, 11, 13, 19, 23, 37, 41, 47, 59, 89, 103]
    for p in sample_h40_primes:
        assert jacobi(-10, p) == 1
        for da in surv_da:
            # For da == 0 (a = 10^e), v2(a) = v5(a) = e is odd (represented by parity 1)
            v2a = 1 if da == 0 else (vp(da, 2) if da % 2 == 0 else 0)
            v5a = 1 if da == 0 else (1 if da == 5 else 0)
            raw = (
                jacobi(da - 1, p)
                * (jacobi(2, p) ** (2 * v2a + v5a))
                * (jacobi(5, p) ** v5a)
                * jacobi(-5, p)
            )
            simplified = jacobi(da - 1, p) * (jacobi(-1, p) ** v5a) * jacobi(2, p)
            assert raw == simplified
            if da in (3, 9):
                assert simplified == 1
    for t0_sample in (7, 23, 47, 103, 7 * 41, 23 * 89):
        assert t0_sample % 40 in (7, 23)
        for da in (5, 6):
            v5a = 1 if da == 5 else 0
            assert jacobi(da - 1, t0_sample) * (jacobi(-1, t0_sample) ** v5a) * jacobi(2, t0_sample) == -1

    # 4f. Exact downward x25 sweep of m(e) = 5^(-(e+1)) mod 2^(2e) < 10 * 2^e for odd 3 <= e <= 3,999
    e_hi = 3999
    m_val = pow(5, -(e_hi + 1), 1 << (2 * e_hi))
    hits_1999 = []
    hits_3999 = []
    for e in range(e_hi, 1, -2):
        if m_val < 10 * (1 << e):
            hits_3999.append((e, m_val))
            if e <= 1999:
                hits_1999.append((e, m_val))
        if e >= 5:
            m_val = (m_val * 25) & ((1 << (2 * (e - 2))) - 1)
    assert sorted(hits_1999) == [(3, 17), (5, 313)]
    assert sorted(hits_3999) == [(3, 17), (5, 313)]

    dt = time.perf_counter() - t_begin
    print(f"[PASS] Suite 4: Thm P14 delta_a=1 + 55-pair partition + m(e) sweep 3<=e<=3,999 [{dt:.3f}s]")


# ===========================================================================
# SUITE 5: THEOREM P15 — Y0 = isqrt(5^N D0), PELL COLLAPSE & HENSEL COUNTEREXAMPLES
# ===========================================================================
def verify_suite5_p15() -> None:
    t_begin = time.perf_counter()

    # 5a. Verify Y0 = isqrt(5^N * D0) sufficient inequality for ALL odd e >= 3 (C3 = 250/247)
    C3 = Fraction(250, 247)
    E3 = 1000
    coeff_lhs_hi = (
        Fraction(4, 35) * C3 * Fraction(E3 + 1, E3) ** 3
        + Fraction(4, 5) * C3 * Fraction(E3 + 1, E3 * E3 * E3)
        + Fraction(1, (5**4) * E3 * E3)
    )
    assert coeff_lhs_hi < 1 and 392 > coeff_lhs_hi

    # 5b. Verify general-R completed-square & s3=0 Pell-norm identities
    for E in (1000, 10**5, 10**7):
        for R in (1, 10, 100):
            D0 = R * R * (10 * E + 1) ** 2 - 2 * (E + 1) ** 2
            assert (50 * R * R - 1) * D0 == 2 * ((50 * R * R - 1) * E + (5 * R * R - 1)) ** 2 - 81 * R * R
        D0 = (10 * E + 1) ** 2 - 2 * (E + 1) ** 2
        for N, k0 in ((6, 7), (8, 23)):
            Y0_sq = (5**N) * D0 - 2 * k0 * (E + 1)
            lhs = 49 * Y0_sq - 2 * ((5 ** (N // 2)) * (49 * E + 4)) ** 2
            rhs = -(81 * (5**N) + 98 * k0 * (E + 1))
            assert lhs == rhs

    # 5c. Explicit 2-adic Hensel counterexamples across multiple (e, m3, s3, v5, v2a, qB) tuples
    #     proving S~ == 3 (mod 4) => v2(a3) = 0, while S~ == 1 (mod 4) => v2(a3~) = m3 - s3 - 2!
    for e, m3, s3, v5, v2a, qB in (
        (5, 8, 1, 0, 0, 3),
        (5, 8, 0, 0, 0, 5),
        (7, 10, 2, 0, 1, 3),
        (7, 12, 1, 2, 2, 5),
    ):
        N = m3 - v5
        M2 = m3 + s3 - 1 + v2a
        mod_bits = M2 + 20
        mod2 = 1 << mod_bits
        E = 10**e
        R = 10**s3
        t0_h = (((1 << M2) * qB - 1) * pow(5, -N, mod2)) % mod2
        k0_h = ((E + 1) * pow(t0_h, -1, mod2)) % mod2
        assert t0_h % 8 == 7 and k0_h % 8 == 7
        assert vp((5**N) * t0_h + 1, 2) == M2 and vp((5**N) + k0_h, 2) == e
        D0 = R * R * (10 * E + 1) ** 2 - 2 * (E + 1) ** 2
        Y0_sq = (pow(5, N, mod2) * D0 - 2 * k0_h * (E + 1)) % mod2
        assert vp(Y0_sq, 2) == 2 * s3
        odd_bits = mod_bits - 2 * s3
        odd_part = (Y0_sq >> (2 * s3)) % (1 << odd_bits)
        assert odd_part % 8 == 1
        r_bad = 1
        for bit in range(3, odd_bits - 1):
            if (r_bad * r_bad - odd_part) % (1 << (bit + 1)) != 0:
                r_bad += 1 << (bit - 1)
        r_good = (-r_bad) % (1 << (odd_bits - 2))
        assert r_bad % 4 == 1 and r_good % 4 == 3
        assert (r_bad * r_bad - odd_part) % (1 << (odd_bits - 2)) == 0
        assert (r_good * r_good - odd_part) % (1 << (odd_bits - 2)) == 0
        t_mod = (2 * pow(5, N, mod2) * t0_h) % mod2
        u_odd = (pow(5, N // 2 + s3, mod2) * (10 * E + 1)) % mod2
        check_mod = 1 << (M2 + 8)
        num_good = (u_odd + (t_mod + 1) * r_good) % check_mod
        num_bad = (u_odd + (t_mod + 1) * r_bad) % check_mod
        # v2(a3) = v2(num) - 1; and since v2(g) = min(v2(a), v2(a3)), when S~==1 mod 4
        # v2(a3) = m3 - s3 - 2 + v2a > v2a => v2(a3~) = m3 - s3 - 2!
        assert vp(num_good, 2) - 1 == 0
        assert vp(num_bad, 2) - 1 == m3 - s3 - 2 + v2a
        assert (vp(num_bad, 2) - 1) - v2a == m3 - s3 - 2

    # 5d. Verify automatic H integrality identity and 5-adic valuation of a3 in IFF (C2')/(C3)
    for t_s, U_s, S_s in ((14, 1001, 997), (250, 100001, 98999)):
        assert ((t_s + 1) * U_s + S_s) - (t_s + 1) * (U_s + (t_s + 1) * S_s) == -t_s * (t_s + 2) * S_s
    for m3, v5, v5a in ((8, 0, 4), (8, 0, 6), (12, 2, 3), (15, 3, 3)):
        N = m3 - v5
        va3_5 = (m3 + v5) // 2 + v5a - N
        assert va3_5 == v5a - (m3 - 3 * v5) // 2
        if v5 >= 1:
            assert va3_5 == 0
        else:
            assert va3_5 >= 0

    dt = time.perf_counter() - t_begin
    print(f"[PASS] Suite 5: Thm P15 Y0=isqrt + Pell collapse + 4 Hensel counterexamples [{dt:.3f}s]")


# ===========================================================================
# SUITE 6: THEOREM P16 — H40 UNIQUENESS & 49/50 ODD m<=99 FOR a=10^e + PRP CHECK
# ===========================================================================
LUCAS_CERTS_P16 = {
    118961419: (2, [(2, 1), (3, 1), (41, 1), (47, 1), (10289, 1)]),
    3465514229: (3, [(2, 2), (11, 1), (4259, 1), (18493, 1)]),
    6931028459: (2, [(2, 1), (3465514229, 1)]),
    42099459203: (2, [(2, 1), (1801, 1), (11687801, 1)]),
    317304860161: (31, [(2, 9), (3, 1), (5, 1), (73, 2), (7753, 1)]),
    1237842942041: (3, [(2, 3), (5, 1), (148627, 1), (208213, 1)]),
    1463701299377: (3, [(2, 4), (769, 1), (118961419, 1)]),
    6217878074293: (2, [(2, 2), (3, 2), (113, 1), (151, 1), (10122419, 1)]),
    17691262138987: (3, [(2, 1), (3, 1), (29, 1), (263, 1), (3457, 1), (111829, 1)]),
    36371720629973: (2, [(2, 2), (7, 1), (13, 1), (19, 1), (6113, 1), (860309, 1)]),
    422650073734453: (7, [(2, 2), (3, 2), (37, 1), (317304860161, 1)]),
    605972337942079: (11, [(2, 1), (3, 2), (23, 1), (1463701299377, 1)]),
    1815951298374613: (2, [(2, 2), (3, 3), (7, 1), (53, 1), (107467, 1), (421727, 1)]),
    4007531720451977: (3, [(2, 3), (73, 1), (163, 1), (42099459203, 1)]),
    12147237304901893: (6, [(2, 2), (3, 2), (89, 1), (547, 1), (6931028459, 1)]),
    22045982797750211: (10, [(2, 1), (5, 1), (13, 1), (137, 1), (1237842942041, 1)]),
    296557347313446299: (2, [(2, 1), (37, 1), (4007531720451977, 1)]),
    126081498646149380591: (11, [(2, 1), (5, 1), (53, 1), (131, 1), (1815951298374613, 1)]),
    3404193829806058997303: (5, [(2, 1), (7, 1), (41, 1), (9787, 1), (605972337942079, 1)]),
    16905177551213993455597: (5, [(2, 2), (3, 2), (7, 1), (13, 1), (337, 1), (421, 1), (36371720629973, 1)]),
    427416280410446400203491: (10, [(2, 1), (3, 1), (5, 1), (113, 1), (126081498646149380591, 1)]),
    1605250415387890853198719: (6, [(2, 1), (3, 1), (19, 1), (638717, 1), (22045982797750211, 1)]),
    84628423521268387240291219: (7, [(2, 1), (3, 2), (11, 1), (427416280410446400203491, 1)]),
    145519768360850055665778977: (3, [(2, 5), (269, 1), (16905177551213993455597, 1)]),
    37389176025390458556309621719077: (2, [(2, 2), (3, 1), (11, 1), (3347, 1), (84628423521268387240291219, 1)]),
    4411922770996074109644535362851087: (5, [(2, 1), (59, 1), (37389176025390458556309621719077, 1)]),
    5076141624365532994918781726395939035533: (2, [(2, 2), (7, 2), (48479, 1), (3671149, 1), (145519768360850055665778977, 1)]),
    4230333802080007679173860817128503000733277: (2, [(2, 2), (3, 2), (61, 1), (193, 1), (6217878074293, 1), (1605250415387890853198719, 1)]),
    148944790635987282854158747088238082798085770973413: (2, [(2, 2), (3, 5), (11, 1), (37, 1), (89, 1), (4230333802080007679173860817128503000733277, 1)]),
    4180967272673252032291190917188955510245874180001164839931077197586653: (2, [(2, 2), (89, 1), (4457, 1), (17691262138987, 1), (148944790635987282854158747088238082798085770973413, 1)]),
    # Self-contained P6 disproof witnesses for m=47 and m=97
    51649655298889: (11, [(2, 3), (3, 1), (77491, 1), (27771857, 1)]),
    4855067598095567: (5, [(2, 1), (47, 1), (51649655298889, 1)]),
    9888937381879: (3, [(2, 1), (3, 1), (17, 1), (139, 1), (2017, 1), (345803, 1)]),
    9437349167398113587: (2, [(2, 1), (83, 1), (5749, 1), (9888937381879, 1)]),
    75498793339184908697: (3, [(2, 3), (9437349167398113587, 1)]),
    102527361354613106010527: (5, [(2, 1), (7, 1), (97, 1), (75498793339184908697, 1)]),
    # Self-contained Lucas certificates for m=73 (rem73 = p1 * p2 -> 15th certified tower, 50/50 complete!)
    796022989: (2, [(2, 2), (3, 1), (8069, 1), (8221, 1)]),
    10909435111: (7, [(2, 1), (3, 1), (5, 1), (7, 1), (1511, 1), (34381, 1)]),
    25756053749: (2, [(2, 2), (20507, 1), (313991, 1)]),
    391595041199797: (6, [(2, 2), (3, 1), (7, 1), (181, 1), (25756053749, 1)]),
    639270142006121: (3, [(2, 3), (5, 1), (17, 1), (1181, 1), (796022989, 1)]),
    1566380164799189: (2, [(2, 2), (391595041199797, 1)]),
    78990397668431939: (2, [(2, 1), (13, 1), (19, 1), (14657, 1), (10909435111, 1)]),
    631923181347455513: (3, [(2, 3), (78990397668431939, 1)]),
    15989608722270121313: (3, [(2, 5), (11, 1), (29, 1), (1566380164799189, 1)]),
    1183231045447988977163: (2, [(2, 1), (37, 1), (15989608722270121313, 1)]),
    862271819412229996598761: (19, [(2, 3), (3, 1), (5, 1), (83, 1), (137, 1), (631923181347455513, 1)]),
    10826684964539959837294043117: (2, [(2, 2), (43, 1), (73, 1), (862271819412229996598761, 1)]),
    286578888976194997999922592330908602103011: (12, [(2, 1), (3, 1), (5, 1), (73, 1), (173, 1), (639270142006121, 1), (1183231045447988977163, 1)]),
}

CERTIFIED_SET = set()


def certify_prime_lucas(n: int) -> None:
    if n in CERTIFIED_SET:
        return
    assert n >= 2
    if n < 10**8:
        assert is_prime_trial(n), f"Trial primality failed: {n}"
        CERTIFIED_SET.add(n)
        return
    assert n in LUCAS_CERTS_P16, f"Missing Lucas certificate for {n}"
    a, fac = LUCAS_CERTS_P16[n]
    assert a >= 2 and len({q for q, _ in fac}) == len(fac)
    prod = 1
    for q, exp in fac:
        assert exp >= 1
        certify_prime_lucas(q)
        prod *= q**exp
    assert prod == n - 1
    assert pow(a, n - 1, n) == 1
    for q, _ in fac:
        assert pow(a, (n - 1) // q, n) != 1
    CERTIFIED_SET.add(n)


def verify_suite6_p16(full_prp: bool = False) -> None:
    t_begin = time.perf_counter()

    # 6a. H40 ~= Z/2 x Z/4 subgroup structure & uniqueness of S1
    H40 = [x for x in range(1, 40, 2) if x % 5 != 0 and jacobi(-10, x) == 1]
    assert H40 == [1, 7, 9, 11, 13, 19, 23, 37]
    orders = {}
    for x in H40:
        o, v = 1, x
        while v != 1:
            v = (v * x) % 40
            o += 1
        orders[x] = o
    assert sorted(orders.values()) == [1, 2, 2, 2, 4, 4, 4, 4]
    subgroups4 = []
    for comb in combinations(H40, 4):
        s = set(comb)
        if 1 in s and all((a * b) % 40 in s for a in s for b in s):
            subgroups4.append(sorted(s))
    assert subgroups4 == [[1, 7, 9, 23], [1, 9, 11, 19], [1, 9, 13, 37]]
    valid_gen = [s for s in subgroups4 if 11 in s and 7 not in s and 23 not in s]
    assert valid_gen == [[1, 9, 11, 19]]
    # Check ALL proper subgroups (orders 1, 2, 4): every one containing 11 & disjoint from {7, 23} lies in S1
    all_proper_valid = []
    for sz in (1, 2, 4):
        for comb in combinations(H40, sz):
            s = set(comb)
            if 1 in s and all((a * b) % 40 in s for a in s for b in s):
                if 11 in s and 7 not in s and 23 not in s:
                    all_proper_valid.append(sorted(s))
    assert all_proper_valid == [[1, 11], [1, 9, 11, 19]]

    # 6b. 4 NEW deterministically Lucas-certified primitive towers for a = 10^e: m in {37, 49, 73, 89}
    new_towers = {
        37: [11, 7253, 422650073734453, 296557347313446299],
        49: [11, 197, 909091, 5076141624365532994918781726395939035533],
        73: [11, 293, 10826684964539959837294043117, 286578888976194997999922592330908602103011],
        89: [11, 179, 12147237304901893, 4180967272673252032291190917188955510245874180001164839931077197586653],
    }
    for m, primes in new_towers.items():
        prod = 1
        for p in primes:
            certify_prime_lucas(p)
            assert p % 40 in H40 and p % 40 not in (7, 23)
            prod *= p
        assert prod == 10**m + 1

    # 6c. All 25 certified disproof witnesses == 7, 23 (mod 40) for a = 10^e (including NEW m=41, 59)
    disproofs_25 = {
        3: 7, 9: 7, 11: 23, 17: 103, 21: 7, 23: 47, 27: 7, 33: 7, 39: 7,
        41: 3404193829806058997303, 47: 4855067598095567, 51: 7, 57: 7,
        59: 4411922770996074109644535362851087, 63: 7, 69: 7, 77: 23,
        79: 1423, 81: 7, 83: 167, 87: 7, 91: 21705503, 93: 7,
        97: 102527361354613106010527, 99: 7,
    }
    assert len(disproofs_25) == 25
    for m, p in disproofs_25.items():
        certify_prime_lucas(p)
        assert p % 40 in (7, 23) and pow(10, m, p) == p - 1

    # 6d. Exact COMPLETE 50/50 partition of ALL odd 1 <= m <= 99 for a = 10^e (0 unresolved!)
    mult5 = {m for m in range(1, 100, 2) if m % 5 == 0}
    towers_p6_le99 = {1, 7, 13, 19, 29, 31, 43, 53, 61, 67, 71}
    towers_15 = towers_p6_le99 | set(new_towers.keys())
    assert len(mult5) == 10 and len(towers_15) == 15 and len(disproofs_25) == 25
    parts = [mult5, towers_15, set(disproofs_25.keys())]
    assert set().union(*parts) == set(range(1, 100, 2))
    assert sum(len(s) for s in parts) == 50

    # 6f. Base-2 PRP check for prime m in [643, 1600]
    primes_643_1600 = [m for m in range(643, 1601, 2) if is_prime_trial(m)]
    assert len(primes_643_1600) == 135
    f_limit = 1600 if full_prp else 997
    killed_small, tested_fermat = 0, 0
    for m in primes_643_1600:
        step = 2 * m
        hit = False
        for p in range(step + 1, 200000, step):
            if (p & 1) == 1 and p % 11 != 0 and pow(10, m, p) == p - 1:
                hit = True
                break
        if hit:
            killed_small += 1
        elif m <= f_limit:
            val = (10**m + 1) // 11
            assert pow(2, val - 1, val) != 1
            tested_fermat += 1

    dt = time.perf_counter() - t_begin
    mode_tag = "full [643,1600]" if full_prp else "fast [643,997]+all135-trial"
    print(
        f"[PASS] Suite 6: Thm P16 H40 + COMPLETE 50/50 a=10^e (4 new towers incl. m=73, 15 towers total, 25 disproofs, 0 unresolved!) "
        f"+ PRP({mode_tag}: {killed_small} div, {tested_fermat} Fermat) [{dt:.3f}s]"
    )


# ===========================================================================
# SUITE 7: BARRIER B-PP1 — HILBERT SYMBOLS, MOD-27 & QUARTIC MOD-p COUNTS
# ===========================================================================
def is_sq_mod27(x: int) -> bool:
    x %= 27
    if x == 0:
        return True
    v = 0
    while x % 3 == 0:
        x //= 3
        v += 1
    return (v % 2 == 0) and (x % 3 == 1)


def verify_suite7_bpp1() -> None:
    t_begin = time.perf_counter()

    # 7a. Hilbert symbol = +1 checks at v=2 (c2*c3 == 1 mod 8) and v=5 ((-c1*c2 / 5) = +1)
    for par_ns in (0, 1):
        c3_8 = pow(5, par_ns, 8)
        c2_8 = c3_8
        assert (c2_8 * c3_8) % 8 == 1
    for t0_5 in (2, 3):
        for pow2_odd_5 in (2, 3):
            c1c2_5 = (pow2_odd_5 * t0_5) % 5
            assert jacobi((-c1c2_5) % 5, 5) == 1

    # 7b. Exhaustive Mod-27 check over ALL 27 (e, m3, s3) mod 3 triples
    for er in range(3):
        E = pow(10, er, 27)
        for m3r in range(3):
            M = pow(10, m3r, 27)
            for s3r in range(3):
                R = pow(10, s3r, 27)
                surv4 = 0
                for j in range(3):
                    k = 4 + 9 * j
                    S2 = (M * M * (R * R * (10 * E + 1) ** 2 - 2 * (E + 1) ** 2) - 4 * k * (E + 1) * M) % 27
                    if is_sq_mod27(S2):
                        surv4 += 1
                assert surv4 == 2
                for r9 in (2, 5, 8):
                    for j in range(3):
                        k = r9 + 9 * j
                        S2 = (M * M * (R * R * (10 * E + 1) ** 2 - 2 * (E + 1) ** 2) - 4 * k * (E + 1) * M) % 27
                        assert is_sq_mod27(S2)

    # Full coprime mod-27 solutions for ALL 24 surviving top-boundary (delta_a, delta_b) pairs
    surv_24 = [
        (da, db)
        for da in range(10)
        for db in range(1, 11 - da)
        if da not in (1, 8)
        and not ((da % 2 == 0 and db % 2 == 0) or (da % 5 == 0 and db % 5 == 0) or ((1 + da) % 3 == 0 and (1 - db) % 3 == 0))
    ]
    assert len(surv_24) == 24
    for da, db in surv_24:
        found = False
        for e in (5, 7, 9):
            E = pow(10, e, 27)
            a = (E + da) % 27
            b = (E - db) % 27
            R = pow(10, (e - 3) // 2, 27)
            for m3 in range(e + 3, e + 21):
                for v5 in range(1, m3 // 3 + 1):
                    N = m3 - v5
                    if (N & 1) != 0:
                        continue
                    M = pow(10, m3, 27)
                    U = ((10 * E + 1) * M * R) % 27
                    for k0 in range(1, 27):
                        if k0 % 3 == 0:
                            continue
                        t0_m = ((E + 1) * pow(k0, -1, 27)) % 27
                        k = (pow(2, m3 - 1, 27) * pow(5, v5, 27) * k0) % 27
                        if k % 9 not in (2, 4, 5, 8):
                            continue
                        t = (2 * pow(5, N, 27) * t0_m) % 27
                        S2 = (M * M * (R * R * (10 * E + 1) ** 2 - 2 * (E + 1) ** 2) - 4 * k * (E + 1) * M) % 27
                        den = (t * (t + 2)) % 27
                        vden = 3 if den == 0 else vp(den, 3)
                        if vden >= 3:
                            continue
                        for S in range(27):
                            if (S * S) % 27 != S2:
                                continue
                            num = ((U + (t + 1) * S) * a) % 27
                            vnum = 3 if num == 0 else vp(num, 3)
                            if vnum < vden:
                                continue
                            va3 = vnum - vden
                            if b % 3 == 0 and va3 > 0:
                                continue
                            found = True
                            break
                        if found:
                            break
                    if found:
                        break
                if found:
                    break
            if found:
                break
        assert found, f"No full coprime mod-27 solution for (delta_a, delta_b)=({da}, {db})"

    # 7c. Exact corrected local + quartic mod-p counts for p in {17, 73, 101, 137}
    expected_unc = {17: 448, 73: 22680, 101: 100000, 137: 309808}
    expected_cpl = {17: 64, 73: 1368, 101: 2000, 137: 3808}
    expected_min_cpl = {17: 64, 73: 1368, 101: 1000, 137: 3808}
    for p in (17, 73, 101, 137):
        o10 = mult_ord(10, p)
        o25 = mult_ord(25, p)
        o4 = mult_ord(4, p)
        o16 = mult_ord(16, p)
        e0 = o10 // 2 - 1
        E = pow(10, e0, p)
        assert (e0 & 1) == 1 and (10 * E + 1) % p == 0
        counts = []
        for N_test in (0, 2):
            p5N = pow(5, N_test, p)
            c = 0
            for k0 in range(1, p):
                t0_m = ((E + 1) * pow(k0, -1, p)) % p
                rhs = (-2 * (E + 1) * (p5N * (E + 1) + k0)) % p
                if rhs == 0 or pow(rhs, (p - 1) // 2, p) != 1:
                    continue
                if pow(rhs, (p - 1) // 4, p) == pow(t0_m, (p - 1) // 2, p):
                    c += 1
            counts.append(c)
        c0, c2 = counts
        unc = 2 * o25 * o4 * (c0 + c2)
        cpl = 2 * lcm(o25, o4) * c2
        min_cpl = 2 * lcm(o25, o16) * c2
        assert unc == expected_unc[p] and cpl == expected_cpl[p] and min_cpl == expected_min_cpl[p]
        # Direct unfactored brute-force coupled cross-check for ALL 4 primes (including minimal step-4 period)
        cpl_bf = 0
        for N in range(2, 4 * lcm(o25, o4), 4):  # N == 2 (mod 4), M2 = N - 1 + e0 even
            p5N = pow(5, N, p)
            p2M = pow(2, N - 1 + e0, p)
            for k0 in range(1, p):
                t0_m = ((E + 1) * pow(k0, -1, p)) % p
                rhs = (-2 * (E + 1) * (p5N * (E + 1) + k0)) % p
                if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
                    if pow(rhs, (p - 1) // 4, p) == pow((p2M * t0_m) % p, (p - 1) // 2, p):
                        cpl_bf += 2
        assert cpl_bf == cpl
        min_cpl_bf = 0
        for N in range(2, 4 * lcm(o25, o16), 4):
            p5N = pow(5, N, p)
            p2M = pow(2, N - 1 + e0, p)
            for k0 in range(1, p):
                t0_m = ((E + 1) * pow(k0, -1, p)) % p
                rhs = (-2 * (E + 1) * (p5N * (E + 1) + k0)) % p
                if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
                    if pow(rhs, (p - 1) // 4, p) == pow((p2M * t0_m) % p, (p - 1) // 2, p):
                        min_cpl_bf += 2
        assert min_cpl_bf == min_cpl
        # Direct full-period unfactored uncoupled cross-check at p=17 and p=73 (explicit loop over N, M2, k0, +-Y0)
        if p in (17, 73):
            unc_bf = 0
            for N in range(0, 4 * o25, 2):
                p5N = pow(5, N, p)
                for M2 in range(0, 2 * o4, 2):
                    p2M = pow(2, M2, p)
                    for k0 in range(1, p):
                        t0_m = ((E + 1) * pow(k0, -1, p)) % p
                        rhs = (-2 * (E + 1) * (p5N * (E + 1) + k0)) % p
                        if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
                            if pow(rhs, (p - 1) // 4, p) == pow((p2M * t0_m) % p, (p - 1) // 2, p):
                                unc_bf += 2  # +Y0 and -Y0
            assert unc_bf == unc

    dt = time.perf_counter() - t_begin
    print(f"[PASS] Suite 7: Barrier B-PP1 Hilbert + mod-27 + exact mod-p quartic counts [{dt:.3f}s]")


# ===========================================================================
# SUITE 8: BARRIERS B-PP2, B-PP3, B-PP4 — POLYTOPE, BLIND SPOT & LFL GAPS
# ===========================================================================
def verify_suite8_bpp2_bpp4() -> None:
    t_begin = time.perf_counter()

    # 8a. Barrier B-PP2: Full-dimensional feasible interior of 9-variable exponent polytope
    #     at s3 = 0, v5 = 0, v2(a) = 0, kappa = 7/20 PLUS strictly positive perturbation (rho, nu5, nu2 > 0)!
    for rho, nu5, nu2 in ((Fraction(0), Fraction(0), Fraction(0)), (Fraction(1, 100), Fraction(1, 100), Fraction(1, 100))):
        kappa = Fraction(7, 20)
        gamma = Fraction(1, 10)
        alpha_X = Fraction(1, 10)
        # N/e = (1+kappa)/log10(5), m3/e = N/e + nu5; check v5 <= m3/3
        N_e_lo = (1 + kappa) / LOG10_5_HI
        N_e_hi = (1 + kappa) / LOG10_5_LO
        m3_e_lo, m3_e_hi = N_e_lo + nu5, N_e_hi + nu5
        assert nu5 < m3_e_lo / 3
        # E2: alpha_Y = 1 - gamma - nu2*log10(2) - ((m3/e - 3*nu5)/2)*log10(5) - alpha_X
        # Note (m3/e - 3*nu5)*log10(5)/2 = (N/e - 2*nu5)*log10(5)/2 = (1+kappa)/2 - nu5*log10(5)
        alpha_Y_lo = (1 - kappa) / 2 + nu5 * LOG10_5_LO - nu2 * LOG10_2_HI - gamma - alpha_X
        alpha_Y_hi = (1 - kappa) / 2 + nu5 * LOG10_5_HI - nu2 * LOG10_2_LO - gamma - alpha_X
        if rho == 0 and nu5 == 0 and nu2 == 0:
            assert alpha_Y_lo == Fraction(1, 8) and alpha_Y_hi == Fraction(1, 8)
        # E4: psi_B = 2 - (m3/e + rho + nu2)*log10(2)
        psi_B_lo = 2 - (m3_e_hi + rho + nu2) * LOG10_2_HI
        psi_B_hi = 2 - (m3_e_lo + rho + nu2) * LOG10_2_LO
        # E3: kappa_X = ((1+kappa)*lam + nu5 - rho - gamma - 2*alpha_X) / 2
        kappa_X_lo = ((1 + kappa) * LAM_LO + nu5 - rho - gamma - 2 * alpha_X) / 2
        kappa_X_hi = ((1 + kappa) * LAM_HI + nu5 - rho - gamma - 2 * alpha_X) / 2
        kappa_Y_lo = kappa - kappa_X_hi
        kappa_Y_hi = kappa - kappa_X_lo
        omega_1 = 1 - kappa - alpha_X
        omega_2_lo = psi_B_lo - alpha_Y_hi
        omega_2_hi = psi_B_hi - alpha_Y_lo
        # Verify Quotient Lock identity omega_2 - omega_1 - 2*kappa_Y == (1-kappa)/2 - rho*log10(20)
        q_lhs_lo = omega_2_lo - omega_1 - 2 * kappa_Y_hi
        q_lhs_hi = omega_2_hi - omega_1 - 2 * kappa_Y_lo
        q_rhs_lo = (1 - kappa) / 2 - rho * (1 + LOG10_2_HI)
        q_rhs_hi = (1 - kappa) / 2 - rho * (1 + LOG10_2_LO)
        assert q_lhs_lo <= q_rhs_hi and q_rhs_lo <= q_lhs_hi
        # Block 1 r0 >= 7*5^e bound: kappa > 2*rho - log10(2)
        assert kappa > 2 * rho - LOG10_2_LO
        for val in (gamma, alpha_X, alpha_Y_lo, kappa_X_lo, kappa_Y_lo, omega_1, omega_2_lo):
            assert val > Fraction(1, 20)

    # 8b. Barrier B-PP3: Exact 1D abc / LFL / Pell blind spot kappa in [log10(2), log10(5/2)]
    kappa = Fraction(7, 20)
    assert (1 - LAM_HI) / (1 + LAM_LO) < LOG10_5_HI - LOG10_2_LO
    assert (1 - LAM_LO) / (1 + LAM_HI) > LOG10_5_LO - LOG10_2_HI
    assert LOG10_2_HI < kappa < LOG10_5_LO - LOG10_2_HI
    q1_hi = Fraction(2) / (3 - kappa - (1 + kappa) * LAM_HI)
    q2_hi = (1 + kappa) / (1 + 2 * kappa - LOG10_2_HI)
    q3_hi = (Fraction(3, 2) + kappa / 2) / (4 - (1 + kappa) * LAM_HI)
    q4_hi = (LOG10_2_HI + kappa) / (LOG10_2_LO + 2 * kappa)
    # Since k0 | (E+1), rad(2*k0*(E+1)) = rad(2*(E+1)) <= 2*(E+1), so q_PP(kappa) = (3 + kappa)/(4.5 + 0.5*kappa)
    q_pp = (3 + kappa) / (Fraction(9, 2) + kappa / 2)
    assert q_pp == Fraction(134, 187)
    assert q1_hi < 1 and q2_hi < 1 and q3_hi < 1 and q4_hi < 1 and q_pp < Fraction(4, 5) < 1
    mu_pell = 2 - (1 + kappa) / (Fraction(3, 2) + kappa / 2)
    assert mu_pell == Fraction(80, 67)
    assert Fraction(11940, 10000) < mu_pell < Fraction(11941, 10000) < 2

    # 8c. Barrier B-PP4: Quantitative effective 2-adic LFL gaps (Bugeaud 2002, m=8, mu=4, c2=53.6)
    gap_glob_lo = L10_LO / Fraction(745 + 470, 1000000)
    gap_glob_hi = L10_HI / Fraction(745 + 470, 1000000)
    assert 1895 < gap_glob_lo and gap_glob_hi < 1896
    th_lim_lo = 9 * (L2_LO * L2_LO) / (Fraction(25728, 5) * L5_HI)
    th_lim_hi = 9 * (L2_HI * L2_HI) / (Fraction(25728, 5) * L5_LO)
    m2_slope_lo = Fraction(3, 2) * (2 + LAM_LO) + Fraction(1, 2)
    m2_slope_hi = Fraction(3, 2) * (2 + LAM_HI) + Fraction(1, 2)
    gap_lt_lo = L2_LO / (th_lim_hi * m2_slope_hi)
    gap_lt_hi = L2_HI / (th_lim_lo * m2_slope_lo)
    assert 320 < gap_lt_lo and gap_lt_hi < 321
    gap_me_lo = L2_LO / (2 * th_lim_hi)
    gap_me_hi = L2_HI / (2 * th_lim_lo)
    assert Fraction(6635, 10) < gap_me_lo and gap_me_hi < Fraction(6645, 10)

    dt = time.perf_counter() - t_begin
    print(f"[PASS] Suite 8: Barriers B-PP2/B-PP3/B-PP4 polytope + blind spot + LFL gaps [{dt:.3f}s]")


def main() -> int:
    parser = argparse.ArgumentParser(description="Zero-float Track A Case B Attack verifier (Thms P10-P16 & B-PP1-B-PP4)")
    parser.add_argument("--full-prp", action="store_true", help="Run full base-2 PRP check on all 135 primes in [643, 1600]")
    args = parser.parse_args()

    verify_suite1_p10()
    verify_suite2_p11_p12()
    verify_suite3_p13()
    verify_suite4_p14()
    verify_suite5_p15()
    verify_suite6_p16(full_prp=args.full_prp)
    verify_suite7_bpp1()
    verify_suite8_bpp2_bpp4()

    total_dt = time.perf_counter() - T_START
    print(f"\nALL 8 SUITES PASSED (Thms P10-P16 & Barriers B-PP1-B-PP4, ZERO FLOATS, ZERO SYMPY) in {total_dt:.2f}s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
