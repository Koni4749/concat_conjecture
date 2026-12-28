"""Standalone verification script for `docs/CONDITIONAL_BOUNDS.md`.

Uses Python 3.10+ standard library only (no external dependencies).
Kept separate from `verify/run_all.py` because Sections 2-6 verify floating-point
analytic/conditional benchmark bounds rather than zero-float unconditional certificates.

Checks:
  1. Unconditional proportional-prefix b-elimination identity (PP) via exact Fractions.
  2. Exact {2,5}-gcd S^2 3-term abc global failure and Case B auxiliary abc thresholds.
  3. Unramified z_1 contact-to-height ratios (finite-only and including infinity).
  4. Case B cyclotomic Kummer ATG bounds (d = 6, 12, 30) and global variational floors.
  5. One-digit prefix Thm R3-C* ATG bounds (d = 30 explicit + global optimum d = 60)
     and refutation of adding p = 5 [0:1] to eps_g = +-1 layers.
  6. Dec 11 Theorem 3.1(iii) threshold scales H >= 900 * xi * exp(399 * xi).
"""
from fractions import Fraction
import math

LOG2 = math.log(2)
LOG3 = math.log(3)
LOG5 = math.log(5)
LOG10 = math.log(10)
LOG10_2 = LOG2 / LOG10
LOG10_5 = LOG5 / LOG10
LOG5_2 = LOG2 / LOG5
GAMMA_EULER = 0.5772156649015329
GAMMA0 = GAMMA_EULER + math.log(2 * math.pi)


def phi(n: int) -> int:
    res, p, t = n, 2, n
    while p * p <= t:
        if t % p == 0:
            while t % p == 0:
                t //= p
            res -= res // p
        p += 1
    if t > 1:
        res -= res // t
    return res


def check_pp_identity() -> None:
    # Exact polynomial verification over Q via dense tensor grid (degree <= 2 in each variable).
    for t in (1, 2, 5):
        for k in (1, 3, 7):
            for a in (1, 2, 4):
                for U in (10, 23, 41):
                    for H in (3, 9, 17):
                        a3 = (t + 1) * H - U * a
                        lhs = a3 * a3 + 2 * k * k * a * a - H * H
                        rhs = t * (t + 2) * H * H - 2 * (t + 1) * U * a * H + (U * U + 2 * k * k) * a * a
                        assert lhs == rhs
                    # Discriminant identity: ((t+1)U a)^2 - t(t+2)(U^2+2k^2)a^2 == a^2*(U^2 - 2 t(t+2) k^2)
                    disc = ((t + 1) * U * a) ** 2 - t * (t + 2) * (U * U + 2 * k * k) * a * a
                    assert disc == a * a * (U * U - 2 * t * (t + 2) * k * k)

    # Exact verification of a3/a = ((t+1)S + U) / (t(t+2)) on Pythagorean/discriminant-square samples
    for t in (1, 2, 3, 4):
        for k in (1, 2, 5):
            for S in (7, 13, 29):
                U2 = S * S + 2 * t * (t + 2) * k * k
                # Work with rational identity replacing U^2 by U2 (keep U symbolic as a + b*U)
                # H_plus = ((t+1)*U + S) / (t*(t+2)) (setting a = 1)
                denom = t * (t + 2)
                # a3_plus = (t+1)*H_plus - U = ((t+1)*S + ((t+1)^2 - t(t+2))*U) / (t(t+2)) = ((t+1)*S + U)/(t(t+2))
                assert (t + 1) ** 2 - t * (t + 2) == 1
                # Verify H_plus^2 - a3_plus^2 == 2*k^2 as (const + coeff*U) modulo U^2 = U2
                c0_H, c1_H = Fraction(S, denom), Fraction(t + 1, denom)
                c0_a, c1_a = Fraction((t + 1) * S, denom), Fraction(1, denom)
                const_part = (c0_H**2 + c1_H**2 * U2) - (c0_a**2 + c1_a**2 * U2)
                u_part = 2 * c0_H * c1_H - 2 * c0_a * c1_a
                assert const_part == 2 * k * k and u_part == 0

    # Exact verification of (PP): S^2 / M^2 == R^2*(10E+1)^2 - 2*(E+1)^2 - 4*(u/M)*(E+1)*k0
    for E in (10, 1000):
        for M in (10000, 100000):
            for R in (1, 10):
                for u in (1, 8, 25):
                    for k0 in (1, 3, 11):
                        k = u * k0
                        U = R * (10 * E + 1) * M
                        t = Fraction((E + 1) * M, k)
                        S2 = U * U - 2 * t * (t + 2) * k * k
                        y2 = R * R * (10 * E + 1) ** 2 - 2 * (E + 1) ** 2 - Fraction(4 * u * (E + 1) * k0, M)
                        assert S2 / (M * M) == y2
    print("[PASS] 1. Unconditional (PP) b-elimination identity verified exactly (Fraction)")


def check_pp_abc_and_contact() -> None:
    max_q_A = max(
        (3 + kappa + 2 * rho) / ((3 + kappa + 2 * rho) / 2 + 4.0)
        for kappa in (0.0, 0.5, 1.0)
        for rho in (0.0, 0.25, 0.5)
    )
    assert abs(max_q_A - 10 / 13) < 1e-12

    max_q_B = 0.0
    max_fin_B, max_tot_B = 0.0, 0.0
    for i in range(101):
        kappa = i / 100
        for j in range(51):
            rho = j / 100
            for f5 in (0.0, 1 / 6, 1 / 3):
                mu = (1 + kappa) / ((1 - f5) * LOG10_5)
                logC = 3 + kappa + 2 * rho * LOG10_5
                logRad = logC / 2 + 2.0 + max(0.0, 2.0 - (mu + rho) * LOG10_2)
                max_q_B = max(max_q_B, logC / logRad)

                h_z1 = logC / 2
                c_5 = (1 + kappa + 2 * rho * LOG10_5) / 2
                c_2 = (mu - rho) * LOG10_2
                c_inf = 2 * rho
                max_fin_B = max(max_fin_B, (c_5 + c_2) / h_z1)
                max_tot_B = max(max_tot_B, (c_5 + c_2 + c_inf) / h_z1)
    assert abs(max_q_B - 0.9576) < 1e-3 and max_q_B < 1.0
    print(f"[PASS] 2a. S^2 3-term abc global failure: Case A max={max_q_A:.4f} (<1), Case B max={max_q_B:.4f} (<1)")

    for name, f5, rho, exp_k, exp_q in [
        ("worst (f5=0, rho=0)", 0.0, 0.0, 0.39794, 1.7565),
        ("best (f5=1/3, rho=0.5)", 1 / 3, 0.5, 0.12361, 3.5877),
    ]:
        c = LOG5_2 / (1 - f5)
        k_crit = (1 - c - rho * LOG10_2) / (1 + c)
        mu1 = 2.0 / ((1 - f5) * LOG10_5)
        q_max = 2.0 / (2.0 - (mu1 + rho) * LOG10_2)
        assert abs(k_crit - exp_k) < 1e-4
        assert abs(q_max - exp_q) < 1e-3
        print(f"[PASS] 2b. Case B aux abc {name}: kappa_crit={k_crit:.5f}, q_max={q_max:.4f}")

    max_fin_A = max((1 + kappa + 2 * rho) / (3 + kappa + 2 * rho) for kappa in (0.0, 1.0) for rho in (0.0, 0.5))
    max_tot_A = max((1 + kappa + 6 * rho) / (3 + kappa + 2 * rho) for kappa in (0.0, 1.0) for rho in (0.0, 0.5))
    assert abs(max_fin_A - 0.6000) < 1e-4 and abs(max_tot_A - 1.0000) < 1e-4
    assert abs(max_fin_B - 1.1460) < 1e-3 and abs(max_tot_B - 1.4859) < 1e-3
    print(
        f"[PASS] 3. Unramified z1 contact/height ratios: "
        f"Case A {max_fin_A:.4f}/{max_tot_A:.4f}, Case B {max_fin_B:.4f}/{max_tot_B:.4f} (all < 2)"
    )


def check_case_b_kummer() -> None:
    # d = 6 (8 layers on [2/3, 4/3))
    R6 = 3 / 4
    J6 = 1 / 4 + 0.5 * math.log(9 / 8)
    lhs6 = J6 / R6 - LOG2 / (8 * R6)
    D_E_tight = LOG2 + 1.5 * LOG3 + (5 / 6) * LOG5
    D_E_cons = LOG2 + 2.0 * LOG3 + (5 / 6) * LOG5
    const6_tight = 0.5 * LOG2 + 2 * (2 * LOG2 - GAMMA0) + 4 * D_E_tight + lhs6 * 10 * LOG2
    const6_cons = 0.5 * LOG2 + 2 * (2 * LOG2 - GAMMA0) + 4 * D_E_cons + lhs6 * 10 * LOG2
    mu_best = 3.0 / LOG10_5
    hx_best = (1 / 3) * LOG10
    W_best = (mu_best + 0.5) * LOG2
    margin6 = lhs6 * W_best - hx_best
    e6_tight, e6_cons = const6_tight / margin6, const6_cons / margin6
    e6_p5_tight = (const6_tight + lhs6 * 8 * LOG5) / (lhs6 * (W_best + (1 / 3) * LOG10) - hx_best)
    e6_p5_cons = (const6_cons + lhs6 * 8 * LOG5) / (lhs6 * (W_best + (1 / 3) * LOG10) - hx_best)
    assert 69 < e6_tight < 71 and 79 < e6_cons < 81
    assert 42 < e6_p5_tight < 43 and 47 < e6_p5_cons < 48

    # d = 12 (3 layers)
    a12 = [9 / 50, 1 / 2, 37 / 50]
    R12_i = [1 / a - 1 / (2 - a) for a in a12]
    J12_i = [1 - 1 / (2 - a) - 0.5 * math.log(a * (2 - a)) for a in a12]
    R12, J12 = sum(R12_i), sum(J12_i)
    B12_B = (11 / 12) * R12_i[1] + R12_i[2]

    def m12(kappa: float) -> float:
        mu = (1 + kappa) / ((2 / 3) * LOG10_5)
        return (J12 - LOG2) * (mu + 0.5) * LOG2 - R12 * (2 / 12) * LOG10 - B12_B * (1 - kappa) * LOG10

    assert m12(0.860) < 0 < m12(0.861)
    assert abs(10000 / m12(0.90) - 44706) < 20 and abs(10000 / m12(1.00) - 12701) < 20

    # d = 30 (11 layers)
    a30 = [0.28, 0.39, 0.39, 0.50, 0.50, 0.61, 0.61, 0.72, 0.72, 0.83, 0.83]
    R30 = sum(1 / a - 1 / (2 - a) for a in a30)
    J30 = sum(1 - 1 / (2 - a) - 0.5 * math.log(a * (2 - a)) for a in a30)
    B30 = sum((i // 2) * (1 / a - 1 / (2 - a)) for i, a in enumerate(a30, 1))

    def m30(kappa: float, f5: float, rho: float) -> float:
        mu = (1 + kappa) / ((1 - f5) * LOG10_5)
        return (J30 - 2 * LOG2) * (mu + rho) * LOG2 - R30 * (2 / 30) * LOG10 - B30 * (1 - kappa) * LOG10

    assert abs(40000 / m30(0.95, 0.0, 0.0) - 29161) < 20
    assert abs(40000 / m30(1.00, 0.0, 0.0) - 9553) < 20
    assert abs(40000 / m30(0.90, 1 / 3, 0.5) - 15366) < 20
    assert abs(40000 / m30(1.00, 1 / 3, 0.5) - 4768) < 20

    # Global variational floor across cyclotomic d and all (N, a_1..a_N)
    def min_kappa_for_d(d: int, f5: float, rho: float):
        target = (phi(d) / 4.0) * LOG2

        def surplus(kappa: float) -> float:
            mu = (1.0 + kappa) / ((1.0 - f5) * LOG10_5)
            W2 = (mu + rho) * LOG2
            total = 0.0
            for i in range(1, 500):
                b_i = (i // 2) - (1.0 / d if i % 2 == 0 else 0.0)
                c_i = ((2.0 / d) + b_i * (1.0 - kappa)) * LOG10 / W2
                if c_i >= 0.5:
                    break
                a = 2.0 * c_i
                R = 1 / a - 1 / (2 - a)
                J = 1 - 1 / (2 - a) - 0.5 * math.log(a * (2 - a))
                val = J - c_i * R
                if val <= 0:
                    break
                total += val
            return total - target

        if surplus(1.0) <= 0:
            return None
        lo, hi = 0.0, 1.0
        for _ in range(60):
            mid = (lo + hi) / 2
            if surplus(mid) > 0:
                hi = mid
            else:
                lo = mid
        return hi

    ds = [6, 8, 10, 12, 14, 18, 20, 24, 30, 36, 42, 60, 120]
    best_floor = min(k for d in ds if (k := min_kappa_for_d(d, 1 / 3, 0.5)) is not None)
    worst_floor = min(k for d in ds if (k := min_kappa_for_d(d, 0.0, 0.0)) is not None)
    assert abs(best_floor - 0.8049) < 1e-3 and abs(worst_floor - 0.9154) < 1e-3
    print(
        f"[PASS] 4. Case B Kummer ATG: d=6 e<={e6_tight:.1f}..{e6_cons:.1f} "
        f"(p=5: {e6_p5_tight:.1f}..{e6_p5_cons:.1f}), global floor best>{best_floor:.4f} / worst>{worst_floor:.4f}"
    )


def check_r3c_star_atg() -> None:
    a30 = [0.28, 0.39, 0.39, 0.50, 0.50, 0.61, 0.61, 0.72, 0.72, 0.83, 0.83]
    R30 = sum(1 / a - 1 / (2 - a) for a in a30)
    J30 = sum(1 - 1 / (2 - a) - 0.5 * math.log(a * (2 - a)) for a in a30)
    B30 = sum((i // 2) * (1 / a - 1 / (2 - a)) for i, a in enumerate(a30, 1))

    coeff_m = (J30 - 2 * LOG2) * LOG2 - (R30 / 30) * 2 * LOG5
    coeff_u = (R30 / 30) + B30
    const_add = 40000 + (R30 / 30) * 3 * LOG5 + B30 * math.log(374625) + (J30 - 2 * LOG2) * 21 * LOG2
    breakeven = const_add / coeff_m
    assert 53800 < breakeven < 53801

    base_100k = 4 * math.exp(-(coeff_m * 100000 - const_add) / (coeff_u * 100000))
    base_400k = 4 * math.exp(-(coeff_m * 400000 - const_add) / (coeff_u * 400000))
    base_inf = 4 * math.exp(-coeff_m / coeff_u)
    assert abs(base_100k - 3.9416) < 1e-3
    assert abs(base_400k - 3.8912) < 1e-3
    assert abs(base_inf - 3.8746) < 1e-3

    # Refutation of eps_g = +1 only + p = 5 [0:1]
    margin_pos_with5 = (J30 - 4 * LOG2) * (LOG2 + 2 * LOG5 / 30) - (R30 / 30) * 2 * LOG5
    assert margin_pos_with5 < 0

    def opt_theta_for_d(d: int) -> float:
        target = (phi(d) / 4.0) * LOG2

        def surplus(theta: float) -> float:
            total = 0.0
            for i in range(1, 500):
                b_i = (i // 2) - (1.0 / d if i % 2 == 0 else 0.0)
                c_i = ((2 * LOG5 + theta) / d + b_i * theta) / LOG2
                if c_i >= 0.5:
                    break
                a = 2.0 * c_i
                R = 1 / a - 1 / (2 - a)
                J = 1 - 1 / (2 - a) - 0.5 * math.log(a * (2 - a))
                val = J - c_i * R
                if val <= 0:
                    break
                total += val
            return total - target

        if surplus(0.0) <= 0:
            return 0.0
        lo, hi = 0.0, 2.0
        for _ in range(60):
            mid = (lo + hi) / 2
            if surplus(mid) > 0:
                lo = mid
            else:
                hi = mid
        return min(lo, d * LOG2 / 2 - 2 * LOG5)

    ds = [12, 18, 20, 24, 30, 36, 42, 48, 60, 72, 84, 90, 120, 180, 210, 360, 420, 2520]
    best_d, best_th = max(((d, opt_theta_for_d(d)) for d in ds), key=lambda kv: kv[1])
    best_base = 4 * math.exp(-best_th)
    assert best_d == 60 and abs(best_base - 3.8650) < 1e-3
    cut_pct = (math.log10(4) - math.log10(best_base)) / math.log10(4) * 100
    print(
        f"[PASS] 5. Thm R3-C* ATG: d=30 breakeven m>={math.ceil(breakeven)}, "
        f"asymp={base_inf:.4f}^m (p=5 margin={margin_pos_with5:.4f}<0); "
        f"global opt d={best_d} base={best_base:.4f}^m (trims {cut_pct:.2f}%)"
    )


def check_dec11_thresholds() -> None:
    for xi, exp_log10 in [(1, 176.24), (12, 2083.44), (160, 27730.52)]:
        log10_H = math.log10(900 * xi) + 399 * xi / LOG10
        assert abs(log10_H - exp_log10) < 0.05
    print("[PASS] 6. Dec 11 Thm 3.1(iii) scale thresholds H >= 10^{176.24, 2083.44, 27730.52}")


def main() -> None:
    check_pp_identity()
    check_pp_abc_and_contact()
    check_case_b_kummer()
    check_r3c_star_atg()
    check_dec11_thresholds()
    print("\nALL CONDITIONAL-BENCHMARK CHECKS PASSED.")


if __name__ == "__main__":
    main()
