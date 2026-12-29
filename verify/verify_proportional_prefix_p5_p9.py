"""
Standalone Exact Zero-Float Verification Script for Unconditional Breakthroughs:
  - docs/PROPORTIONAL_PREFIX.md (Theorems P5-P9)
  - docs/A2_M3_4_TIERD.md (Theorem A2-15 & Barriers)

Requirements satisfied:
  - Python stdlib ONLY (ZERO sympy, ZERO floats in any mathematical computation or assertion:
    uses strictly int and fractions.Fraction).
  - Runtime strictly < 5 seconds (single process).
  - 5 comprehensive verification suites:
      1. Exact integer verification of the (PP) b-elimination identity, +S root uniqueness,
         S^2 == k + 5 (mod 9), Case-A Theorem P5 Jacobi contradiction on odd e in [21, 43],
         and Case-B Lemma P5.2 5-adic valuation/unit lock.
      2. Deterministic recursive Lucas / BLS75 Theorem 5 primality certificate tree down to
         trial division (< 10^8) for ALL 13 infinite 5-power towers (m in {1, 7, 13, 19, 29,
         31, 43, 53, 61, 67, 71, 293, 641}), ALL 29 disproved odd m in [1, 99] (plus secondary
         m=97 factor p33), and ALL intermediate primes in Suite 3's FACS_3_35 table.
      3. Theorem P9 3-way zero-float closure of ALL 1 <= e <= 4,000 (Parts A, B, C -> 0
         survivors) + genuine planted synthetic-N self-tests exercising Part A (both small e=21
         and high e=3987), Part B (both e=39 and high e=2751), and Part C (both e=33 <60-bit
         and e=279 exercising the 60-bit slice) + naive brute-force cross-check on odd 3<=e<=35.
      4. Theorem P8 & P8b: exact Fraction interval-arithmetic verification of EVERY Bugeaud
         (2002) Thm 2 cutoff (4.88e-4, 5.21e-4, 3.93e-4, 4.40e-4, 4.70e-4, and all intermediate
         endpoints) and Bugeaud-Laurent (1996) Thm 4 (c=18) & Cor 1 (c=24) N-upper-bounds and
         monotonicity, exact integer check of e >= 4,001 => N >= 5,728, planted 128-bit
         self-tests, and exact 128-bit integer sweep over even N in [4,294, 4,003,000].
      5. Target 2 (Branch A2 m3 = 4 Tier D): single-source-of-truth exhaustive check of Theorem
         A2-15 across ALL 648 (b3 mod 27, c2 mod 27, a1) triples (v3 <= 5 and v3 <= 8) +
         multi-shift mod-81 lift zero-false-kill audit + 2/5-adic (J=0,1) & Disc_E(P) barriers.
"""
import time
from fractions import Fraction
from math import gcd, isqrt

T_START = time.perf_counter()


def vp(n: int, p: int) -> int:
    c = 0
    while n > 0 and n % p == 0:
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


# ===========================================================================
# SUITE 1: (PP) IDENTITY, +S UNIQUENESS, MOD-9 LOCK & THEOREM P5 (e in [21,43])
# ===========================================================================
def verify_suite1_pp_and_p5() -> None:
    t0 = time.perf_counter()

    # 1a. Exact algebraic verification of (PP) identity, +S sign, and S^2 == k + 5 (mod 9)
    #     across representative odd e in [21, 43] and concrete valid (m3, s3, k0, v2, v5, a)
    checked_identities = 0
    for e in (21, 23, 25, 29, 31, 37, 43):
        E = 10 ** e
        # 11 | (10^e + 1) for every odd e
        for k0 in (1, 11):
            assert (E + 1) % k0 == 0
            for m3 in (e + 3, e + 4):
                M = 10 ** m3
                for s3 in (0, 1, (e - 1) // 2):
                    R = 10 ** s3
                    U = (10 * E + 1) * M * R
                    for v2, v5 in ((0, 0), (1, 0), (2, 1), (m3 - 1, 0)):
                        k = (1 << v2) * (5 ** v5) * k0
                        assert ((E + 1) * M) % k == 0
                        t = ((E + 1) * M) // k
                        S2_a = U * U - 2 * t * (t + 2) * k * k
                        S2_b = M * M * (R * R * (10 * E + 1) ** 2 - 2 * (E + 1) ** 2) - 4 * k * (E + 1) * M
                        assert S2_a == S2_b and S2_a > 0
                        # Mod-9 identity: S^2 == k + 5 (mod 9)
                        assert (S2_a - (k + 5)) % 9 == 0
                        # +S uniqueness: 2*(t+1)^2*k^2 < U^2 whenever k < (250/247)*10^(m3-1-e)
                        if 247 * k < 250 * (10 ** (m3 - 1 - e)):
                            assert 2 * ((t + 1) * k) ** 2 < U * U
                        checked_identities += 1

    # Verify squares mod 9 lock: (k + 5) mod 9 in {0, 1, 4, 7} <=> k mod 9 in {2, 4, 5, 8}
    sq9 = {(x * x) % 9 for x in range(9)}
    allowed_k9 = {r for r in range(9) if (r + 5) % 9 in sq9}
    assert allowed_k9 == {2, 4, 5, 8}

    # 1b. Theorem P5 Case-A verification on EVERY odd e in [21, 43] (12 odd exponents):
    #     For every Case-A parameter tuple (e, m3, s3, v2, v5, k0) with k0 | (10^e + 1),
    #     k0 == 3 (mod 4), 0 <= v2 <= m3 // 3, 2 | (m3 + v2), 0 <= v5 <= m3 // 3:
    #     verify Universal Jacobi Lock (-10 / k0) == +1, exact v5(S^2) == m3 + v5,
    #     and exact contradiction between 5-adic (k0/5) == +1 and 2-adic k0 == 7 (mod 8)!
    p5_checks = 0
    # Use small prime factors of 10^e + 1 for odd e in [21, 43] (including 11 and any 3 mod 4 divisor)
    sample_divisors = {
        21: [7, 11, 7 * 13, 11 * 13, 7 * 127],
        23: [11, 47, 139, 11 * 47 * 139],
        25: [11, 11 * 251, 11 * 5051],
        27: [7, 11, 19, 7 * 13, 11 * 19 * 7],
        29: [11, 59],
        31: [11],
        33: [7, 11, 23, 7 * 11 * 23],
        35: [11, 11 * 9091],
        37: [11, 11 * 7253],
        39: [7, 11, 7 * 859, 11 * 859],
        41: [11],
        43: [11, 11 * 57009401],
    }
    for e in range(21, 44, 2):
        E = 10 ** e
        for k0 in sample_divisors[e]:
            if (E + 1) % k0 != 0 or k0 % 4 != 3:
                continue
            # Universal Jacobi Lock (-10 / k0) == +1
            assert jacobi(-10, k0) == 1
            assert jacobi(2, k0) * jacobi(k0, 5) == -1
            for m3 in (e + 3, e + 4, 2 * e, 3 * e + 1):
                M = 10 ** m3
                for s3 in (0, 1, (e - 1) // 2):
                    R = 10 ** s3
                    for v2 in (0, 1, 2, m3 // 3):
                        if (m3 + v2) % 2 != 0:
                            continue
                        for v5 in (0, 1, m3 // 3):
                            k = (1 << v2) * (5 ** v5) * k0
                            S2 = M * M * (R * R * (10 * E + 1) ** 2 - 2 * (E + 1) ** 2) - 4 * k * (E + 1) * M
                            assert S2 > 0
                            # Exact 5-adic valuation of S^2
                            v5_s2 = vp(S2, 5)
                            assert v5_s2 == m3 + v5
                            if v5_s2 % 2 != 0:
                                p5_checks += 1
                                continue
                            # 5-adic square requires (k0 / 5) == +1
                            u5 = (S2 // (5 ** v5_s2)) % 5
                            assert jacobi(u5, 5) == jacobi(k0, 5)
                            # Exact 2-adic valuation of S^2 (m3 >= 24 => Delta_2 >= 3 always!)
                            v2_s2 = vp(S2, 2)
                            assert v2_s2 == m3 + v2 + 2 and (v2_s2 % 2 == 0)
                            u2 = (S2 // (1 << v2_s2)) % 8
                            assert u2 == (-k0) % 8
                            # Cannot be BOTH a 5-adic square (jacobi(u5, 5) == +1) AND a 2-adic square (u2 == 1 mod 8)!
                            assert not (jacobi(u5, 5) == 1 and u2 == 1)
                            p5_checks += 1

    # Also verify Case-B Lemma P5.2 (v2 = m3 - 1 => m3 + v2 odd => (u5 / 5) == -(k0 / 5))
    p5_caseb_checks = 0
    for e in (21, 23, 29, 33, 37, 43):
        E = 10 ** e
        for k0 in sample_divisors[e]:
            if (E + 1) % k0 != 0 or k0 % 4 != 3:
                continue
            for m3 in (e + 3, e + 4):
                M = 10 ** m3
                v2 = m3 - 1
                for s3 in (0, 1):
                    R = 10 ** s3
                    for v5 in (0, 1):
                        if (m3 + v5) % 2 != 0:
                            continue
                        k = (1 << v2) * (5 ** v5) * k0
                        S2 = M * M * (R * R * (10 * E + 1) ** 2 - 2 * (E + 1) ** 2) - 4 * k * (E + 1) * M
                        v5_s2 = vp(S2, 5)
                        assert v5_s2 == m3 + v5
                        u5 = (S2 // (5 ** v5_s2)) % 5
                        assert jacobi(u5, 5) == -jacobi(k0, 5)
                        p5_caseb_checks += 1

    # Also verify the sole m3 = 6 boundary case (e, m3, v2, s3) = (3, 6, 2, 0): 100 < k < 25000/247 => k = 101 (odd)
    cands_3_6 = [k for k in range(101, 200) if 247 * k < 250 * 100]
    assert cands_3_6 == [101] and (cands_3_6[0] % 2 == 1)

    dt = time.perf_counter() - t0
    print(
        f"[PASS] Suite 1: (PP) identity ({checked_identities} checks) + Thm P5 Case-A ({p5_checks}) "
        f"& Case-B Lem P5.2 ({p5_caseb_checks}) [{dt:.3f}s]"
    )


# ===========================================================================
# SUITE 2: COMPLETE 69-NODE DETERMINISTIC PRIMALITY TREE (13 TOWERS + 29 DISPROVED)
# ===========================================================================
TRIAL_LIM = 10 ** 8

P293 = (10 ** 293 + 1) // 11
P641 = (10 ** 641 + 1) // 11
PHI320 = (10 ** 160 + 1) // (10 ** 32 + 1)
Q63 = 220570911719584988418416967066235137617654785163071758568514899

# 75 complete Lucas certificates (for every prime >= 10^8 in the entire recursive tree,
# including all 13 towers, all 29 disproved odd m <= 99, secondary m=97 factor p33, and Suite 3 FACS_3_35)
LUCAS_CERTS = {
    185264483: (2, [(2, 1), (13, 1), (139, 1), (51263, 1)]),
    199745771: (2, [(2, 1), (5, 1), (7, 1), (47, 1), (109, 1), (557, 1)]),
    265371653: (2, [(2, 2), (7, 2), (13, 1), (104149, 1)]),
    296533241: (3, [(2, 3), (5, 1), (7413331, 1)]),
    414341843: (2, [(2, 1), (607, 1), (341303, 1)]),
    593066483: (2, [(2, 1), (296533241, 1)]),
    599144041: (7, [(2, 3), (3, 4), (5, 1), (11, 1), (16811, 1)]),
    721858649: (3, [(2, 3), (7, 1), (1201, 1), (10733, 1)]),
    1058313049: (7, [(2, 3), (3, 1), (13, 1), (919, 1), (3691, 1)]),
    1702160813: (2, [(2, 2), (11, 1), (38685473, 1)]),
    2182600451: (2, [(2, 1), (5, 2), (43, 1), (1015163, 1)]),
    2848449179: (2, [(2, 1), (17, 1), (83777917, 1)]),
    2990884901: (2, [(2, 2), (5, 2), (61, 1), (490309, 1)]),
    3091702333: (5, [(2, 2), (3, 1), (1669, 1), (154369, 1)]),
    3465514229: (3, [(2, 2), (11, 1), (4259, 1), (18493, 1)]),
    3684106597: (2, [(2, 2), (3, 1), (139, 1), (2208697, 1)]),
    3737411113: (10, [(2, 3), (3, 1), (19, 1), (8196077, 1)]),
    5964848081: (6, [(2, 4), (5, 1), (59, 1), (163, 1), (7753, 1)]),
    6402421189: (2, [(2, 2), (3, 2), (43, 1), (1999, 1), (2069, 1)]),
    6931028459: (2, [(2, 1), (3465514229, 1)]),
    12171337159: (3, [(2, 1), (3, 1), (73, 1), (27788441, 1)]),
    14175966169: (11, [(2, 3), (3, 4), (7, 2), (13, 1), (61, 1), (563, 1)]),
    21993833369: (3, [(2, 3), (13, 1), (17, 1), (12439951, 1)]),
    28165825547: (2, [(2, 1), (151, 1), (167, 1), (558469, 1)]),
    34181390149: (10, [(2, 2), (3, 1), (2848449179, 1)]),
    64455323117: (2, [(2, 2), (53, 1), (67, 1), (101, 1), (179, 1), (251, 1)]),
    183411838171: (2, [(2, 1), (3, 2), (5, 1), (11, 1), (185264483, 1)]),
    213907579309: (2, [(2, 2), (3, 2), (61, 1), (173, 1), (563051, 1)]),
    947147262401: (3, [(2, 6), (5, 2), (83, 1), (373, 1), (19121, 1)]),
    9888937381879: (3, [(2, 1), (3, 1), (17, 1), (139, 1), (2017, 1), (345803, 1)]),
    10651621672051: (10, [(2, 1), (3, 1), (5, 2), (19, 1), (3737411113, 1)]),
    13350691154467: (2, [(2, 1), (3, 5), (347, 1), (79165873, 1)]),
    16692085818029: (2, [(2, 2), (73, 1), (15359, 1), (3721901, 1)]),
    51649655298889: (11, [(2, 3), (3, 1), (77491, 1), (27771857, 1)]),
    78875943472201: (13, [(2, 3), (3, 1), (5, 2), (7, 1), (313, 1), (59999957, 1)]),
    127819460064613: (2, [(2, 2), (3, 1), (10651621672051, 1)]),
    549797184491917: (2, [(2, 2), (3, 1), (23, 1), (3449, 1), (7247, 1), (79697, 1)]),
    834427406578561: (19, [(2, 7), (3, 1), (5, 1), (653, 1), (19267, 1), (34543, 1)]),
    1557912893099779: (3, [(2, 1), (3, 3), (41, 1), (191, 1), (3684106597, 1)]),
    4855067598095567: (5, [(2, 1), (47, 1), (51649655298889, 1)]),
    5774294197526381: (2, [(2, 2), (5, 1), (73, 1), (514247, 1), (7690849, 1)]),
    12147237304901893: (6, [(2, 2), (3, 2), (89, 1), (547, 1), (6931028459, 1)]),
    16283553545099189: (2, [(2, 2), (23, 1), (163, 1), (13577, 1), (79977889, 1)]),
    265212793249617641: (6, [(2, 3), (5, 1), (7, 1), (33629, 1), (28165825547, 1)]),
    332178066492018293: (2, [(2, 2), (7, 1), (13, 1), (4568693, 1), (199745771, 1)]),
    789316534652959903: (3, [(2, 1), (3, 1), (29, 1), (10948211, 1), (414341843, 1)]),
    909090909090909091: (22, [(2, 1), (3, 4), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (52579, 1), (333667, 1)]),
    1344628210313298373: (2, [(2, 2), (3, 1), (7, 1), (11, 1), (109, 1), (13350691154467, 1)]),
    1855193842151350117: (6, [(2, 2), (3, 1), (13, 1), (73, 1), (79, 1), (2879, 1), (9461, 1), (75707, 1)]),
    2670502781396266997: (2, [(2, 2), (41, 1), (16283553545099189, 1)]),
    4075208916023646679: (3, [(2, 1), (3, 1), (43, 1), (9279607, 1), (1702160813, 1)]),
    9437349167398113587: (2, [(2, 1), (83, 1), (5749, 1), (9888937381879, 1)]),
    75498793339184908697: (3, [(2, 3), (9437349167398113587, 1)]),
    174091288547375684131: (10, [(2, 1), (3, 1), (5, 1), (197233, 1), (972557, 1), (30252491, 1)]),
    181862762862516417119: (7, [(2, 1), (13451, 1), (1055881, 1), (6402421189, 1)]),
    279111236182688510789: (2, [(2, 2), (11, 1), (127, 1), (84220447, 1), (593066483, 1)]),
    774289694044492869011: (2, [(2, 1), (5, 1), (19, 1), (4075208916023646679, 1)]),
    1090805842068098677837: (2, [(2, 2), (3, 1), (7, 1), (31, 1), (59, 1), (69263, 1), (130027, 1), (788351, 1)]),
    1900381976777332243781: (2, [(2, 2), (5, 1), (13, 1), (34169717, 1), (213907579309, 1)]),
    21424249851315706031869: (2, [(2, 2), (3, 2), (7, 1), (11, 3), (41, 1), (1557912893099779, 1)]),
    102527361354613106010527: (5, [(2, 1), (7, 1), (97, 1), (75498793339184908697, 1)]),
    887335989374988827886607: (3, [(2, 1), (3, 1), (191, 1), (774289694044492869011, 1)]),
    7306116556571817748755241: (17, [(2, 3), (3, 1), (5, 1), (43, 1), (2777, 1), (3989, 1), (127819460064613, 1)]),
    19721061166646717498359681: (11, [(2, 7), (3, 1), (5, 1), (59, 1), (174091288547375684131, 1)]),
    154083204930662557781201849: (3, [(2, 3), (29, 1), (31, 1), (21424249851315706031869, 1)]),
    182202742802607835615596881: (3, [(2, 4), (5, 1), (73, 1), (36011, 1), (13441511, 1), (64455323117, 1)]),
    909090909090909090909090909091: (7, [(2, 1), (3, 3), (5, 1), (7, 1), (13, 1), (31, 1), (37, 1), (41, 1), (211, 1), (241, 1), (271, 1), (2161, 1), (9091, 1), (2906161, 1)]),
    323338434891034089173475790125293: (2, [(2, 2), (97, 1), (353, 1), (2990884901, 1), (789316534652959903, 1)]),
    349954396040122577928041596214187605761: (11, [(2, 8), (3, 2), (5, 1), (491, 1), (5449, 1), (34181390149, 1), (332178066492018293, 1)]),
    49207341634646326934001739482502131487446637: (2, [(2, 2), (3, 3), (7, 1), (23, 1), (41, 1), (73, 1), (79, 1), (269, 1), (7283, 1), (33592327, 1), (181862762862516417119, 1)]),
    7429963347115262691180683503991066009643087691: (2, [(2, 1), (3, 1), (5, 1), (279111236182688510789, 1), (887335989374988827886607, 1)]),
    9090909090909090909090909090909090909090909090909091: (2, [(2, 1), (3, 2), (5, 1), (53, 1), (79, 1), (101, 1), (521, 1), (859, 1), (265371653, 1), (1058313049, 1), (1900381976777332243781, 1)]),
    11205222530116836855321528257890437575145023592596037161: (3, [(2, 3), (5, 1), (7, 1), (11, 1), (23, 1), (61, 1), (349, 1), (7429963347115262691180683503991066009643087691, 1)]),
    31321069464181068355415209323405389541706979493156189716729115659: (2, [(2, 1), (71, 1), (Q63, 1)]),
    909090909090909090909090909090909090909090909090909090909090909091: (2, [(2, 1), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (23, 1), (37, 1), (67, 1), (4093, 1), (8779, 1), (21649, 1), (513239, 1), (599144041, 1), (183411838171, 1), (1344628210313298373, 1)]),
}

# 4 BLS75 Theorem 5 certificates (self-contained Lemma P6.3: F1 even, R1 odd, (F1+1)!|N, s < 2*F1+r-1, s==0 or r^2-8s != sq)
BLS75_CERTS = {
    P293: (3, [
        (2, 1), (3, 2), (5, 1), (101, 1), (293, 1), (5911541, 1),
        (12171337159, 1), (16692085818029, 1), (5774294197526381, 1),
        (1855193842151350117, 1), (182202742802607835615596881, 1),
        (49207341634646326934001739482502131487446637, 1),
    ]),
    PHI320: (41, [
        (2, 32), (5, 32), (3, 2), (11, 1), (17, 1), (73, 1), (101, 1),
        (137, 1), (353, 1), (449, 1), (641, 1), (1409, 1), (69857, 1), (5882353, 1),
    ]),
    P641: (3, [
        (2, 1), (5, 1), (3, 2), (41, 1), (271, 1), (9091, 1), (101, 1), (3541, 1), (27961, 1),
        (73, 1), (137, 1), (1676321, 1), (5964848081, 1), (17, 1), (5070721, 1), (5882353, 1),
        (19721061166646717498359681, 1), (353, 1), (449, 1), (641, 1), (1409, 1), (69857, 1),
        (1634881, 1), (18453761, 1), (947147262401, 1),
        (349954396040122577928041596214187605761, 1),
        (19841, 1), (976193, 1), (6187457, 1), (834427406578561, 1), (PHI320, 1),
    ]),
    Q63: (3, [(2, 1), (3, 4), (43, 1), (191, 1), (721858649, 1), (3091702333, 1)]),
}

TOWERS_13 = {
    1: [11],
    7: [11, 909091],
    13: [11, 859, 1058313049],
    19: [11, 909090909090909091],
    29: [11, 59, 154083204930662557781201849],
    31: [11, (10 ** 31 + 1) // 11],
    43: [11, 57009401, 2182600451, 7306116556571817748755241],
    53: [11, (10 ** 53 + 1) // 11],
    61: [11, 81131, 11205222530116836855321528257890437575145023592596037161],
    67: [11, (10 ** 67 + 1) // 11],
    71: [11, 290249, 31321069464181068355415209323405389541706979493156189716729115659],
    293: [11, P293],
    641: [11, P641],
}

DISPROVED_29 = {
    3: 7, 9: 7, 11: 23, 17: 103, 21: 7, 23: 47, 27: 7, 33: 7, 37: 7253, 39: 7,
    41: 2670502781396266997, 47: 4855067598095567, 49: 197, 51: 7, 57: 7,
    59: 1090805842068098677837, 63: 7, 69: 7, 73: 293, 77: 23, 79: 1423,
    81: 7, 83: 167, 87: 7, 89: 12147237304901893, 91: 21705503, 93: 7,
    97: 102527361354613106010527, 99: 7,
}


VERIFIED_PRIMES = set()


def certify_prime(n: int) -> None:
    if n in VERIFIED_PRIMES:
        return
    assert n >= 2, f"Not prime: {n}"
    if n < TRIAL_LIM:
        assert is_prime_trial(n), f"Trial primality failed: {n}"
        VERIFIED_PRIMES.add(n)
        return
    if n in LUCAS_CERTS:
        a, fac = LUCAS_CERTS[n]
        assert a >= 2 and len({q for q, _ in fac}) == len(fac)
        prod = 1
        for q, e in fac:
            assert e >= 1
            certify_prime(q)
            prod *= q ** e
        assert prod == n - 1, f"Lucas product mismatch for {n}"
        assert pow(a, n - 1, n) == 1, f"Fermat fail for {n}"
        for q, _ in fac:
            assert pow(a, (n - 1) // q, n) != 1, f"Lucas order fail for {n}, q={q}"
        VERIFIED_PRIMES.add(n)
        return
    if n in BLS75_CERTS:
        a, fac = BLS75_CERTS[n]
        assert (n & 1) == 1 and a >= 2 and len({q for q, _ in fac}) == len(fac)
        F1 = 1
        for q, e in fac:
            assert e >= 1
            certify_prime(q)
            F1 *= q ** e
        assert (n - 1) % F1 == 0
        R1 = (n - 1) // F1
        assert (F1 & 1) == 0 and (R1 & 1) == 1 and (n % (F1 + 1) != 0)
        s, r = divmod(R1, 2 * F1)
        assert s < 2 * F1 + r - 1
        if s > 0:
            disc = r * r - 8 * s
            assert disc < 0 or isqrt(disc) ** 2 != disc
        assert pow(a, n - 1, n) == 1
        for q, _ in fac:
            assert gcd(pow(a, (n - 1) // q, n) - 1, n) == 1
        VERIFIED_PRIMES.add(n)
        return
    raise AssertionError(f"Missing deterministic certificate for {n}")


def verify_suite2_towers_and_classification() -> None:
    t0 = time.perf_counter()

    # 2a. Verify all 13 certified infinite 5-power towers
    assert len(TOWERS_13) == 13
    for m, primes in TOWERS_13.items():
        prod = 1
        for p in primes:
            certify_prime(p)
            assert p % 5 in (1, 4), f"Tower m={m} prime {p} fails p mod 5 in (1,4)"
            prod *= p
        assert prod == 10 ** m + 1, f"Factorization mismatch for 10^{m} + 1"

    # 2b. Verify all 29 disproved odd m in [1, 99] and 100% partition of all 50 odd m in [1, 99]
    assert len(DISPROVED_29) == 29
    mult5 = [m for m in range(1, 100, 2) if m % 5 == 0]
    towers_le99 = [m for m in TOWERS_13 if m <= 99]
    assert len(mult5) == 10 and len(towers_le99) == 11
    all_50 = set(mult5) | set(towers_le99) | set(DISPROVED_29.keys())
    assert all_50 == set(range(1, 100, 2))
    assert len(set(mult5) & set(towers_le99)) == 0
    assert len(set(mult5) & set(DISPROVED_29)) == 0
    assert len(set(towers_le99) & set(DISPROVED_29)) == 0

    for m, p in DISPROVED_29.items():
        certify_prime(p)
        assert p % 5 in (2, 3), f"Disproved m={m}: p={p} not 2,3 mod 5"
        assert pow(10, m, p) == p - 1, f"Disproved m={m}: p={p} does not divide 10^{m}+1"

    # Also deterministically certify secondary p33 divisor of 10^97 + 1 (primality + divisibility + mod 5)
    p33 = 323338434891034089173475790125293
    certify_prime(p33)
    assert pow(10, 97, p33) == p33 - 1 and p33 % 5 == 3

    n_lucas_s2 = sum(1 for p in VERIFIED_PRIMES if p in LUCAS_CERTS)
    n_bls_s2 = sum(1 for p in VERIFIED_PRIMES if p in BLS75_CERTS)
    dt = time.perf_counter() - t0
    print(
        f"[PASS] Suite 2: 13 infinite 5-power towers + 50/50 odd m<=99 classification "
        f"({n_lucas_s2} Lucas + {n_bls_s2} BLS75 nodes, {len(VERIFIED_PRIMES)} primes) [{dt:.3f}s]"
    )


# ===========================================================================
# SUITE 3: THEOREM P9 3-WAY ZERO-FLOAT CLOSURE OF 1 <= e <= 4,000 + SELF-TESTS
# ===========================================================================
FACS_3_35 = {
    3: [(7, 1), (11, 1), (13, 1)],
    5: [(11, 1), (9091, 1)],
    7: [(11, 1), (909091, 1)],
    9: [(7, 1), (11, 1), (13, 1), (19, 1), (52579, 1)],
    11: [(11, 2), (23, 1), (4093, 1), (8779, 1)],
    13: [(11, 1), (859, 1), (1058313049, 1)],
    15: [(7, 1), (11, 1), (13, 1), (211, 1), (241, 1), (2161, 1), (9091, 1)],
    17: [(11, 1), (103, 1), (4013, 1), (21993833369, 1)],
    19: [(11, 1), (909090909090909091, 1)],
    21: [(7, 2), (11, 1), (13, 1), (127, 1), (2689, 1), (459691, 1), (909091, 1)],
    23: [(11, 1), (47, 1), (139, 1), (2531, 1), (549797184491917, 1)],
    25: [(11, 1), (251, 1), (5051, 1), (9091, 1), (78875943472201, 1)],
    27: [(7, 1), (11, 1), (13, 1), (19, 1), (52579, 1), (70541929, 1), (14175966169, 1)],
    29: [(11, 1), (59, 1), (154083204930662557781201849, 1)],
    31: [(11, 1), (909090909090909090909090909091, 1)],
    33: [(7, 1), (11, 2), (13, 1), (23, 1), (4093, 1), (8779, 1), (599144041, 1), (183411838171, 1)],
    35: [(11, 1), (9091, 1), (909091, 1), (4147571, 1), (265212793249617641, 1)],
}


def build_bl5(limit: int) -> list:
    bl5 = [0] * (limit + 1)
    p5 = 1
    for j in range(limit + 1):
        bl5[j] = p5.bit_length()
        p5 *= 5
    return bl5


def exact_check_candidate(e: int, N: int, k0: int, require_2adic: bool = True) -> bool:
    if e < 3 or (e & 1) == 0 or (N & 1) == 1 or k0 < 7:
        return False
    if k0 % 40 not in (7, 23):
        return False
    if pow(10, e, k0) != k0 - 1:
        return False
    C_num, C_den = (250, 247) if e == 3 else (5000, 4949)
    lhs = 5 ** (N - 1)
    mid = (10 ** e) * k0
    if not (lhs < mid and mid * C_den < C_num * lhs):
        return False
    if require_2adic:
        mod_e1 = 1 << (e + 1)
        if (pow(5, N, mod_e1) + k0) % mod_e1 != (1 << e):
            return False
        t0 = (10 ** e + 1) // k0
        if (pow(5, N, 1 << (N - 1)) * t0 + 1) % (1 << (N - 1)) != 0:
            return False
    return True


def sweep_part_a(N_lo: int, N_hi: int, bl5: list, E_max: int, rhs_val: int = -1, require_2adic: bool = True) -> list:
    """Part A (t0 <= k0): downward x25 sweep solving 5^N * t0 == rhs_val (mod 2^(N-1))."""
    mask = (1 << (N_hi - 1)) - 1
    r = (rhs_val * pow(5, -N_hi, 1 << (N_hi - 1))) & mask
    survivors = []
    for N in range(N_hi, N_lo - 1, -2):
        if r % 40 in (7, 23):
            if r.bit_length() <= (bl5[N - 1] + 3) // 3:
                # Reconstruct exact candidate odd e from 10^(2e) < 5^N * t0 < 10^(2e+1)
                # Pure-integer bit-length + exact power comparison (ZERO str(), immune to INT_MAX_STR_DIGITS!)
                prod_val = (5 ** N) * r
                e_guess = (prod_val.bit_length() * 30103) // 200000
                while e_guess > 0 and (10 ** (2 * e_guess)) > prod_val:
                    e_guess -= 1
                while (10 ** (2 * e_guess + 2)) <= prod_val:
                    e_guess += 1
                for e in (e_guess - 1, e_guess, e_guess + 1):
                    if 3 <= e < E_max and (e & 1) == 1 and pow(10, e, r) == r - 1:
                        k0 = (10 ** e + 1) // r
                        if exact_check_candidate(e, N, k0, require_2adic=require_2adic):
                            survivors.append((e, N, k0, r))
        mask >>= 2
        r = (r * 25) & mask
    return survivors


def sweep_part_b(N_lo: int, N_hi: int, bl5: list, E_max: int, V_init: int, require_2adic: bool = True) -> list:
    """Part B (k0 < t0 and k0 < 2^e): upward x25 sweep mod 2^(E_max+1)."""
    mask = (1 << (E_max + 1)) - 1
    V = V_init & mask
    survivors = []
    e_lo = 3
    e_hi = 3
    for N in range(N_lo, N_hi + 1, 2):
        if require_2adic:
            assert (V & 7) == 7
        while e_lo < E_max and (N - 1 - e_lo) >= 0 and 2 * e_lo < bl5[N - 1 - e_lo] - 1:
            e_lo += 2
        while e_hi + 2 < E_max and (N - 1 - (e_hi + 2)) >= 0 and (e_hi + 2) <= bl5[N - 1 - (e_hi + 2)] - 1:
            e_hi += 2
        if e_lo <= e_hi:
            s = bin(V)[2:]
            L = len(s)
            hi_idx = L - 1 - e_lo
            lo_idx = max(0, L - 1 - e_hi)
            if hi_idx >= 0:
                pos = s.find("1", lo_idx, hi_idx + 1)
                while pos != -1:
                    e = L - 1 - pos
                    if (e & 1) == 1:
                        bl = bl5[N - 1 - e] - e
                        pos2 = s.find("1", pos + 1)
                        k0_bl = (L - pos2) if pos2 != -1 else 0
                        if bl <= k0_bl <= bl + 1:
                            k0 = V & ((1 << e) - 1)
                            if k0 % 40 in (7, 23):
                                if exact_check_candidate(e, N, k0, require_2adic=require_2adic):
                                    survivors.append((e, N, k0))
                    pos = s.find("1", pos + 1, hi_idx + 1)
        V = (V * 25) & mask
    return survivors


def sweep_part_c(e_min: int, e_max: int, bl5: list, alpha_map: dict = None, require_2adic: bool = True) -> list:
    """Part C (2^e <= k0 <= isqrt(10^e + 1)): narrow-band upward x25 sweep of -5^N*(10^e+1) mod 2^(N-1)."""
    survivors = []
    N_lo = e_min + 1 if (e_min & 1) else e_min + 2
    if N_lo < 6:
        N_lo = 6
    N_hi = N_lo
    mask60 = (1 << 60) - 1
    for e in range(e_min, e_max + 1, 2):
        while N_lo - 1 - e < 0 or bl5[N_lo - 1 - e] < 2 * e:
            N_lo += 2
        if N_hi < N_lo:
            N_hi = N_lo
        while 2 * (bl5[N_hi + 1 - e] - 1) <= 3 * e + bl5[e] + 1:
            N_hi += 2
        assert N_lo - 1 - e >= 0 and N_hi >= N_lo
        mod_bits = N_hi - 1
        maskC = (1 << mod_bits) - 1
        p10e_p1 = (pow(10, e, 1 << mod_bits) + 1) & maskC
        alpha = 1 if (alpha_map is None or e not in alpha_map) else alpha_map[e]
        K = (-pow(5, N_lo, 1 << mod_bits) * p10e_p1 * alpha) & maskC
        for N in range(N_lo, N_hi + 1, 2):
            bl = bl5[N - 1 - e] - e
            if N - bl - 2 >= 60:
                if ((K >> (N - 61)) & mask60) == 0:
                    k0 = K & ((1 << (N - 1)) - 1)
                    if bl <= k0.bit_length() <= bl + 1 and k0 % 40 in (7, 23):
                        if exact_check_candidate(e, N, k0, require_2adic=require_2adic):
                            survivors.append((e, N, k0))
            else:
                k0 = K & ((1 << (N - 1)) - 1)
                if bl <= k0.bit_length() <= bl + 1 and k0 % 40 in (7, 23):
                    if exact_check_candidate(e, N, k0, require_2adic=require_2adic):
                        survivors.append((e, N, k0))
            K = (K * 25) & maskC
    return survivors


def verify_suite3_p9_and_selftests() -> None:
    t0 = time.perf_counter()
    E_MAX = 4000
    bl5 = build_bl5(12000)

    # 3a. Exact integer verification of N_max_A = 11,444 and N_max_B = 7,446 (ZERO floats!)
    # Part A upper bound: 5^(N-1) < 10^3999 * (10^3999 + 1) / 7
    # <=> 7 * 5^(N - 1 - 7998) < 2^7998 * (1 + 10^-3999)
    # Exact check at N = 11444: 7 * 5^(11443 - 7998) = 7 * 5^3445 > 2^7999 > 2^7998 * (1 + 10^-3999)!
    assert 7 * (5 ** (11443 - 7998)) > (1 << 7999)
    # Part B upper bound: 5^(N-1) < 20^3999 = 5^3999 * 2^7998 <=> 5^(N - 4000) < 2^7998
    assert 5 ** (7446 - 4000) > (1 << 7998)

    # 3b. Planted synthetic-N end-to-end self-tests for Parts A, B, and C (small + extreme/60-bit-slice)!
    # Planted Part A (small): e=21, N=58, t0=143
    eA, NA, t0A = 21, 58, 143
    k0A = (10 ** eA + 1) // t0A
    assert exact_check_candidate(eA, NA, k0A, require_2adic=False)
    rhs_A = (pow(5, NA, 1 << 79) * t0A) % (1 << 79)
    got_A = sweep_part_a(4, 80, bl5, 100, rhs_val=rhs_A, require_2adic=False)
    assert (eA, NA, k0A, t0A) in got_A, f"Planted Part A (small) missed: {got_A}"

    # Planted Part A (high e=3987, N=11408, t0=7; prod_val has 7,975 digits -> regression test for INT_MAX_STR_DIGITS!)
    eA2, NA2, t0A2 = 3987, 11408, 7
    k0A2 = (10 ** eA2 + 1) // t0A2
    assert exact_check_candidate(eA2, NA2, k0A2, require_2adic=False)
    rhs_A2 = (pow(5, NA2, 1 << (NA2 + 1)) * t0A2) % (1 << (NA2 + 1))
    got_A2 = sweep_part_a(NA2 - 2, NA2 + 2, bl5, E_MAX, rhs_val=rhs_A2, require_2adic=False)
    assert (eA2, NA2, k0A2, t0A2) in got_A2, f"Planted Part A (high e=3987) missed: {got_A2}"

    # Planted Part B (small): e=39, N=58, k0=7 (k0 < 2^39)
    eB, NB, k0B = 39, 58, 7
    assert exact_check_candidate(eB, NB, k0B, require_2adic=False)
    E_test_B = 60
    modB_t = 1 << (E_test_B + 1)
    V_target_B = k0B + (1 << eB)
    V_init_B = (V_target_B * pow(25, -((NB - 4) // 2), modB_t)) % modB_t
    got_B = sweep_part_b(4, 100, bl5, E_test_B, V_init=V_init_B, require_2adic=False)
    assert (eB, NB, k0B) in got_B, f"Planted Part B (small) missed: {got_B}"

    # Planted Part B (high e=2751, N=3938, k0=7 inside E_MAX=4000!)
    eB2, NB2, k0B2 = 2751, 3938, 7
    assert exact_check_candidate(eB2, NB2, k0B2, require_2adic=False)
    modB2 = 1 << (E_MAX + 1)
    V_init_B2 = ((k0B2 + (1 << eB2)) * pow(25, -1, modB2)) % modB2
    got_B2 = sweep_part_b(NB2 - 2, NB2 + 2, bl5, E_MAX, V_init=V_init_B2, require_2adic=False)
    assert (eB2, NB2, k0B2) in got_B2, f"Planted Part B (high e=2751) missed: {got_B2}"

    # Planted Part C (small, < 60-bit fallback branch): e=33, N=68, k0=68378511967207
    eC, NC, k0C = 33, 68, 68378511967207
    assert (1 << eC) <= k0C <= isqrt(10 ** eC + 1)
    assert exact_check_candidate(eC, NC, k0C, require_2adic=False)
    modC_t = 1 << 80
    denom_C = (-pow(5, NC, modC_t) * ((pow(10, eC, modC_t) + 1) % modC_t)) % modC_t
    alpha_C = (k0C * pow(denom_C, -1, modC_t)) % modC_t
    got_C = sweep_part_c(31, 35, bl5, alpha_map={eC: alpha_C}, require_2adic=False)
    assert (eC, NC, k0C) in got_C, f"Planted Part C (small) missed: {got_C}"

    # Planted Part C (60-bit slice branch!): e=279, N=532, k0=(10^93+1)//7 (N - bl - 2 = 223 >= 60!)
    eC2, NC2, k0C2 = 279, 532, (10 ** 93 + 1) // 7
    assert (1 << eC2) <= k0C2 <= isqrt(10 ** eC2 + 1)
    assert NC2 - (bl5[NC2 - 1 - eC2] - eC2) - 2 >= 60
    assert exact_check_candidate(eC2, NC2, k0C2, require_2adic=False)
    modC2 = 1 << (NC2 + 100)
    denom_C2 = (-pow(5, NC2, modC2) * ((pow(10, eC2, modC2) + 1) % modC2)) % modC2
    alpha_C2 = (k0C2 * pow(denom_C2, -1, modC2)) % modC2
    got_C2 = sweep_part_c(277, 281, bl5, alpha_map={eC2: alpha_C2}, require_2adic=False)
    assert (eC2, NC2, k0C2) in got_C2, f"Planted Part C (60-bit slice e=279) missed: {got_C2}"

    # 3c. Naive brute-force divisor cross-check on ALL odd 3 <= e <= 35 (all prime factors deterministically certified!)
    bf_window_hits = 0
    for e in range(3, 36, 2):
        fac = FACS_3_35[e]
        prod = 1
        for p, a in fac:
            certify_prime(p)
            prod *= p ** a
        assert prod == 10 ** e + 1
        divs = [1]
        for p, a in fac:
            divs = [d * (p ** i) for d in divs for i in range(a + 1)]
        C_num, C_den = (250, 247) if e == 3 else (5000, 4949)
        E = 10 ** e
        for k0 in divs:
            if k0 % 40 not in (7, 23):
                continue
            mid = E * k0
            # Locate exact even N with 5^(N-1) < mid < (C_num/C_den)*5^(N-1)
            # Using BL5: 5^(N-1) < mid => bl5[N-1] - 1 < mid.bit_length()
            n1 = max(3, ((mid.bit_length() - 1) * 3) // 7 - 2)
            if n1 % 2 == 0:
                n1 += 1
            while 5 ** (n1 + 2) < mid:
                n1 += 2
            for cand_n1 in (n1 - 2, n1, n1 + 2):
                if cand_n1 >= 3 and (cand_n1 & 1) == 1:
                    p5 = 5 ** cand_n1
                    if p5 < mid and mid * C_den < C_num * p5:
                        bf_window_hits += 1
                        assert not exact_check_candidate(e, cand_n1 + 1, k0, require_2adic=True)

    # 3d. Real Theorem P9 3-way closure of ALL 1 <= e <= 4,000!
    surv_A = sweep_part_a(4, 11444, bl5, E_MAX, rhs_val=-1, require_2adic=True)
    V_init_real = (-pow(5, 4, 1 << (E_MAX + 1))) & ((1 << (E_MAX + 1)) - 1)
    surv_B = sweep_part_b(4, 7446, bl5, E_MAX, V_init=V_init_real, require_2adic=True)
    surv_C = sweep_part_c(3, E_MAX - 1, bl5, alpha_map=None, require_2adic=True)
    assert surv_A == [] and surv_B == [] and surv_C == []

    dt = time.perf_counter() - t0
    print(
        f"[PASS] Suite 3: Thm P9 3-way closure 1 <= e <= 4,000 (0 survivors; "
        f"6/6 planted A/B/C small+high/60-bit caught; brute-force 3<=e<=35: {bf_window_hits} window pairs -> 0 hits; "
        f"{len(VERIFIED_PRIMES)} total certified primes) [{dt:.3f}s]"
    )


# ===========================================================================
# SUITE 4: THEOREM P8 & P8b — ZERO-FLOAT RATIONAL BOUNDS + 128-BIT SWEEP (min(k0,t0) > 10^30)
# ===========================================================================
def frac_log_bounds(x: Fraction, terms: int = 16):
    """Return exact rational (lo, hi) with lo < log(x) < hi using ZERO floats!"""
    assert x > 0
    # Reduce x = 2^k * y with 2/3 <= y <= 4/3 (so |(y-1)/(y+1)| <= 1/5)
    k = 0
    y = x
    while y > Fraction(4, 3):
        y /= 2
        k += 1
    while y < Fraction(2, 3):
        y *= 2
        k -= 1

    def log_near_one(z: Fraction, n_terms: int):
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

    # Compute exact bounds on log(2) using u = 1/3
    l2_lo, l2_hi = log_near_one(Fraction(2), terms + 4)
    ly_lo, ly_hi = log_near_one(y, terms)
    if k >= 0:
        return k * l2_lo + ly_lo, k * l2_hi + ly_hi
    return k * l2_hi + ly_lo, k * l2_lo + ly_hi


def sweep_p8b_128bit(N_lo: int, N_hi: int, limit: int, seed_k: int, seed_t: int):
    """Exact 128-bit integer sweep over even N in [N_lo, N_hi] for both k0 <= limit and t0 <= limit."""
    mask128 = (1 << 128) - 1
    hits_k = []
    v = seed_k & mask128
    for N in range(N_lo, N_hi + 1, 2):
        if v <= limit:
            hits_k.append((N, v))
        v = (v * 25) & mask128

    hits_t = []
    v = seed_t & mask128
    for N in range(N_hi, N_lo - 1, -2):
        if v <= limit:
            hits_t.append((N, v))
        v = (v * 25) & mask128
    return hits_k, hits_t


def verify_suite4_p8_and_p8b() -> None:
    t0 = time.perf_counter()

    # 4a. Exact integer threshold: e >= 4,001 => even N >= 5,728 (and e >= 3,001 => even N >= 4,296 > 4,294)
    assert 5000 * (5 ** 5725) < 4949 * 7 * (10 ** 4001) < 5000 * (5 ** 5726)
    assert 5000 * (5 ** 4294) < 4949 * 7 * (10 ** 3001) < 5000 * (5 ** 4295)

    # 4b. Pure Fraction interval-arithmetic verification of BL96 Thm 4 (c=18) & Cor 1 (c=24) N-upper-bounds + monotonicity
    l2_lo, l2_hi = frac_log_bounds(Fraction(2), 16)
    l5_lo, l5_hi = frac_log_bounds(Fraction(5), 16)
    l7_lo, l7_hi = frac_log_bounds(Fraction(7), 16)
    l23_lo, _ = frac_log_bounds(Fraction(23), 16)
    l10_lo, l10_hi = l2_lo + l5_lo, l2_hi + l5_hi
    ll2_lo, ll2_hi = frac_log_bounds(l2_hi, 14)  # upper bound on log(log 2) uses l2_hi!
    logA2_lo, logA2_hi = 30 * l10_lo, 30 * l10_hi

    for c_val, mu_val, nu_val, N_k_cut, N_t_cut in (
        (18, 15, 10, 2812436, 1874328),
        (24, 10, 10, 4002567, 2578450),
    ):
        K_hi = (2 * c_val * l5_hi) / (l2_lo ** 4)
        for tgt, N_cut in (("k0", N_k_cut), ("t0", N_t_cut)):
            bp_hi = Fraction(N_cut) / logA2_lo + Fraction(1) / l5_lo
            _, lbp_hi = frac_log_bounds(bp_hi, 14)
            L_hi = max(lbp_hi + ll2_hi + Fraction(2, 5), mu_val * l2_hi, Fraction(nu_val))
            rhs_hi = K_hi * logA2_hi * (L_hi * L_hi)
            if tgt == "k0":
                slope_lo = l5_lo / l10_hi
                lhs_lo = Fraction(N_cut - 1) * slope_lo - 30
            else:
                slope_lo = Fraction(1)
                lhs_lo = Fraction(N_cut - 1)
            assert lhs_lo > rhs_hi, f"BL96 c={c_val} {tgt} failed at N={N_cut}"
            # Monotonicity: since L >= 10, RHS'(N) <= (2/10) * RHS(N)/N < slope_lo for all N >= N_cut
            assert Fraction(2, 10) * rhs_hi / N_cut < slope_lo

    # 4c. Pure Fraction verification of EVERY Bugeaud (2002) Thm 2 bound in Theorem P8 (m = 8, mu = 4, c2 = 53.6)
    l8_lo, l8_hi = 3 * l2_lo, 3 * l2_hi
    _, ll8_hi = frac_log_bounds(l8_hi, 14)
    KB_hi = Fraction(3 * 536, 10) * (2 * l5_hi) / (l8_lo ** 4)

    def bug2002_rhs_hi(b1_hi: Fraction, H2_lo: Fraction, H2_hi: Fraction) -> Fraction:
        bs_hi = b1_hi / H2_lo + Fraction(1) / (2 * l5_lo)
        _, lbs_hi = frac_log_bounds(bs_hi, 14)
        L_hi = max(lbs_hi + ll8_hi + Fraction(64, 100), 4 * l8_hi)
        return KB_hi * H2_hi * L_hi * L_hi + 2

    # t0 bounds:
    # (i) t0 = 7 on 3985 <= m3 - 1 <= 3991 eliminated at upper endpoint m3 - 1 = 3991 (b1 <= 1996, H2 = log 8)
    assert bug2002_rhs_hi(Fraction(1996), l8_lo, l8_hi) < 3985
    # (ii) t0 = 7 on m3 - 1 <= 3984 => log(7)/3984 > 4.88e-4, and 4.88e-4 * l10/l5 > 6.98e-4
    assert l7_lo > Fraction(488, 1000000) * 3984
    assert Fraction(488, 1000000) * l10_lo / l5_hi > Fraction(698, 1000000)
    # (iii) t0 >= 23 on m3 - 1 <= 3991 => log(23) > 5.21e-4 * 3991
    th_t = Fraction(521, 1000000)
    assert l23_lo > th_t * 3991
    # (iv) m3 - 1 >= 3992 => th_t = 5.21e-4 (and 5.21e-4 * l10/l5 > 7.45e-4)
    assert th_t * 3992 > l8_hi
    bstar_t_hi = Fraction(3993, 2 * 3992) / th_t + Fraction(1) / (2 * l5_lo)
    _, lbstar_t_hi = frac_log_bounds(bstar_t_hi, 14)
    Lt_hi = max(lbstar_t_hi + ll8_hi + Fraction(64, 100), 4 * l8_hi)
    assert KB_hi * th_t * Lt_hi * Lt_hi + Fraction(2, 3992) < 1
    assert th_t * l10_lo / l5_hi > Fraction(745, 1000000)

    # k0 bounds:
    # (i) Coarse zero-compute th_k1 = 3.93e-4: N/2 <= 1.431*e for e >= 5292, k0=7 on [4952, 5291] checked at e=5291
    th_k1 = Fraction(393, 1000000)
    assert (2 * 5292 * l10_hi + l2_hi) / (2 * l5_lo) + Fraction(1, 2) < Fraction(1431, 1000) * 5292
    assert l10_hi / l5_lo < Fraction(1431, 1000)
    assert l7_lo > th_k1 * 4951
    b1_5291_hi = (5291 * l10_hi + l8_hi) / (2 * l5_lo) + Fraction(1, 2)
    assert bug2002_rhs_hi(b1_5291_hi, l8_lo, l8_hi) < 4952
    assert th_k1 * 5292 > l8_hi
    bstar_k1_hi = Fraction(1431, 1000) / th_k1 + Fraction(1) / (2 * l5_lo)
    _, lbstar_k1_hi = frac_log_bounds(bstar_k1_hi, 14)
    Lk1_hi = max(lbstar_k1_hi + ll8_hi + Fraction(64, 100), 4 * l8_hi)
    assert KB_hi * th_k1 * Lk1_hi * Lk1_hi + Fraction(2, 5292) < 1

    # (ii) Tightened zero-compute th_k2 = 4.40e-4: c_k2 < 0.716 for e >= 4727, two-subinterval [4423,4570] U [4571,4726]
    th_k2 = Fraction(440, 1000000)
    assert (l10_hi + th_k2) / (2 * l5_lo) + Fraction(1, 2 * 4727) < Fraction(716, 1000)
    assert l23_lo > th_k2 * 4726 and l7_lo > th_k2 * 4422
    assert bug2002_rhs_hi((4570 * l10_hi + l8_hi) / (2 * l5_lo) + Fraction(1, 2), l8_lo, l8_hi) < 4423
    assert bug2002_rhs_hi((4726 * l10_hi + l8_hi) / (2 * l5_lo) + Fraction(1, 2), l8_lo, l8_hi) < 4571
    assert th_k2 * 4727 > l8_hi
    bstar_k2_hi = Fraction(716, 1000) / th_k2 + Fraction(1) / (2 * l5_lo)
    _, lbstar_k2_hi = frac_log_bounds(bstar_k2_hi, 14)
    Lk2_hi = max(lbstar_k2_hi + ll8_hi + Fraction(64, 100), 4 * l8_hi)
    assert KB_hi * th_k2 * Lk2_hi * Lk2_hi + Fraction(2, 4727) < 1

    # (iii) P8b-combined th_k3 = 4.70e-4 (for all e >= 3): P8b clears e <= 4424 since 30*log(10) > 4.70e-4 * 4424
    th_k3 = Fraction(470, 1000000)
    assert logA2_lo > th_k3 * 4424
    assert (l10_hi + th_k3) / (2 * l5_lo) + Fraction(1, 2 * 4425) < Fraction(716, 1000)
    assert th_k3 * 4425 > l8_hi
    bstar_k3_hi = Fraction(716, 1000) / th_k3 + Fraction(1) / (2 * l5_lo)
    _, lbstar_k3_hi = frac_log_bounds(bstar_k3_hi, 14)
    Lk3_hi = max(lbstar_k3_hi + ll8_hi + Fraction(64, 100), 4 * l8_hi)
    assert KB_hi * th_k3 * Lk3_hi * Lk3_hi + Fraction(2, 4425) < 1

    # 4d. Planted 128-bit self-test (verifies sweep catches both k0 <= 10^30 and t0 <= 10^30!)
    LIMIT = 10 ** 30
    mod128 = 1 << 128
    k_syn, N_syn_k = LIMIT - 13, 100020
    t_syn, N_syn_t = LIMIT - 17, 100080
    sk = (k_syn * pow(25, -((N_syn_k - 100000) // 2), mod128)) % mod128
    st = (t_syn * pow(25, -((100100 - N_syn_t) // 2), mod128)) % mod128
    hk_s, ht_s = sweep_p8b_128bit(100000, 100100, LIMIT, sk, st)
    assert (N_syn_k, k_syn) in hk_s and (N_syn_t, t_syn) in ht_s

    # 4e. Real Theorem P8b 128-bit sweep over ALL even N in [4,294, 4,003,000]
    N_LO, N_HI = 4294, 4003000
    seed_k = (-pow(5, N_LO, mod128)) % mod128
    seed_t = (-pow(5, -N_HI, mod128)) % mod128
    hits_k, hits_t = sweep_p8b_128bit(N_LO, N_HI, LIMIT, seed_k, seed_t)
    assert hits_k == [] and hits_t == []

    dt = time.perf_counter() - t0
    print(
        f"[PASS] Suite 4: Thm P8 (Fraction bounds) + Thm P8b 128-bit sweep N in [{N_LO:,}, {N_HI:,}] "
        f"(0 hits => min(k0, t0) > 10^30; planted k0/t0 caught) [{dt:.3f}s]"
    )


# ===========================================================================
# SUITE 5: TARGET 2 — MOD-27 3-ADIC THEOREM (648 TRIPLES + MOD-81 LIFTS + BARRIERS)
# ===========================================================================
def is_3adic_sq_mod(val: int, k: int) -> bool:
    m = 3 ** k
    v = val % m
    if v == 0:
        return True
    e = 0
    while v % 3 == 0:
        v //= 3
        e += 1
    return (e % 2 == 0) and (v % 3 == 1)


def P_val_a2(E: int, b3: int, c2: int, a1: int, q: int, a3: int, mod: int) -> int:
    U = 10000 * c2
    S0 = 100000 * c2
    T = q + U
    D = S0 * S0 - T * T
    K = a1 * a1 * b3 * b3 + a3 * a3
    t1 = q * b3 * (a1 * E + a3)
    t2 = E + b3
    return (t1 * t1 + D * K * t2 * t2) % mod


def classify_q_mod27(q: int, c2: int, U27: int) -> tuple:
    """Return (vq, vD, uD) for q mod 27 (single source of truth for Theorem A2-15)."""
    if q % 3 != 0:
        if (q - 2 * c2) % 3 == 0:
            return 0, 0, 1
        if (q + 2 * U27) % 9 != 0:
            return 0, 1, -1
        w = ((q + 2 * U27) % 27) // 9
        d9 = (2 - c2 * w) % 3
        return 0, (3 if d9 == 0 else 2), d9
    if q % 9 != 0:
        return 1, 1, -1
    if q % 27 != 0:
        q2 = (q % 27) // 9
        d9 = (2 + q2 * c2) % 3
        return 2, (3 if d9 == 0 else 2), d9
    return 3, 3, 0


def analytic_mod27_kill_core(b3: int, c2: int, a1: int, q: int, a3: int, r: int, q_tuple: tuple) -> tuple:
    """Single-source-of-truth Mod-27 decision returning (kill_v5, kill_v8) for Theorem A2-15."""
    E27 = (10, 19, 1)[r]
    if b3 % 9 != 8:
        if q % 9 == 0:
            return True, True
        vEb = 1
    else:
        if (E27 + b3) % 27 == 0:
            return False, False
        if q % 27 == 0:
            return True, True
        vEb = 2

    vq, vD, uD = q_tuple
    if vD == 3:
        return False, False

    s = (a1 * E27 + a3) % 27
    vs = 3 if s == 0 else (2 if s % 9 == 0 else (1 if s % 3 == 0 else 0))

    if a1 != 6:
        uK = 2 if (a3 % 3 != 0) else 1
        vA = 2 * (vq + vs)
        vB = vD + 2 * vEb
        if vA > vB:
            if ((vB & 1) == 1) or (uD != -1 and (uD * uK) % 3 == 2):
                return (vB < 6), True
        elif vA == vB and vs < 3 and uD != -1:
            tot = (1 + uD * uK) % 3
            if tot == 2:
                return (vB < 6), True
            if tot == 0 and vB == 2:
                val81 = P_val_a2(E27, b3, c2, a1, q, a3, 81)
                assert val81 % 27 == 0
                if val81 % 81 != 0:
                    return True, True
        return False, False
    else:
        if a3 % 3 != 0:
            return False, False
        uK = 2 if (a3 % 9 != 0) else 1
        vA = 2 * (vq + vs)
        vB = vD + 2 + 2 * vEb
        if vA > vB and (((vB & 1) == 1) or (uD != -1 and (uD * uK) % 3 == 2)):
            return (vB < 6), True
        return False, False


def analytic_mod27_kill_pair(b3: int, c2: int, a1: int, q: int, a3: int, r: int) -> tuple:
    """Return (kill_v5, kill_v8) for Theorem A2-15 Mod-27 3-adic elimination."""
    return analytic_mod27_kill_core(b3, c2, a1, q, a3, r, classify_q_mod27(q, c2, (10 * c2) % 27))


def verify_suite5_tierD_3adic_and_barriers() -> None:
    t0 = time.perf_counter()

    # 5a. Unified single-source-of-truth exhaustive verification across ALL 648 (b3 mod 27, c2 mod 27, a1) triples
    expected = {
        (False, "2,5", "248"): (198, 33, 657, 117, 414),
        (False, "2,5", "6"):   (114, 0,  342, 33,  99),
        (False, "8",   "248"): (0,   75, 120, 0,   120),
        (False, "8",   "6"):   (0,   27, 54,  0,   54),
        (True,  "2,5", "248"): (198, 33, 657, 117, 414),
        (True,  "2,5", "6"):   (114, 0,  342, 33,  99),
        (True,  "8",   "248"): (0,   78, 126, 0,   126),
        (True,  "8",   "6"):   (0,   34, 68,  0,   68),
    }

    triples_checked = 0
    for b3 in range(2, 27, 3):
        b3_cat = "2,5" if b3 % 9 != 8 else "8"
        is_25 = (b3_cat == "2,5")
        for c2 in range(1, 27):
            if c2 % 3 == 0:
                continue
            U27 = (10 * c2) % 27
            q_info = [classify_q_mod27(q, c2, U27) for q in range(27)]
            for a1 in (2, 4, 6, 8):
                a1_cat = "6" if a1 == 6 else "248"
                fk0 = pm0 = sbk0 = p9fk0 = p9sbk0 = 0
                fk1 = pm1 = sbk1 = p9fk1 = p9sbk1 = 0
                for q in range(27):
                    qt = q_info[q]
                    if is_25 and q % 9 == 0:
                        fk0 += 27; sbk0 += 81
                        fk1 += 27; sbk1 += 81
                        continue
                    for a3 in range(27):
                        dc0 = dc1 = 0
                        for r in (0, 1, 2):
                            k5, k8 = analytic_mod27_kill_core(b3, c2, a1, q, a3, r, qt)
                            if k5:
                                dc0 += 1
                            if k8:
                                dc1 += 1
                        if dc0 == 3:
                            fk0 += 1; p9fk0 += 1
                        elif dc0 > 0:
                            pm0 += 1
                        sbk0 += dc0; p9sbk0 += dc0
                        if dc1 == 3:
                            fk1 += 1; p9fk1 += 1
                        elif dc1 > 0:
                            pm1 += 1
                        sbk1 += dc1; p9sbk1 += dc1
                assert (fk0, pm0, sbk0, p9fk0, p9sbk0) == expected[(False, b3_cat, a1_cat)]
                assert (fk1, pm1, sbk1, p9fk1, p9sbk1) == expected[(True, b3_cat, a1_cat)]
                triples_checked += 1
    assert triples_checked == 648

    # 5b. Multi-shift mod-81 lift zero-false-kill audit across every residue class
    #     (b3 in {2, 5, 8, 11, 17, 26}, c2 in {1, 2, 4, 5}, multiple (db3, dc2) lifts, ALL 27 (dm, dq, da3) lifts -> 0 false kills!)
    M9 = 3 ** 9
    lifts_checked = 0
    E_lifts = [[pow(10, r + 4 + dm, M9) for dm in (0, 3, 6)] for r in (0, 1, 2)]
    for b3_27, db3 in ((2, 0), (5, 27), (8, 54), (11, 27), (17, 0), (26, 27)):
        b3_l = b3_27 + db3
        b3_l2 = (b3_l * b3_l) % M9
        for c2_27, dc2 in ((1, 0), (2, 54), (4, 27)):
            c2_l = c2_27 + dc2
            U_l = (10000 * c2_l) % M9
            S0_l = (100000 * c2_l) % M9
            S0_l2 = (S0_l * S0_l) % M9
            for a1 in (2, 4, 6, 8):
                a1sq_b3sq = (a1 * a1 * b3_l2) % M9
                for q_27 in range(27):
                    if b3_27 % 9 != 8 and q_27 % 9 == 0:
                        continue
                    q_vals = [q_27 + dq for dq in (0, 27, 54)]
                    D_vals = [(S0_l2 - (qv + U_l) * (qv + U_l)) % M9 for qv in q_vals]
                    qb_vals = [(qv * b3_l) % M9 for qv in q_vals]
                    for a3_27 in range(27):
                        for r in (0, 1, 2):
                            _, dead8 = analytic_mod27_kill_pair(b3_27, c2_27, a1, q_27, a3_27, r)
                            if not dead8:
                                continue
                            E27 = (10, 19, 1)[r]
                            if b3_27 % 9 == 8 and (E27 + b3_27) % 27 != 0 and q_27 == 0:
                                continue
                            for E_lift in E_lifts[r]:
                                t2_sq = ((E_lift + b3_l) * (E_lift + b3_l)) % M9
                                a1E = (a1 * E_lift) % M9
                                for idx in (0, 1, 2):
                                    qb = qb_vals[idx]
                                    Dt2 = (D_vals[idx] * t2_sq) % M9
                                    for da3 in (0, 27, 54):
                                        a3_l = a3_27 + da3
                                        t1 = (qb * (a1E + a3_l)) % M9
                                        K = (a1sq_b3sq + a3_l * a3_l) % M9
                                        v = (t1 * t1 + Dt2 * K) % M9
                                        assert not is_3adic_sq_mod(v, 9), (
                                            f"FALSE KILL: b3={b3_27}, c2={c2_27}, a1={a1}, q={q_27}, a3={a3_27}, r={r}"
                                        )
                                        lifts_checked += 1

    # 5c. 2-adic, 5-adic (BOTH J=0 and J=1!), and Barrier B-T3 Disc_E(P)/4 verification
    for b3 in (5227, 9941, 9973):
        c2 = b3
        for q in range(1, 32, 2):
            if (q * c2) % 4 != 3:
                continue
            for a3 in range(1, 32, 2):
                if a3 % 4 == (3 * b3) % 4:
                    v = P_val_a2(0, b3, c2, 4, q, a3, 1 << 12)
                    assert (v & 15) == 0 and ((v >> 4) & 7) == 1
            for a3 in range(2, 32, 8):
                if a3 % 8 == (6 * b3) % 8:
                    v = P_val_a2(0, b3, c2, 8, q, a3, 1 << 14)
                    assert (v & 63) == 0 and ((v >> 6) & 7) == 1
    for a1, tgt in ((4, 7), (8, 3)):
        for b3 in (5234, 9986):
            c2 = b3 // 2
            for qh in range(1, 32, 2):
                if (c2 * qh) % 8 != tgt:
                    continue
                for a3 in range(1, 32, 2):
                    v = P_val_a2(0, b3, c2, a1, 2 * qh, a3, 1 << 16)
                    assert (v & 255) == 0 and ((v >> 8) & 7) == 1
    # 5-adic Barrier B-T2 (J = 0)
    for b3 in (9941, 9973, 9986):
        c2 = b3 if (b3 & 1) else (b3 // 2)
        for a1 in (2, 4, 6, 8):
            for q in range(1, 15):
                if q % 5 == 0:
                    continue
                for a3 in range(1, 15):
                    assert P_val_a2(0, b3, c2, a1, q, a3, 625) % 5 in (1, 4)
    # 5-adic Barrier B-T2 (J = 1: exhaustive over all 1,024 mod-5 residue tuples -> v5(P(0)) = 6, u5 in {1, 4})
    M5 = 5 ** 8
    for b3u in (1, 2, 3, 4):
        for c2u in (1, 2, 3, 4):
            for a1 in (2, 4, 6, 8):
                for qu in (1, 2, 3, 4):
                    for a3u in (1, 2, 3, 4):
                        v = P_val_a2(0, 5 * b3u, c2u, a1, 5 * qu, a3u, M5)
                        assert v % (5 ** 6) == 0 and ((v // (5 ** 6)) % 5) in (1, 4)
    # Barrier B-T3 exact integer polynomial discriminant identity Disc_E(P)/4 = -q^2*b3^2*(S0^2-T^2)*K13*(a1*b3-a3)^2
    for b3, c2, a1, q, a3 in ((9941, 9941, 4, 50000001, 12345), (9986, 4993, 2, 20000002, 54321)):
        U = 10000 * c2
        S0 = 100000 * c2
        D = S0 * S0 - (q + U) ** 2
        K13 = a1 * a1 * b3 * b3 + a3 * a3
        Ap = q * q * b3 * b3 * a1 * a1 + D * K13
        Bp_half = q * q * b3 * b3 * a1 * a3 + D * K13 * b3
        Cp = q * q * b3 * b3 * a3 * a3 + D * K13 * b3 * b3
        assert Bp_half * Bp_half - Ap * Cp == -q * q * b3 * b3 * D * K13 * (a1 * b3 - a3) ** 2

    dt = time.perf_counter() - t0
    print(
        f"[PASS] Suite 5: Tier D Mod-27 3-adic theorem ({triples_checked}/648 triples unified; "
        f"{lifts_checked:,} mod-81 lifts -> 0 false kills; 2/5-adic J=0,1 & Disc_E barriers verified) [{dt:.3f}s]"
    )


def main() -> int:
    verify_suite1_pp_and_p5()
    verify_suite2_towers_and_classification()
    verify_suite3_p9_and_selftests()
    verify_suite4_p8_and_p8b()
    verify_suite5_tierD_3adic_and_barriers()
    total_dt = time.perf_counter() - T_START
    print(f"\nALL 5 SUITES PASSED (ZERO FLOATS, ZERO SYMPY) in {total_dt:.3f}s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
