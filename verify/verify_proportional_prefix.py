"""Exact zero-float verifier for Proportional Prefix Theorem P4 (1 <= e <= 20).

Per `docs/PROPORTIONAL_PREFIX.md`:
  - e = 1 and all even e >= 2 -> inf are closed unconditionally by Theorem P3.
  - For each odd e in {3, 5, 7, 9, 11, 13, 15, 17, 19}, this script certifies the
    complete prime factorization of 10^e + 1 (including a deterministic Lucas primality
    certificate with witness a = 22 for the 19-digit prime p_19 = (10^19 + 1) / 11)
    and exhaustively checks EVERY divisor k = 2^v2 * 5^v5 * k0 of (10^e + 1) * 10^m3
    satisfying Theorem P3's exact rational bounds and p-adic / mod-4 / mod-9 locks.

100% exact Python integer arithmetic, zero floats, runtime < 0.1s.
"""
import time


def is_prime_trial(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def verify_lucas_prime(p: int, witness_a: int, pm1_factors: list[tuple[int, int]]) -> None:
    """Deterministic Lucas primality proof for p given complete prime factorization of p - 1."""
    prod = 1
    for q, exp in pm1_factors:
        assert is_prime_trial(q), f"Factor {q} of p-1 is not prime!"
        prod *= q ** exp
    assert prod == p - 1, f"Factorization product mismatch for p - 1"
    assert pow(witness_a, p - 1, p) == 1, f"Fermat test failed for p={p}, a={witness_a}"
    for q, _ in pm1_factors:
        assert pow(witness_a, (p - 1) // q, p) != 1, f"Lucas order check failed at q={q}"


# Complete certified prime factorizations of 10^e + 1 for all odd e in {3..19}
FACTORS_10E_PLUS_1: dict[int, list[tuple[int, int]]] = {
    3: [(7, 1), (11, 1), (13, 1)],
    5: [(11, 1), (9091, 1)],
    7: [(11, 1), (909091, 1)],
    9: [(7, 1), (11, 1), (13, 1), (19, 1), (52579, 1)],
    11: [(11, 2), (23, 1), (4093, 1), (8779, 1)],
    13: [(11, 1), (859, 1), (1058313049, 1)],
    15: [(7, 1), (11, 1), (13, 1), (211, 1), (241, 1), (2161, 1), (9091, 1)],
    17: [(11, 1), (103, 1), (4013, 1), (21993833369, 1)],
    19: [(11, 1), (909090909090909091, 1)],
}

# Lucas primality witnesses for the three large primes (> 10^8) in the table above
LUCAS_CERTIFICATES: dict[int, tuple[int, list[tuple[int, int]]]] = {
    1058313049: (7, [(2, 3), (3, 1), (13, 1), (919, 1), (3691, 1)]),
    21993833369: (3, [(2, 3), (13, 1), (17, 1), (12439951, 1)]),
    909090909090909091: (
        22,
        [(2, 1), (3, 4), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (52579, 1), (333667, 1)],
    ),
}


def all_divisors(facs: list[tuple[int, int]]) -> list[int]:
    divs = [1]
    for p, exp in facs:
        new_divs = []
        pe = 1
        for _ in range(exp + 1):
            for d in divs:
                new_divs.append(d * pe)
            pe *= p
        divs = new_divs
    return sorted(divs)


def main() -> int:
    t0 = time.time()

    # 1. Verify all prime factorizations of 10^e + 1 deterministically
    for p_big, (wit_a, pm1_facs) in LUCAS_CERTIFICATES.items():
        verify_lucas_prime(p_big, wit_a, pm1_facs)

    for e, facs in FACTORS_10E_PLUS_1.items():
        prod = 1
        for p, exp in facs:
            if p in LUCAS_CERTIFICATES:
                pass  # Already certified above
            else:
                assert is_prime_trial(p), f"Factor {p} of 10^{e}+1 is not prime!"
            prod *= p ** exp
        assert prod == 10 ** e + 1, f"Factorization mismatch at e={e}"

    # 2. Exhaust all surviving (e, m3, k) pairs under Theorem P3
    total_checked = 0
    survivors = []

    for e, facs in FACTORS_10E_PLUS_1.items():
        divs_k0 = all_divisors(facs)
        m3_lo = e + 3
        m3_hi_gen = (43 * e + 17) // 10
        m3_hi_nonplus = 3 * e + 1
        T_e = 10 ** e + 1

        for m3 in range(m3_lo, m3_hi_gen + 1):
            pow10_lb = 10 ** (m3 - 1 - e)
            # Most permissive rational upper bound across all s3 >= 0 for this e:
            # e = 3: 250/247 (at s3 = 0); e >= 5: 5000/4949 (at s3 = 0; s3 >= 1 is tighter 2500/2497)
            ub_num, ub_den = (250, 247) if e == 3 else (5000, 4949)

            v2_choices = [m3 - 1]
            if m3 <= m3_hi_nonplus:
                v2_choices = list(range(0, m3 // 3 + 1)) + [m3 - 1]

            for v2 in v2_choices:
                if v2 == 0 and (m3 % 2 != 0):
                    continue
                if 1 <= v2 <= m3 // 3 and ((m3 - 3 * v2) % 2 != 0):
                    continue
                pow2 = 1 << v2

                for v5 in range(0, m3 // 3 + 1):
                    if v5 >= 1 and ((m3 - 3 * v5) % 2 != 0):
                        continue
                    pow5 = 5 ** v5
                    pow25 = pow2 * pow5

                    for k0 in divs_k0:
                        total_checked += 1
                        k_odd = pow5 * k0
                        # Unconditional Theorem P3(3): odd(k) == 3 (mod 4)
                        if k_odd % 4 != 3:
                            continue
                        k = pow25 * k0
                        # Exact rational window: 10^(m3 - 1 - e) < k < (ub_num / ub_den) * 10^(m3 - 1 - e)
                        if not (k > pow10_lb and k * ub_den < ub_num * pow10_lb):
                            continue
                        # Mod-9 lock
                        if k % 9 in (1, 7):
                            continue
                        # Plus-gap dyadic lock when v2 == m3 - 1: 2^(m3 - 1) | (T_e * 5^m3 + k_odd)
                        if v2 == m3 - 1:
                            if (T_e * (5 ** m3) + k_odd) % (1 << (m3 - 1)) != 0:
                                continue
                        survivors.append((e, m3, v2, v5, k0, k))

    assert len(survivors) == 0, f"Unexpected survivors: {survivors}"
    print(
        f"[PASS] Proportional Prefix Theorem P4 (1 <= e <= 20): certified 10^e+1 factorizations "
        f"(incl. Lucas witness a=22 for 19-digit p_19), checked {total_checked:,} (e, m3, k) tuples -> "
        f"0 survivors ({time.time() - t0:.3f}s, ZERO FLOATS)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
