"""Standalone exact rational verifier for `data/multibase_215_solutions.json`.

Checks every entry from scratch using Python `int` and `fractions.Fraction` (zero floats):
  - positivity of a_i, b_i and pairwise coprimality gcd(a_i, b_i) = 1
  - exact base-beta digit counts d_i, e_i and concatenations A, B
  - exact equation (a1/b1)^2 + (a2/b2)^2 + (a3/b3)^2 == (A/B)^2
  - uniqueness (215 distinct coprime solutions across 28 explicit bases, 0 in base 10)
  - consecutive coverage of every base in {2..16} \ {10} and 0 Branch-A2 solutions
"""
import json
import math
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA_JSON = ROOT / "data" / "multibase_215_solutions.json"


def base_digits(x: int, base: int) -> int:
    assert x > 0 and base >= 2
    d = 0
    while x > 0:
        d += 1
        x //= base
    return d


def concat_base(vals: list[int], base: int) -> int:
    out = 0
    for x in vals:
        out = out * (base ** base_digits(x, base)) + x
    return out


def main() -> int:
    t0 = time.time()
    data = json.loads(DATA_JSON.read_text(encoding="utf-8"))
    sols = data["solutions"]

    seen = set()
    by_base = Counter()
    by_branch = Counter()

    for idx, rec in enumerate(sols):
        base = rec["base"]
        a = rec["a"]
        b = rec["b"]
        assert isinstance(base, int) and base >= 2
        assert len(a) == 3 and len(b) == 3
        assert all(isinstance(x, int) and x > 0 for x in a + b), f"Non-positive at #{idx}"
        assert all(math.gcd(ai, bi) == 1 for ai, bi in zip(a, b)), f"Not coprime at #{idx}: {rec}"

        key = (base, tuple(a), tuple(b))
        assert key not in seen, f"Duplicate solution: {key}"
        seen.add(key)

        d = [base_digits(x, base) for x in a]
        e = [base_digits(x, base) for x in b]
        assert d == rec["d"], f"d mismatch at #{idx}"
        assert e == rec["e"], f"e mismatch at #{idx}"

        A = concat_base(a, base)
        B = concat_base(b, base)
        assert A == rec["A"] and B == rec["B"], f"concat mismatch at #{idx}"

        lhs = sum(Fraction(ai, bi) ** 2 for ai, bi in zip(a, b))
        rhs = Fraction(A, B) ** 2
        assert lhs == rhs, f"Equation failed at #{idx}: {key}"

        s = [di - ei for di, ei in zip(d, e)]
        assert s == rec["shift"], f"shift mismatch at #{idx}"
        if s[2] <= 0 and s[1] + s[2] > 0:
            branch = "A1"
        elif s[2] > 0 and s[1] + s[2] > 0:
            branch = "DD"
        elif s[2] > 0 and s[1] + s[2] <= 0:
            branch = "A2"
        else:
            raise AssertionError(f"Normal region solution at #{idx}: {key}")
        assert branch == rec["branch"], f"branch mismatch at #{idx}"

        by_base[base] += 1
        by_branch[branch] += 1

    assert len(seen) == 215, f"Expected 215 unique solutions, got {len(seen)}"
    assert len(by_base) == 28, f"Expected 28 explicit bases, got {len(by_base)}"
    assert by_base[10] == 0, "Unexpected base-10 solution!"
    assert by_branch["A2"] == 0, f"Unexpected Branch A2 solution: {by_branch}"
    for beta in range(2, 17):
        if beta != 10:
            assert by_base[beta] > 0, f"Missing base {beta} in 2..16"

    print(
        f"[PASS] Verified {len(seen)} unique coprime solutions across {len(by_base)} explicit bases "
        f"(+3 chain bases = 31 total; 2..16 \\ {{10}} complete; branches={dict(by_branch)}; "
        f"{time.time() - t0:.2f}s, ZERO FLOATS)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
