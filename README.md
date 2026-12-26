# Three-Term Decimal Concatenation Conjecture

## Problem Statement

Let $`\mathrm{concat}_\beta(x_1, x_2, x_3)`$ denote the base-$`\beta`$ concatenation of three positive integers written without leading zeros (for example, $`\mathrm{concat}_{10}(12, 345, 67) = 1234567`$).

**Conjecture ($`\beta = 10`$).** There do not exist positive integers $`a_1, a_2, a_3, b_1, b_2, b_3`$ with $`\gcd(a_i, b_i) = 1`$ for $`i \in \{1, 2, 3\}`$ such that

```math
\left(\frac{a_1}{b_1}\right)^2 + \left(\frac{a_2}{b_2}\right)^2 + \left(\frac{a_3}{b_3}\right)^2 = \left(\frac{\mathrm{concat}_{10}(a_1, a_2, a_3)}{\mathrm{concat}_{10}(b_1, b_2, b_3)}\right)^2.
```

**Current status:** Open. No coprime base-10 solution is known. (Without the coprimality condition $`\gcd(a_i, b_i) = 1`$, base-10 solutions exist, such as $`(3/1)^2 + (58/2)^2 + (72/16)^2 = (35872/1216)^2`$.)

This repository collects a curated, self-contained set of results on the conjecture:
1. **Multi-base atlas and general-base obstructions:** 215 verified coprime solutions across 31 integer bases, showing that **base 10 is the unique unsolved base for $`2 \le \beta \le 16`$**, together with structural obstructions explaining why base 10 behaves differently from neighboring bases.
2. **Proportional-prefix closures ($`a_1 / b_1 = a_2 / b_2`$):** all-base divisibility and digit-ordering theorems, an elementary zero-computation closure of all even denominator digit lengths $`e \ge 2`$ in base 10, and an exact closure of all $`1 \le e \le 20`$ ($`b_1 = b_2 < 10^{20}`$).
3. **One-digit prefix bounds and closures ($`1 \le b_1, b_2 \le 9`$):** an explicit effective exponential bound $`10^k < 10^9 \cdot (3.99987)^m`$ via Bugeaud–Laurent (1996), plus zero-float closure of all 10 surviving mixed-sign singletons through $`e_3 \le 500`$.
4. **Branch A2 infinite-family closures ($`m_3 = 4`$, all $`m_2 \ge 2 \to \infty`$):** zero-float closure of 100% of $`b_1 = 2`$ (19.33B effective tuples) plus Part 1 & Tiers A–C of $`b_1 = 1`$ (`5,791 / 6,976` pairs = `83.0%`, 51.90B effective tuples, zero survivors) — sealing **100% of $`4 \mid b_3`$ across all of Branch A2 $`m_3 = 4`$** and 100% of $`c_{2,\mathrm{odd}} = 1`$ (71.23 billion effective tuples total, zero floats).
5. **Lean 4 highlights (`lean/`):** a compact, standalone set of 4 modules (~1,400 lines, zero `sorry`, standard axioms only) certifying the immutable base-10 problem specification, all-base proportional-prefix theorems, general-base infinite-family obstructions ($`4 \mid \beta`$ and $`\beta = 4^r`$), and 99 coprime solutions in bases 8, 15, 16, 18, and 23.

---

## Summary of Results and Verification Levels

Results in this repository are grouped into three explicit verification tiers:

| Result | Scope | Verification Tier | Source |
|---|---|---|---|
| Problem specification (`IsSolution`, `Conjecture`) | Base 10 | **Lean 4 kernel** | [Statement.lean](lean/ConcatConjecture/Statement.lean) |
| Proportional prefix: $`b \mid b_3`$, $`(b_3/b) \mid (\beta^e+1)\beta^{m_3}`$, and $`d < e`$ impossible | **All bases $`\beta \ge 2`$** | **Lean 4 kernel** | [ProportionalPrefix.lean](lean/ConcatConjecture/ProportionalPrefix.lean) |
| Symmetric A1 obstruction for $`4 \mid \beta`$ (incl. $`\beta = 4^r, r \ge 1`$) and DD lower-layer closure | General base $`\beta`$ | **Lean 4 kernel** | [GeneralBaseLaws.lean](lean/ConcatConjecture/GeneralBaseLaws.lean) |
| 99 coprime multi-base solutions (Bases 8, 15, 16, 18, 23) | $`\beta \in \{8, 15, 16, 18, 23\}`$ | **Lean 4 kernel** | [MultiBaseSolutions.lean](lean/ConcatConjecture/MultiBaseSolutions.lean) |
| Atlas of 215 coprime solutions across 28 (+3 chain) bases | $`\beta \in \{2..219\}`$ | **Exact `Fraction` verifier** | [verify_multibase_215.py](verify/verify_multibase_215.py), [multibase_215_solutions.json](data/multibase_215_solutions.json) |
| Proportional prefix ($`a_1=a_2, b_1=b_2`$): all even $`e \ge 2 \to \infty`$ and all $`1 \le e \le 20`$ closed | Base 10 | **Elementary proof + Exact integer verifier** | [PROPORTIONAL_PREFIX.md](docs/PROPORTIONAL_PREFIX.md), [verify_proportional_prefix.py](verify/verify_proportional_prefix.py) |
| One-digit prefixes: all 10 mixed-sign singletons closed for $`6 \le e_3 \le 500`$ (all $`k \ge 1`$) | Base 10 | **Exact C + Python (zero floats)** | [verify_singletons10_m6_500.py](verify/verify_singletons10_m6_500.py), [singletons10_m6_500.txt](data/certificates/singletons10_m6_500.txt) |
| Branch A2 ($`s_3=1, s_2=-1`$) at $`b_1 = 2, m_3 = 4`$, all $`m_2 \ge 2 \to \infty`$ (100% closed, 19.33B tuples) | Base 10 | **Exact C + Python (zero floats)** | [verify_a2_b1_2_m3_4.py](verify/verify_a2_b1_2_m3_4.py), [a2_b1_2_m3_4.txt](data/certificates/a2_b1_2_m3_4.txt) |
| Branch A2 at $`b_1 = 1, m_3 = 4`$, Part 1 + Tiers A–C (`5,791/6,976` pairs = 83.0%, 51.90B tuples $`\implies`$ **100% of $`4 \mid b_3`$ & $`c_{2,\mathrm{odd}} = 1`$ across all $`m_3 = 4`$**) | Base 10 | **Exact C + Python (zero floats)** | [verify_a2_b1_1_m3_4.py](verify/verify_a2_b1_1_m3_4.py), [a2_b1_1_m3_4_tierAC.txt](data/certificates/a2_b1_1_m3_4_tierAC.txt) |
| Effective exponential bound $`10^k < 10^9 \cdot (3.99987)^m`$ ($`\delta = 1.3 \times 10^{-4}`$) for $`1 \le b_1, b_2 \le 9`$ | Base 10 | **Written analytic proof** (Bugeaud–Laurent 1996) | [EFFECTIVE_BOUND.md](docs/EFFECTIVE_BOUND.md) |

---

## Repository Layout

```text
├── README.md
├── LICENSE
├── docs/
│   ├── RESULTS.md                  # Consolidated results, barriers, and open frontier
│   ├── MULTIBASE_ATLAS.md          # 31-base atlas and the five base-10 obstructions
│   ├── PROPORTIONAL_PREFIX.md      # Self-contained proofs of Theorems P1–P4
│   └── EFFECTIVE_BOUND.md          # Explicit effective bound via Bugeaud–Laurent (1996)
├── data/
│   ├── multibase_215_solutions.json
│   └── certificates/
│       ├── singletons10_m6_500.txt
│       ├── a2_b1_2_m3_4.txt
│       └── a2_b1_1_m3_4_tierAC.txt
├── verify/
│   ├── run_all.py                  # Unified exact verification suite
│   ├── verify_multibase_215.py     # Exact Fraction check of all 215 multi-base solutions
│   ├── verify_proportional_prefix.py
│   ├── verify_singletons10_m6_500.py
│   ├── verify_a2_b1_2_m3_4.py
│   ├── verify_a2_b1_1_m3_4.py
│   └── kernels/
│       ├── build_kernels.py        # Cross-platform C shared-library builder (.so/.dll/.dylib)
│       ├── qr_sieve_12p.c
│       ├── cover_sieve_m34.c
│       └── cover_sieve_b11_m34.c
└── lean/                           # Standalone Lean 4.36.0 + Mathlib4 highlights
    ├── lakefile.toml
    ├── lake-manifest.json
    ├── lean-toolchain
    ├── ConcatConjecture.lean
    └── ConcatConjecture/
        ├── Statement.lean
        ├── ProportionalPrefix.lean
        ├── GeneralBaseLaws.lean
        └── MultiBaseSolutions.lean
```

---

## Quick Reproduction

### 1. Exact Python & C Verifiers (Zero Floats)

Requires Python 3.10+ (standard library only) and a C compiler (`clang` or `gcc`, optional override via `CC=...`).

```bash
# Build native C kernels (.so on Linux, .dylib on macOS, .dll on Windows)
python verify/kernels/build_kernels.py

# Run fast verification suite (~10 seconds):
#   - all 215 multi-base solutions (exact Fraction)
#   - proportional prefix 1 <= e <= 20 + Lucas primality witness for p_19
#   - self-tests for 10-singleton (e3 <= 500), Branch A2 (b1=2, m3=4), and
#     Branch A2 (b1=1, m3=4, incl. full Tier A 4,017/4,017 pairs) verifiers
python verify/run_all.py

# Optional: full zero-float sweep of all 10 one-digit singletons through e3 <= 500 (~40s)
python verify/verify_singletons10_m6_500.py

# Optional: full zero-float sweep of Branch A2 b1=2, m3=4 across all m2 >= 2 (~16 min, 6 cores)
python verify/verify_a2_b1_2_m3_4.py --workers 6

# Optional: full zero-float sweep of Branch A2 b1=1, m3=4 Part 1 + Tiers A-C (~54 min, 4 cores; resume-safe)
python verify/verify_a2_b1_1_m3_4.py --tier AC --workers 4
```

### 2. Lean 4 Verification

Requires `elan` / Lean `v4.36.0` (matching `lean/lean-toolchain`). All modules verify with zero `sorry`, zero `admit`, zero `native_decide`, and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.

```bash
cd lean
lake build
```

---

## References

- Math Stack Exchange #5138256 (May 2026): *Does the three-term decimal concatenation sum-of-squares equation have a solution?* — https://math.stackexchange.com/questions/5138256/does-the-three-term-decimal-concatenation-sum-of-squares-equation-have-a-solutio
- Y. Bugeaud and M. Laurent, *Minoration effective de la distance $`p`$-adique entre puissances de nombres algébriques*, J. Number Theory **61** (1996), 311–342.
- Related independent research corpus on the base-10 Exact Lift formulation: https://github.com/ddy314/decimal-fraction-concatenation-conjecture
