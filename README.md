# Three-Term Decimal Concatenation Conjecture

[![Verify](https://github.com/Koni4749/concat_conjecture/actions/workflows/ci.yml/badge.svg)](https://github.com/Koni4749/concat_conjecture/actions/workflows/ci.yml)

## Problem Statement

Let $`\mathrm{concat}_\beta(x_1, x_2, x_3)`$ denote the base-$`\beta`$ concatenation of three positive integers written without leading zeros (for example, $`\mathrm{concat}_{10}(12, 345, 67) = 1234567`$).

**Conjecture ($`\beta = 10`$).** There do not exist positive integers $`a_1, a_2, a_3, b_1, b_2, b_3`$ with $`\gcd(a_i, b_i) = 1`$ for $`i \in \{1, 2, 3\}`$ such that

```math
\left(\frac{a_1}{b_1}\right)^2 + \left(\frac{a_2}{b_2}\right)^2 + \left(\frac{a_3}{b_3}\right)^2 = \left(\frac{\mathrm{concat}_{10}(a_1, a_2, a_3)}{\mathrm{concat}_{10}(b_1, b_2, b_3)}\right)^2.
```

**Current status:** Open. No coprime base-10 solution is known. (Without the coprimality condition $`\gcd(a_i, b_i) = 1`$, base-10 solutions exist, such as $`(3/1)^2 + (58/2)^2 + (72/16)^2 = (35872/1216)^2`$.)

This repository packages a curated, self-contained set of **Lean 4 kernel proofs**, **zero-float exact C/Python verifiers**, and **analytic bounds** on the conjecture — including **215 verified coprime solutions across 31 integer bases**, an explicit effective bound $`10^k < 10^9 \cdot (3.99987)^m`$ for one-digit prefixes, **unconditional finiteness and $`1 \le e \le 4{,}000`$ closure of proportional prefixes** (Case A 100% closed, 13 infinite $`5`$-power towers, $`\min(k_0, t_0) > 10^{30}`$), and **71.23 billion effective tuples** closed with zero survivors across base-10 Branch A2 ($`m_3 = 4`$, sealing 100% of $`b_1 = 2`$, 100% of $`4 \mid b_3`$, plus Mod-27 3-adic elimination on Tier D).

### Base $`2 \le \beta \le 20`$ Status at a Glance

Base **10** is the **unique unsolved base in $`2 \le \beta \le 16`$** (and one of only three unsolved bases $`\le 20`$):

| Base $`\beta`$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | **10** | 11 | 12 | 13 | 14 | 15 | 16 | **17** | 18 | 19 | **20** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|:---:|---:|---:|---:|---:|---:|---:|:---:|---:|---:|:---:|
| Verified solutions | 11 | 6 | 9 | 13 | 1 | 39 | 68 | 2 | **Open** | 4 | 1 | 13 | 2 | 2 | 10 | **0*** | 5 | 1 | **0*** |

*\*Bases 17 (35.92B lattice points) and 20 (35.01B lattice points) remain open after large-scale conic hunts; 15 additional solved bases (12 explicit + 3 chain) appear in $`22 \le \beta \le 1151`$ (see [MULTIBASE_ATLAS.md](docs/MULTIBASE_ATLAS.md)).*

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
| Proportional prefix ($`a_1=a_2, b_1=b_2`$): even $`e \ge 2 \to \infty`$, **Case A 100% (`P5`)**, **13 infinite $`5`$-power towers (`P6`)**, **unconditional finiteness (`P7`)**, **$`\min(k_0, t_0) > 10^{30}`$ (`P8b`)**, and **all $`1 \le e \le 4{,}000`$ (`P9`)** | Base 10 | **Analytic proof + Exact integer verifier** (zero floats, stdlib only) | [PROPORTIONAL_PREFIX.md](docs/PROPORTIONAL_PREFIX.md), [verify_proportional_prefix_p5_p9.py](verify/verify_proportional_prefix_p5_p9.py) |
| One-digit prefixes: all 10 mixed-sign singletons closed for $`6 \le e_3 \le 500`$ (all $`k \ge 1`$) | Base 10 | **Exact C + Python (zero floats)** | [verify_singletons10_m6_500.py](verify/verify_singletons10_m6_500.py), [singletons10_m6_500.txt](data/certificates/singletons10_m6_500.txt) |
| Branch A2 ($`s_3=1, s_2=-1`$) at $`b_1 = 2, m_3 = 4`$, all $`m_2 \ge 2 \to \infty`$ (100% closed, 19.33B tuples) | Base 10 | **Exact C + Python (zero floats)** | [verify_a2_b1_2_m3_4.py](verify/verify_a2_b1_2_m3_4.py), [a2_b1_2_m3_4.txt](data/certificates/a2_b1_2_m3_4.txt) |
| Branch A2 at $`b_1 = 1, m_3 = 4`$, Part 1 + Tiers A–C (`5,791/6,976` pairs = 83.0%, 51.90B tuples $`\implies`$ **100% of $`4 \mid b_3`$ & $`c_{2,\mathrm{odd}} = 1`$ across all $`m_3 = 4`$**), plus **Tier D Mod-27 3-adic theorem (`A2-15`) & barriers** | Base 10 | **Exact C + Python (zero floats)** | [verify_a2_b1_1_m3_4.py](verify/verify_a2_b1_1_m3_4.py), [A2_M3_4_TIERD.md](docs/A2_M3_4_TIERD.md), [a2_b1_1_m3_4_tierAC.txt](data/certificates/a2_b1_1_m3_4_tierAC.txt) |
| Effective exponential bound $`10^k < 10^9 \cdot (3.99987)^m`$ ($`\delta = 1.3 \times 10^{-4}`$) for $`1 \le b_1, b_2 \le 9`$ | Base 10 | **Written analytic proof** (Bugeaud–Laurent 1996) | [EFFECTIVE_BOUND.md](docs/EFFECTIVE_BOUND.md) |
| Conditional Vojta `(V)`, `abc`, & ATG benchmarks: Case B global floor $`\kappa > 0.8049`$; `Thm R3-C*` $`3.8746^m`$ ($`d=30, m \ge 53{,}801`$), global opt $`3.8650^m`$ ($`d=60`$), and `abc` asymptotic $`(2+\varepsilon)^m`$ (`Theorem E-PP` superseded by unconditional `P7`) | Base 10 | **Conditional** (external Dec 2026 preprints) | [CONDITIONAL_BOUNDS.md](docs/CONDITIONAL_BOUNDS.md), [verify_conditional_bounds.py](verify/verify_conditional_bounds.py) |

---

## Repository Layout

```text
├── README.md
├── LICENSE
├── docs/
│   ├── RESULTS.md                  # Consolidated results, barriers, and open frontier
│   ├── MULTIBASE_ATLAS.md          # 31-base atlas and the five base-10 obstructions
│   ├── PROPORTIONAL_PREFIX.md      # Self-contained proofs of Theorems P1–P9 + identity (PP)
│   ├── A2_M3_4_TIERD.md            # Branch A2 m3=4 Tier D Mod-27 theorem & barriers
│   ├── EFFECTIVE_BOUND.md          # Explicit effective bound via Bugeaud–Laurent (1996)
│   └── CONDITIONAL_BOUNDS.md       # Conditional (V)/ATG benchmarks (separate from unconditional tier)
├── data/
│   ├── multibase_215_solutions.json
│   └── certificates/
│       ├── singletons10_m6_500.txt
│       ├── a2_b1_2_m3_4.txt
│       └── a2_b1_1_m3_4_tierAC.txt
├── verify/
│   ├── run_all.py                  # Unified exact verification suite (zero floats, unconditional)
│   ├── verify_multibase_215.py     # Exact Fraction check of all 215 multi-base solutions
│   ├── verify_proportional_prefix.py
│   ├── verify_proportional_prefix_p5_p9.py # Theorems P5–P9 & A2-15 (zero floats, stdlib only)
│   ├── verify_singletons10_m6_500.py
│   ├── verify_a2_b1_2_m3_4.py
│   ├── verify_a2_b1_1_m3_4.py
│   ├── verify_conditional_bounds.py # Standalone check for CONDITIONAL_BOUNDS.md (stdlib only)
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

# Run fast verification suite (~13 seconds, Ubuntu & Windows CI):
#   - all 215 multi-base solutions (exact Fraction)
#   - proportional prefix Theorems P1-P9 (1 <= e <= 4,000, 13 infinite 5-power towers,
#     min(k0, t0) > 10^30) and Branch A2 m3=4 Tier D Mod-27 3-adic theorem (A2-15)
#   - self-tests for 10-singleton (e3 <= 500), Branch A2 (b1=2, m3=4), and
#     Branch A2 (b1=1, m3=4, incl. full Tier A 4,017/4,017 pairs) verifiers
python verify/run_all.py

# Optional: full zero-float sweep of all 10 one-digit singletons through e3 <= 500 (~40s)
python verify/verify_singletons10_m6_500.py

# Optional: full zero-float sweep of Branch A2 b1=2, m3=4 across all m2 >= 2 (~16 min, 6 cores)
python verify/verify_a2_b1_2_m3_4.py --workers 6

# Optional: verify conditional (V)/ATG benchmark formulas (separate from run_all.py; uses floats)
python verify/verify_conditional_bounds.py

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
- D. Ridout, *The $`p`$-adic generalization of the Thue–Siegel–Roth theorem*, Mathematika **5** (1958), 40–48.
- J. Brillhart, D. H. Lehmer, and J. L. Selfridge, *New primality criteria and factorizations of $`2^m \pm 1`$*, Math. Comp. **29** (1975), 620–647.
- H. P. Schlickewei, *The $`\mathfrak{p}`$-adic Thue–Siegel–Roth–Schmidt theorem*, Arch. Math. (Basel) **29** (1977), 267–270.
- Y. Bugeaud, *Linear forms in two $`m`$-adic logarithms and applications to Diophantine problems*, Compositio Math. **132** (2002), 137–158.
- O. Fujino, *On quasi-Albanese maps* (2024), arXiv:2402.04595.
- OpenAI `math` repository (Dec 2026 preprints and Lean 4 formalizations: `abc`, Vojta's conjecture, Beal's conjecture / spectral height inequalities on $`\mathbb{P}^1`$) — https://github.com/openai/math (Andrew Sutherland verification logs: `https://math.mit.edu/~drew/{abc,vojta,beal}/`).
- Related independent research corpus on the base-10 Exact Lift formulation (from which the torus-resolution template and the cyclotomic Kummer spectral-inequality helper bounds cited in [CONDITIONAL_BOUNDS.md](docs/CONDITIONAL_BOUNDS.md) originate — specifically `window-torus.md`, `a2-ray24-kummer.md`, and `a2-ray24-layers.md`): https://github.com/ddy314/decimal-fraction-concatenation-conjecture
