# Three-Term Decimal Concatenation Conjecture

[![Verify](https://github.com/Koni4749/concat_conjecture/actions/workflows/ci.yml/badge.svg)](https://github.com/Koni4749/concat_conjecture/actions/workflows/ci.yml)

## Problem Statement

Let $`\mathrm{concat}_\beta(x_1, x_2, x_3)`$ denote the base-$`\beta`$ concatenation of three positive integers written without leading zeros (for example, $`\mathrm{concat}_{10}(12, 345, 67) = 1234567`$).

**Conjecture ($`\beta = 10`$).** There do not exist positive integers $`a_1, a_2, a_3, b_1, b_2, b_3`$ with $`\gcd(a_i, b_i) = 1`$ for $`i \in \{1, 2, 3\}`$ such that

```math
\left(\frac{a_1}{b_1}\right)^2 + \left(\frac{a_2}{b_2}\right)^2 + \left(\frac{a_3}{b_3}\right)^2 = \left(\frac{\mathrm{concat}_{10}(a_1, a_2, a_3)}{\mathrm{concat}_{10}(b_1, b_2, b_3)}\right)^2.
```

**Current status:** Open. No coprime base-10 solution is known. (Without the coprimality condition $`\gcd(a_i, b_i) = 1`$, base-10 solutions exist, such as $`(3/1)^2 + (58/2)^2 + (72/16)^2 = (35872/1216)^2`$.)

This repository packages a curated, self-contained set of **Lean 4 kernel proofs**, **zero-float exact C/Python verifiers**, and **analytic bounds** focused on the **base-10 (`n = 3`) conjecture**:

- **Proportional prefixes ($`a_1/b_1 = a_2/b_2`$):** **Lean 4 kernel proofs** of `P1–P6` (all-base $`b \mid b_3, d \ge e`$; base-10 $`d = e`$, all even $`e \ge 2 \to \infty`$, 100% of Case A across all odd $`e \ge 3 \to \infty`$, Case B locks, and $`\Phi_5`$ infinite $`5`$-power towers), plus **unconditional global finiteness (`P7`)**, 13 certified infinite $`5`$-power towers (`P6`), $`\min(k_0, t_0) > 10^{30}`$ (`P8b`), and zero-float closure of all $`1 \le e \le 4{,}000`$ (`P9`).
- **Branch A2 ($`m_3 = 4`$, all $`m_2 \ge 2 \to \infty`$):** **71.23 billion effective tuples** closed with zero survivors — sealing 100% of $`b_1 = 2`$, 100% of $`4 \mid b_3`$, and 100% of $`c_{2,\mathrm{odd}} = 1`$ — plus the Mod-27 3-adic elimination theorem (`A2-15`) on Tier D.
- **One-digit prefixes ($`1 \le b_1, b_2 \le 9`$):** explicit effective exponential bound $`10^k < 10^9 \cdot (3.99987)^m`$ and zero-float closure of all 10 surviving mixed-sign singletons through $`e_3 \le 500`$.
- **Why base 10 is unique:** exact verification of **215 coprime solutions across 31 integer bases**, showing base 10 is the unique unsolved base in $`2 \le \beta \le 16`$ and the sole base $`\le 49`$ subject to five simultaneous structural obstructions.

### Base $`2 \le \beta \le 20`$ Status at a Glance

Base **10** is the **unique unsolved base in $`2 \le \beta \le 16`$** (and one of only three unsolved bases $`\le 20`$):

| Base $`\beta`$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | **10** | 11 | 12 | 13 | 14 | 15 | 16 | **17** | 18 | 19 | **20** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|:---:|---:|---:|---:|---:|---:|---:|:---:|---:|---:|:---:|
| Verified solutions | 11 | 6 | 9 | 13 | 1 | 39 | 68 | 2 | **Open** | 4 | 1 | 13 | 2 | 2 | 10 | **0*** | 5 | 1 | **0*** |

*\*Bases 17 (35.92B lattice points) and 20 (35.01B lattice points) remain open after large-scale conic hunts; 15 additional solved bases (12 explicit + 3 chain) appear in $`22 \le \beta \le 1151`$ (see [MULTIBASE_ATLAS.md](docs/MULTIBASE_ATLAS.md)).*

---

## Summary of Results and Verification Levels

Results are grouped into **6 core tracks** (base-10 (`n = 3`) first) with explicit verification tiers:

| Result | Scope | Verification Tier | Source |
|---|---|---|---|
| **Proportional prefixes ($`a_1/b_1 = a_2/b_2`$):** all-base $`b \mid b_3, d \ge e`$ (`P1–P2`); base-10 $`d = e`$ & all even $`e \ge 2`$ (`P3`), **Case A 100% (`P5`)**, **13 infinite $`5`$-power towers (`P6`)**, **unconditional finiteness (`P7`)**, **$`\min(k_0, t_0) > 10^{30}`$ (`P8b`)**, and **all $`1 \le e \le 4{,}000`$ (`P9`)** | Base 10 (`P1–P2`: all $`\beta \ge 2`$) | **Lean 4 kernel (`P1–P6`) + Analytic + Exact Python** (zero floats) | [ProportionalPrefix.lean](lean/ConcatConjecture/ProportionalPrefix.lean), [ProportionalPrefixP5P6.lean](lean/ConcatConjecture/ProportionalPrefixP5P6.lean), [PROPORTIONAL_PREFIX.md](docs/PROPORTIONAL_PREFIX.md), [verify_proportional_prefix_p5_p9.py](verify/verify_proportional_prefix_p5_p9.py) |
| **Branch A2 ($`m_3 = 4`$, all $`m_2 \ge 2 \to \infty`$):** **100% of $`b_1 = 2`$** (19.33B tuples) + **83.0% of $`b_1 = 1`$** (`5,791/6,976` pairs, 51.90B tuples $`\implies`$ **100% of $`4 \mid b_3`$ & $`c_{2,\mathrm{odd}} = 1`$**), plus **Tier D Mod-27 theorem (`A2-15`) & barriers** | Base 10 | **Exact C + Python** (zero floats) | [verify_a2_b1_2_m3_4.py](verify/verify_a2_b1_2_m3_4.py), [verify_a2_b1_1_m3_4.py](verify/verify_a2_b1_1_m3_4.py), [A2_M3_4_TIERD.md](docs/A2_M3_4_TIERD.md) |
| **One-digit prefixes ($`1 \le b_1, b_2 \le 9`$):** explicit effective bound **$`10^k < 10^9 \cdot (3.99987)^m`$** (Bugeaud–Laurent 1996) + all 10 surviving mixed-sign singletons closed for $`6 \le e_3 \le 500`$ | Base 10 | **Analytic + Exact C/Python** (zero floats) | [EFFECTIVE_BOUND.md](docs/EFFECTIVE_BOUND.md), [verify_singletons10_m6_500.py](verify/verify_singletons10_m6_500.py) |
| **Base-10 foundations:** immutable `IsSolution` spec, A1/A2/DD trichotomy, `NormMod9`, universal 2/5-adic laws (`F1–F6`) | Base 10 | **Lean 4 kernel** | [Statement.lean](lean/ConcatConjecture/Statement.lean), [Foundations/](lean/ConcatConjecture/Foundations/) |
| **General-base obstructions & 31-base atlas:** symmetric A1 ($`4 \mid \beta`$, $`\beta = 4^r`$) & DD ($`2 \mid \beta`$) obstructions + **215 verified coprime solutions** (base-10 uniqueness in $`2 \le \beta \le 16`$ & 5 obstructions) | All $`\beta \ge 2`$ | **Lean 4 kernel + Exact `Fraction`** | [GeneralBaseLaws.lean](lean/ConcatConjecture/GeneralBaseLaws.lean), [MULTIBASE_ATLAS.md](docs/MULTIBASE_ATLAS.md), [verify_multibase_215.py](verify/verify_multibase_215.py) |
| **Conditional benchmarks & Branch A2 global `(V)`** *(separate external-preprint tier)*: **Branch A2 global `(V)`** (`A2-V1`–`V6`: 100% conic algebraicity, all $`\{2,5\}`$-smooth $`b_2, b_3`$, all $`\log\widetilde{D} = o(m_2)`$ incl. $`L \mid B`$, plus $`X_{\mathrm{kill}}`$ $`\bar\kappa = -\infty`$ barrier & unconditional `Prop A2-S10+`/`Cor A2-S10++`); **Vojta/ATG benchmarks** (`Thm R3-C*` $`3.8650^m`$, Case B $`\kappa > 0.8049`$) | Base 10 | **Conditional** (Dec 2026 preprints + Fujino 2017/2024; §1 & §7.4 unconditional) | [A2_GLOBAL_VOJTA.md](docs/A2_GLOBAL_VOJTA.md), [verify_a2_global_vojta.py](verify/verify_a2_global_vojta.py), [CONDITIONAL_BOUNDS.md](docs/CONDITIONAL_BOUNDS.md), [verify_conditional_bounds.py](verify/verify_conditional_bounds.py) |

---

## Repository Layout

```text
├── README.md
├── LICENSE
├── docs/
│   ├── RESULTS.md                  # Consolidated results, barriers, and open frontier
│   ├── PROPORTIONAL_PREFIX.md      # Self-contained proofs of Theorems P1–P9 + Lemma P0
│   ├── A2_M3_4_TIERD.md            # Branch A2 m3=4 Tier D Mod-27 theorem & barriers
│   ├── EFFECTIVE_BOUND.md          # Explicit effective bound via Bugeaud–Laurent (1996)
│   ├── MULTIBASE_ATLAS.md          # 31-base atlas and the five base-10 obstructions
│   ├── CONDITIONAL_BOUNDS.md       # Conditional (V)/ATG benchmarks (separate from unconditional tier)
│   └── A2_GLOBAL_VOJTA.md          # Branch A2 global (V) closure, X_kill barrier, & unconditional S10+ spinoffs
├── data/
│   ├── multibase_215_solutions.json
│   └── certificates/
│       ├── singletons10_m6_500.txt
│       ├── a2_b1_2_m3_4.txt
│       └── a2_b1_1_m3_4_tierAC.txt
├── verify/
│   ├── run_all.py                  # Unified exact verification suite (6/6, zero floats, unconditional)
│   ├── verify_proportional_prefix_p5_p9.py # Theorems P5–P9 & A2-15 (zero floats, stdlib only)
│   ├── verify_singletons10_m6_500.py
│   ├── verify_a2_b1_2_m3_4.py
│   ├── verify_a2_b1_1_m3_4.py
│   ├── verify_multibase_215.py     # Exact Fraction check of all 215 multi-base solutions
│   ├── verify_conditional_bounds.py # Standalone check for CONDITIONAL_BOUNDS.md (stdlib only)
│   ├── verify_a2_global_vojta.py   # Standalone exact symbolic/LP check for A2_GLOBAL_VOJTA.md (stdlib only)
│   └── kernels/
│       ├── build_kernels.py        # Cross-platform C shared-library builder (.so/.dll/.dylib)
│       ├── qr_sieve_12p.c
│       ├── cover_sieve_m34.c
│       └── cover_sieve_b11_m34.c
└── lean/                           # Curated Lean 4.36.0 + Mathlib4 proofs (9 modules, 0 sorry)
    ├── lakefile.toml
    ├── lake-manifest.json
    ├── lean-toolchain
    ├── ConcatConjecture.lean
    └── ConcatConjecture/
        ├── Statement.lean          # Immutable base-10 specification
        ├── Foundations/            # Minimal base-10 foundations (Basic, Valuations, Core, NormMod9, PadicLaws)
        ├── ProportionalPrefix.lean # d=e impossibility, all-base P1–P2, base-10 P3 (all even e)
        ├── ProportionalPrefixP5P6.lean # Lemma P0, P5 (Case A 100%), P6 (Case B locks & Φ₅ towers)
        └── GeneralBaseLaws.lean    # General-base conic laws (4|β, β=4^r, DD lower layer)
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

# Optional: verify conditional (V)/ATG benchmark formulas & Branch A2 global (V) proofs (separate from run_all.py; stdlib only)
python verify/verify_conditional_bounds.py
python verify/verify_a2_global_vojta.py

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
- O. Fujino, *On subadditivity of the logarithmic Kodaira dimension*, J. Math. Soc. Japan **69** (2017), no. 4, 1565–1581 (`arXiv:1406.2759`; Corrigendum: J. Math. Soc. Japan **72** (2020), 1181–1187).
- O. Fujino, *On quasi-Albanese maps* (2024), arXiv:2402.04595.
- OpenAI `math` repository (Dec 2026 preprints and Lean 4 formalizations: `abc`, Vojta's conjecture, Beal's conjecture / spectral height inequalities on $`\mathbb{P}^1`$) — https://github.com/openai/math (Andrew Sutherland verification logs: `https://math.mit.edu/~drew/{abc,vojta,beal}/`).
- Related independent research corpus on the base-10 Exact Lift formulation (from which the torus-resolution template and the cyclotomic Kummer spectral-inequality helper bounds cited in [CONDITIONAL_BOUNDS.md](docs/CONDITIONAL_BOUNDS.md) originate — specifically `window-torus.md`, `a2-ray24-kummer.md`, and `a2-ray24-layers.md`): https://github.com/ddy314/decimal-fraction-concatenation-conjecture
