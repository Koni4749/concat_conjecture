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

- **Proportional prefixes ($`a_1/b_1 = a_2/b_2`$):** **Lean 4 kernel proofs** of `P1–P6` and the zero-computation Case B core of `P10–P16` (all-base $`b \mid b_3, d \ge e`$; base-10 $`d = e`$, all even $`e \ge 2 \to \infty`$, 100% of Case A, Case B locks & $`\Phi_5`$ towers, symbolic $`s_3 = (e-1)/2`$ elimination, **Universal QR Law closing $`u_2 = \square / a_Y' = q_B / q_B = 1`$**, **Universal Mod-3 & Mod-16**, $`a = 10^e`$ rigidity & $`\Phi_5`$ tower criterion, $`\delta_a = 1`$, and $`Y_0 = \mathrm{isqrt}(5^N D_0)`$ / $`\tilde{S} \equiv 3 \pmod 4`$ / Pell-norm), plus **unconditional global finiteness (`P7`)**, $`\min(k_0, t_0) > 10^{30}`$ (`P8b`), zero-float closure of all $`1 \le e \le 4{,}000`$ (`P9`), AM-GM $`v_5 = 0`$ & 31/55 top-boundary closures, 13 general + 4 new $`a = 10^e`$ certified infinite $`5`$-power towers (`50/50` complete odd $`1 \le m \le 99`$, `17` total), and 4-fold barriers **`B-PP1–B-PP4`** (exact 1D `abc`/LFL/Pell blind spot $`\kappa \in [\log_{10} 2, \log_{10}(5/2)]`$).
- **Branch A2 ($`m_3 = 4`$, all $`m_2 \ge 2 \to \infty`$):** **100% closed (`7,291 / 7,291` pairs, `4,212` admissible $`b_3`$, `3.27 trillion` effective tuples, `0` solutions, zero floats)** — covering all of $`b_1 = 2`$ (`19.33B` tuples) and all Tiers A–D of $`b_1 = 1`$ (`51.90B` + `3.20T` tuples; sole raw survivor killed unconditionally mod `600` by 10 primes dividing $`10^{600}-1`$) — powered by the Mod-27 3-adic elimination theorem (`A2-15`) and `ExactAllP`.
- **One-digit prefixes ($`1 \le b_1, b_2 \le 9`$):** explicit effective exponential bound $`10^k < 10^9 \cdot (3.99987)^m`$ (Bugeaud–Laurent 1996) and zero-float closure of all 10 surviving mixed-sign singletons through $`e_3 \le 500`$.
- **Why base 10 is unique:** exact verification of **215 coprime solutions across 31 integer bases**, showing base 10 is the unique unsolved base in $`2 \le \beta \le 16`$ and the sole base $`\le 49`$ subject to five simultaneous structural obstructions, alongside **776.01 billion** zero-float conic lattice points searched across bases 17 and 20 (0 hits).

### Base $`2 \le \beta \le 20`$ Status at a Glance

Base **10** is the **unique unsolved base in $`2 \le \beta \le 16`$** (and one of only three unsolved bases $`\le 20`$):

| Base $`\beta`$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | **10** | 11 | 12 | 13 | 14 | 15 | 16 | **17** | 18 | 19 | **20** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|:---:|---:|---:|---:|---:|---:|---:|:---:|---:|---:|:---:|
| Verified solutions | 11 | 6 | 9 | 13 | 1 | 39 | 68 | 2 | **Open** | 4 | 1 | 13 | 2 | 2 | 10 | **0*** | 5 | 1 | **0*** |

*\*Bases 17 (**526.53B** exact-integer lattice points, `R0–R6` complete) and 20 (**249.49B** exact-integer lattice points, `R1–R4` complete) remain open after **776.01B** combined zero-float conic hunts ([multibase_17_20_hunt.txt](data/certificates/multibase_17_20_hunt.txt)); 15 additional solved bases (12 explicit + 3 chain) appear in $`22 \le \beta \le 1151`$ (see [MULTIBASE_ATLAS.md](docs/MULTIBASE_ATLAS.md)).*

---

## Summary of Results and Verification Levels

Results are grouped into **6 core tracks** (base-10 (`n = 3`) first) with explicit verification tiers:

| Result | Scope | Verification Tier | Source |
|---|---|---|---|
| **Proportional prefixes ($`a_1/b_1 = a_2/b_2`$):** all-base $`b \mid b_3, d \ge e`$ (`P1–P2`); base-10 $`d = e`$ & all even $`e \ge 2`$ (`P3`), **Case A 100% (`P5`)**, **13 + 4 infinite $`5`$-power towers (`P6, P16`, `50/50` odd $`m \le 99`$)**, **unconditional finiteness (`P7`)**, **$`\min(k_0, t_0) > 10^{30}`$ (`P8b`)**, **all $`1 \le e \le 4{,}000`$ (`P9`)**, **Case B QR/Mod-3/AM-GM/top-boundary closures (`P10–P15`) & 4-fold barriers (`B-PP1–B-PP4`)** | Base 10 (`P1–P2`: all $`\beta \ge 2`$) | **Lean 4 kernel (`P1–P6`, `P10–P16` core) + Analytic + Exact Python** (zero floats) | [ProportionalPrefix.lean](lean/ConcatConjecture/ProportionalPrefix.lean), [ProportionalPrefixP5P6.lean](lean/ConcatConjecture/ProportionalPrefixP5P6.lean), [ProportionalPrefixP10P16.lean](lean/ConcatConjecture/ProportionalPrefixP10P16.lean), [PROPORTIONAL_PREFIX.md](docs/PROPORTIONAL_PREFIX.md), [verify_proportional_prefix_p5_p9.py](verify/verify_proportional_prefix_p5_p9.py), [verify_proportional_prefix_caseB_attack.py](verify/verify_proportional_prefix_caseB_attack.py) |
| **Branch A2 ($`m_3 = 4`$, all $`m_2 \ge 2 \to \infty`$):** **100% closed (`7,291 / 7,291` pairs, `3.27T` tuples, `0` solutions)** — $`b_1 = 2`$ (`315/315`, `19.33B`) + $`b_1 = 1`$ Tiers A–C (`5,791/6,976`, `51.90B`) + Tier D (`1,185/1,185`, `3.20T`, mod-600 kill cert.), using **Mod-27 theorem (`A2-15`) & `ExactAllP`** | Base 10 | **Exact C + Python** (zero floats) | [verify_a2_b1_2_m3_4.py](verify/verify_a2_b1_2_m3_4.py), [verify_a2_b1_1_m3_4.py](verify/verify_a2_b1_1_m3_4.py), [a2_b1_1_m3_4_tierD_complete.txt](data/certificates/a2_b1_1_m3_4_tierD_complete.txt), [A2_M3_4_TIERD.md](docs/A2_M3_4_TIERD.md) |
| **One-digit prefixes ($`1 \le b_1, b_2 \le 9`$):** explicit effective bound **$`10^k < 10^9 \cdot (3.99987)^m`$** (Bugeaud–Laurent 1996) + all 10 surviving mixed-sign singletons closed for $`6 \le e_3 \le 500`$ | Base 10 | **Analytic + Exact C/Python** (zero floats) | [EFFECTIVE_BOUND.md](docs/EFFECTIVE_BOUND.md), [verify_singletons10_m6_500.py](verify/verify_singletons10_m6_500.py) |
| **Base-10 foundations:** immutable `IsSolution` spec, A1/A2/DD trichotomy, `NormMod9`, universal 2/5-adic laws (`F1–F6`) | Base 10 | **Lean 4 kernel** | [Statement.lean](lean/ConcatConjecture/Statement.lean), [Foundations/](lean/ConcatConjecture/Foundations/) |
| **General-base obstructions, 31-base atlas & 776B hunts:** symmetric A1 ($`4 \mid \beta`$, $`\beta = 4^r`$) & DD ($`2 \mid \beta`$) obstructions + **215 verified coprime solutions** (base-10 uniqueness in $`2 \le \beta \le 16`$ & 5 obstructions) + **776.01B** zero-float hunts for bases 17 (`526.53B`) & 20 (`249.49B`) | All $`\beta \ge 2`$ | **Lean 4 kernel + Exact `Fraction` + Exact C++20** | [GeneralBaseLaws.lean](lean/ConcatConjecture/GeneralBaseLaws.lean), [MULTIBASE_ATLAS.md](docs/MULTIBASE_ATLAS.md), [verify_multibase_215.py](verify/verify_multibase_215.py), [multibase_17_20_hunt.txt](data/certificates/multibase_17_20_hunt.txt), [tools/concat_hunt.cpp](tools/concat_hunt.cpp) |
| **Conditional benchmarks & Branch A2 global `(V)`** *(separate external-preprint tier)*: **Branch A2 global `(V)`** (`A2-V1`–`V6`: 100% conic algebraicity, all $`\{2,5\}`$-smooth $`b_2, b_3`$, all $`\log\widetilde{D} = o(m_2)`$ incl. $`L \mid B`$, plus $`X_{\mathrm{kill}}`$ $`\bar\kappa = -\infty`$ barrier & unconditional `Prop A2-S10+`/`Cor A2-S10++`); **Vojta/ATG benchmarks** (`Thm R3-C*` $`3.8650^m`$, Case B $`\kappa > 0.8049`$) | Base 10 | **Conditional** (Dec 2026 preprints + Fujino 2017/2024; §1 & §7.4 unconditional) | [A2_GLOBAL_VOJTA.md](docs/A2_GLOBAL_VOJTA.md), [verify_a2_global_vojta.py](verify/verify_a2_global_vojta.py), [CONDITIONAL_BOUNDS.md](docs/CONDITIONAL_BOUNDS.md), [verify_conditional_bounds.py](verify/verify_conditional_bounds.py) |

---

## Repository Layout

```text
├── README.md
├── LICENSE
├── docs/
│   ├── RESULTS.md                  # Consolidated results, barriers, and open frontier
│   ├── PROPORTIONAL_PREFIX.md      # Self-contained proofs of Theorems P1–P16 + Lemma P0 + Barriers B-PP1–B-PP4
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
│       ├── a2_b1_1_m3_4_tierAC.txt
│       ├── a2_b1_1_m3_4_tierD_complete.txt # Tier D (3.20T) + full m3=4 closure & mod-600 kill cert.
│       └── multibase_17_20_hunt.txt # Base-17 (526.53B) & Base-20 (249.49B) exact conic hunt summary
├── tools/
│   ├── concat_hunt.cpp             # Standalone zero-dependency, zero-float C++20 2-genus conic hunter
│   └── Makefile                    # Build & 7-seed --selftest target for concat_hunt.cpp
├── verify/
│   ├── run_all.py                  # Unified exact verification suite (7/7, zero floats, unconditional)
│   ├── verify_proportional_prefix_p5_p9.py # Theorems P5–P9 & A2-15 (zero floats, stdlib only)
│   ├── verify_proportional_prefix_caseB_attack.py # Case B Theorems P10–P16 & Barriers B-PP1–B-PP4 (zero floats, stdlib only)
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
└── lean/                           # Curated Lean 4.36.0 + Mathlib4 proofs (10 modules, 0 sorry)
    ├── lakefile.toml
    ├── lake-manifest.json
    ├── lean-toolchain
    ├── ConcatConjecture.lean
    └── ConcatConjecture/
        ├── Statement.lean          # Immutable base-10 specification
        ├── Foundations/            # Minimal base-10 foundations (Basic, Valuations, Core, NormMod9, PadicLaws)
        ├── ProportionalPrefix.lean # d=e impossibility, all-base P1–P2, base-10 P3 (all even e)
        ├── ProportionalPrefixP5P6.lean   # Lemma P0, P5 (Case A 100%), P6 (Case B locks & Φ₅ towers)
        ├── ProportionalPrefixP10P16.lean # Case B P10–P16 core (s₃≤(e-3)/2, QR u₂≠□/q_B≥3, Mod-3/16, a=10^e, δ_a=1, Pell)
        └── GeneralBaseLaws.lean    # General-base conic laws (4|β, β=4^r, DD lower layer)
```

---

## Quick Reproduction

### 1. Exact Python & C Verifiers (Zero Floats)

Requires Python 3.10+ (standard library only) and a C compiler (`clang` or `gcc`, optional override via `CC=...`).

```bash
# Build native C kernels (.so on Linux, .dylib on macOS, .dll on Windows)
python verify/kernels/build_kernels.py

# Run fast verification suite (~15 seconds, Ubuntu & Windows CI):
#   - all 215 multi-base solutions (exact Fraction)
#   - proportional prefix Theorems P1-P9 (1 <= e <= 4,000, 13 infinite 5-power towers,
#     min(k0, t0) > 10^30) and Branch A2 m3=4 Tier D Mod-27 3-adic theorem (A2-15)
#   - proportional prefix Case B Theorems P10-P16 & Barriers B-PP1-B-PP4 (zero-float QR/Mod-3/
#     AM-GM/top-boundary closures, 4 new a=10^e towers m in {37,49,73,89} [50/50 complete], exact Fraction barriers)
#   - self-tests for 10-singleton (e3 <= 500), Branch A2 (b1=2, m3=4), and
#     Branch A2 (b1=1, m3=4, incl. full Tier A 4,017/4,017 pairs) verifiers
python verify/run_all.py

# Optional: full base-2 PRP sweep across all 135 prime m in [643, 1600] (~9s)
python verify/verify_proportional_prefix_caseB_attack.py --full-prp

# Optional: full zero-float sweep of all 10 one-digit singletons through e3 <= 500 (~40s)
python verify/verify_singletons10_m6_500.py

# Optional: full zero-float sweep of Branch A2 b1=2, m3=4 across all m2 >= 2 (~16 min, 6 cores)
python verify/verify_a2_b1_2_m3_4.py --workers 6

# Optional: verify conditional (V)/ATG benchmark formulas & Branch A2 global (V) proofs (separate from run_all.py; stdlib only)
python verify/verify_conditional_bounds.py
python verify/verify_a2_global_vojta.py

# Optional: full zero-float sweep of Branch A2 b1=1, m3=4 Part 1 + Tiers A-C (~54 min, 4 cores; resume-safe)
python verify/verify_a2_b1_1_m3_4.py --tier AC --workers 4

# Optional: build & run 7-seed multi-base recovery self-test of the standalone C++20 conic hunter (Linux/macOS/MinGW g++)
make -C tools test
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
