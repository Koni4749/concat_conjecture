# Consolidated Results and Open Frontier

## 1. Setup and Branch Partition

Let $`a_1, a_2, a_3, b_1, b_2, b_3 \in \mathbb{Z}_{>0}`$ with $`\gcd(a_i, b_i) = 1`$, digit lengths $`d_i = \mathrm{digits}_{10}(a_i)`$, $`e_i = \mathrm{digits}_{10}(b_i)`$, and digit shifts $`s_i = d_i - e_i`$. Put

```math
A = \mathrm{concat}_{10}(a_1, a_2, a_3), \qquad B = \mathrm{concat}_{10}(b_1, b_2, b_3), \qquad L = \mathrm{lcm}(b_1, b_2, b_3).
```

Clearing denominators in $`\sum_{i=1}^3 (a_i/b_i)^2 = (A/B)^2`$ yields the integer sphere and word system:

```math
y_1^2 + y_2^2 + y_3^2 = H^2, \qquad B H = L A, \qquad y_i = \frac{L}{b_i} a_i.
```

Any solution lies outside the normal region ($`s_3 \le 0`$ and $`s_2 + s_3 \le 0`$) and falls into one of three exhaustive branches:
- **Branch A1** ($`s_3 \le 0`$, $`s_2 + s_3 > 0`$): write $`g = -s_3 \ge 0`$ and $`k = s_2 + s_3 \ge 1`$.
- **Branch DD** ($`s_3 \ge 1`$, $`s_2 + s_3 \ge 1`$): double-dominance regime.
- **Branch A2** ($`s_3 \ge 1`$, $`s_2 + s_3 \le 0`$): forces $`s_3 = 1`$, $`s_2 = -1`$, and $`b_1 \in \{1, 2\}`$.

---

## 2. Main Verified Results

### 2.1 Proportional Prefixes ($`a_1 / b_1 = a_2 / b_2`$)
See [PROPORTIONAL_PREFIX.md](PROPORTIONAL_PREFIX.md), [ProportionalPrefix.lean](../lean/ConcatConjecture/ProportionalPrefix.lean), [ProportionalPrefixP5P6.lean](../lean/ConcatConjecture/ProportionalPrefixP5P6.lean), and [verify_proportional_prefix_p5_p9.py](../verify/verify_proportional_prefix_p5_p9.py).

- **All bases $`\beta \ge 2`$ (Lean 4 certified):** Coprimality forces $`a_1 = a_2`$, $`b_1 = b_2`$, **$`b \mid b_3`$**, and $`(b_3 / b) \mid (\beta^e + 1)\beta^{m_3}`$; moreover, **$`d < e`$ is impossible** in every base $`\beta \ge 2`$ (without even assuming coprimality).
- **Base 10 — Equal-digit prefixes & all even $`e \ge 2 \to \infty`$ closed (Lean 4 certified, zero computation):** Every solution satisfies $`d = e + 1`$, $`0 \le s_3 < e / 2`$, $`\mathrm{odd}(k) \equiv 3 \pmod 4`$ unconditionally, and $`e + 3 \le m_3 \le (43 e + 17)/10`$, eliminating $`d = e`$ and all even $`e = 2r \ge 2`$.
- **Lemma P0 & Theorem P5 — 100% of Case A closed (Lean 4 certified, zero computation):** Substituting $`(t+1)H - U a = a_3`$ into $`H^2 - a_3^2 = 2 k^2 a^2`$ cancels $`b`$ completely, yielding $`S^2 = M^2(R^2(10E+1)^2 - 2(E+1)^2) - 4k(E+1)M`$. Combining $`(-10/k_0) = +1`$ with exact 5-adic and 2-adic valuations of **`(PP)`** eliminates **100% of Case A ($`v_2(k) \le \lfloor m_3/3 \rfloor`$) across all odd $`e \ge 3 \to \infty`$**. Every remaining solution lies in **Case B ($`v_2(k) = m_3 - 1`$)** with even $`N := m_3 - v_5`$, $`\{k_0 \bmod 40, t_0 \bmod 40\} = \{7, 23\}`$, $`v_2(5^N t_0 + 1) = M_2 \ge N - 1`$, exact $`v_2(5^N + k_0) = e`$, and exact square-splitting (all Lean 4 certified).
- **Theorem P6 (13 infinite $`5`$-power towers & odd $`1 \le m \le 99`$ classification):** The $`\Phi_5`$ tower criterion and four small infinite towers ($`m \in \{1, 7, 13, 19\}`$, incl. Lucas witness $`a = 22`$ for 19-digit $`p_{19}`$) are **Lean 4 certified**; deterministic recursive Lucas / Brillhart–Lehmer–Selfridge (1975, Thm 5) certificate trees (zero floats, stdlib only) seal all 13 primitive bases $`m \in \{1, 7, 13, 19, 29, 31, 43, 53, 61, 67, 71, 293, 641\}`$ (up to 640-digit $`p_{640}`$) and classify all 50 odd $`1 \le m \le 99`$ with zero gaps.
- **Theorem P7 (Unconditional global finiteness):** Ridout (1958) and Schlickewei (1977) over $`S = \{\infty, 2, 5\}`$ ($`n = 2`$ and $`n = 3`$) prove that **at most finitely many** coprime base-10 proportional-prefix solutions exist unconditionally (superseding conditional `Theorem E-PP`).
- **Theorems P8, P8b & P9 ($`\min(k_0, t_0) > 10^{30}`$ and all $`1 \le e \le 4{,}000`$ closed, zero floats):** A 3-way zero-float integer sweep closes **all $`1 \le e \le 4{,}000`$** ($`b_1 = b_2 < 10^{4000}`$, `0` survivors, `~0.8s`); combined with Bugeaud–Laurent (1996, Thm 4 & Cor 1) and a 128-bit sweep over even $`N \in [4{,}294, 4{,}003{,}000]`$, this unconditionally proves **$`\min(k_0, t_0) > 10^{30}`$** for all $`e \ge 3 \to \infty`$. Bugeaud (2002, Thm 2, $`m = 8, \mu = 4`$) sharpens this to $`\log t_0 > 5.21 \times 10^{-4}(m_3 - 1) > 7.45 \times 10^{-4} e`$ and $`\log k_0 > 4.70 \times 10^{-4} e`$.

### 2.2 Branch A2 ($`m_3 = 4`$, All $`m_2 \ge 2 \to \infty`$)
See [verify_a2_b1_2_m3_4.py](../verify/verify_a2_b1_2_m3_4.py), [a2_b1_2_m3_4.txt](../data/certificates/a2_b1_2_m3_4.txt), [verify_a2_b1_1_m3_4.py](../verify/verify_a2_b1_1_m3_4.py), and [a2_b1_1_m3_4_tierAC.txt](../data/certificates/a2_b1_1_m3_4_tierAC.txt).

- **Complete zero-float closure at $`b_1 = 2, m_3 = 4`$ (all $`m_2 \ge 2 \to \infty`$):**
  - **Case A2 & Case B** (9 surviving $`(m_2, b_2, b_3)`$ triples): 0 solutions (`< 0.1s`).
  - **Case A1, Part 1 ($`2 \le m_2 \le 11`$)**: 195 admissible $`b_3`$, 1,820 tested $`b_2`$, 231 exact quadratic checks, 0 solutions (`0.84s`).
  - **Case A1, Part 2 ($`m_2 \ge 12 \to \infty`$)**: all 315 admissible $`(b_3, c_2)`$ pairs (49 with $`D_3 = 1`$ and 266 with $`D_3 > 1`$), `53,113,904` $`q`$-values / `19,329,888,384` effective tuples filtered by Stage-1 + Stage-2 period-1440 covering sieve (`cover_sieve_m34.c`) to `2,869` survivors, all eliminated by exact period-10080 prime chains and discrete logarithms (`0` real survivors, `972.96s` on 6 cores).
- **Structural collapse & 83.0% zero-float closure at $`b_1 = 1, m_3 = 4`$ (all $`m_2 \ge 2 \to \infty`$):**
  - **Structural reduction:** Unconditionally forces $`5163 \le b_3 \le 9999`$, $`5 \nmid b_2`$ ($`F = 0`$), $`25 \nmid b_3`$ ($`J \le 1`$), $`v_2(b_3) \neq 2`$, and eliminates Case B (26 triples) and Case A2 (27 triples) with 0 solutions — compressing all candidates into Case A1 (`4,017` admissible $`b_3`$, `6,976` $`(b_3, c_2)`$ pairs).
  - **Case A1, Part 1 ($`2 \le m_2 \le 11`$ + 4 boundary slices for $`b_3 \in \{6144, 8192\}`$):** `82,576` tested $`b_2`$, `5,978` exact quadratic checks, 0 solutions (`5.25s`).
  - **Case A1, Part 2 ($`m_2 \ge 12 \to \infty`$, Tiers A–C):** `5,791 / 6,976` pairs (**83.01%**, completely sealing `2,893 / 4,017 = 72.02%` of admissible $`b_3`$), `79,059,465` $`q`$-values / **`51,896,504,009` (51.90 billion) effective tuples** filtered by the 22-prime bucketed period-1440 covering sieve (`cover_sieve_b11_m34.c`) to `7,609` survivors, all eliminated by exact period-10080 prime chains and discrete logarithms (`0` real survivors, `3,211.77s` on 4 cores, zero floats).
  - **Global corollaries across all of Branch A2 $`m_3 = 4`$ ($`\forall b_1 \in \{1, 2\},\ \forall m_2 \ge 2 \to \infty`$):**
    1. **$`4 \mid b_3`$ is 100% closed** (combining $`b_1 = 2`$, $`v_2(b_3) \neq 2`$, and all `911/911` pairs with $`8 \mid b_3`$ across Tiers A, B1, B2).
    2. **$`c_{2,\mathrm{odd}} = 1`$ (no shared odd prime $`p \equiv 1 \pmod 4`$ between $`b_2`$ and $`b_3`$) is 100% closed** across all `4,017 / 4,017` admissible $`b_3`$ (Tier A).
  - **Tier D Mod-27 3-adic theorem & barriers ([A2_M3_4_TIERD.md](A2_M3_4_TIERD.md)):** On the remaining `1,185` Tier D pairs (62.4% in $`a = 0, b_3 \equiv 2 \pmod 3`$), **Theorem A2-15** eliminates **`27.16%`** (`30.04%` with $`m_2 \bmod 3`$ pinning; `18.06%`/`21.30%` strictly post-$`9 \nmid q`$) for $`b_3 \equiv 2, 5 \pmod 9, a_1 \in \{2, 4, 8\}`$ and **`15.64%`** for $`a_1 = 6`$, while proving local $`2`$-, $`5`$-, and $`\mathbb{Z}[i]`$/conic-bundle barriers and an `ExactAllP` prime-$`q_0`$ floor of **`34.3%–61.6%`** (yielding `~15×–20×` practical speedup for a `~1–2` GPU-hour port, while ruling out a $`100\times`$ local elimination).

### 2.3 One-Digit Prefixes ($`1 \le b_1, b_2 \le 9`$)
See [EFFECTIVE_BOUND.md](EFFECTIVE_BOUND.md), [verify_singletons10_m6_500.py](../verify/verify_singletons10_m6_500.py), and [singletons10_m6_500.txt](../data/certificates/singletons10_m6_500.txt).

For $`m = e_3 \ge 6`$ in Branch A1 ($`g = m - d_3 > 0`$, $`k = d_2 + d_3 - m - 1 \ge 1`$), the $`2`$-adic and $`5`$-adic sign choices $`(\sigma_2, \sigma_5) \in \{\pm 1\}^2`$ split candidates into same-sign ($`\sigma_2 = \sigma_5`$) and mixed-sign ($`\sigma_2 = -\sigma_5`$) families:
- **Elementary upper bound:** $`10^k < 2{,}090 \cdot 4^m`$ uniformly across all 81 pairs and all $`m \ge 6`$ (with strict $`10^k < 4^m`$ on 10 pairs, and $`10^k < 0.01122 \cdot 4^m`$ on the minimal singleton $`(7, 5)`$).
- **Explicit effective exponential improvement below $`4^m`$:** Applying Bugeaud–Laurent (1996, Théorème 4) yields $`10^k < 10^9 \cdot (3.99987)^m`$ for all $`m \ge 6`$ ($`\delta = 1.3 \times 10^{-4}`$), sharpened to $`10^k < 20{,}893 \cdot (3.99987)^m`$ for $`m \ge 400{,}000`$, and $`10^k < 3 \cdot (3.99987)^m`$ for all $`m \ge 6`$ on $`(7, 5)`$.
- **Zero-float closure of all 10 surviving mixed-sign singletons for $`6 \le e_3 \le 500`$ (all $`k \ge 1 \to \infty`$):** Exact 2-adic/5-adic Hensel root pinning combined with a 12-prime modular quadratic-residue C sieve (`qr_sieve_12p.c`) and arbitrary-precision Python `isqrt` confirms **0 solutions** across all 10 pairs (`8,332,023` pre-QR candidates $`\to`$ `15,756` QR survivors $`\to`$ `0` solutions in `41.26s`).
- **Structural barriers on $`(7, 5)`$:** Local congruences (all $`p`$ + real arc) are solvable for all $`m \ge 14`$, the auxiliary discriminant squares $`Q_1, Q_2, Q_3 = \square`$ are exact algebraic consequences of the conic system, and the base residue $`w_0(m) \bmod 2^{2m-12}`$ is non-periodic, ruling out purely local or finite covering-prime closures.

### 2.4 Multi-Base Atlas and General-Base Obstructions
See [MULTIBASE_ATLAS.md](MULTIBASE_ATLAS.md), [GeneralBaseLaws.lean](../lean/ConcatConjecture/GeneralBaseLaws.lean), and [verify_multibase_215.py](../verify/verify_multibase_215.py).

- **215 verified coprime solutions** across **28 explicit bases** ($`\beta \in \{2..219\}`$) plus 3 large-chain bases ($`\{386, 475, 1151\}`$), totaling **31 solved bases** (all verified in exact `Fraction` arithmetic).
- **Base 10 is the unique unsolved base for $`2 \le \beta \le 16`$** (consecutive 15-base range), and the only remaining unsolved bases for $`\beta \le 20`$ are $`\{10, 17, 20\}`$.
- **Zero Branch A2 solutions across all 31 solved bases** ($`0 / 215`$).
- **Symmetric A1 obstruction (Lean 4 certified):** For every even base $`4 \mid \beta`$ whose odd part of $`\beta + 1`$ has all prime factors $`\equiv 1 \pmod 4`$ — in particular for the entire infinite family $`\beta = 4^r`$ ($`r \ge 1`$) — the standard symmetric A1 family $`b = m(1, 1, c_3)`$, $`s = (0, 1, 0)`$ with $`L_0 \mid B_0`$ has **zero solutions** for all $`e_3 \ge 1`$. Consistent with this theorem, base $`16 = 4^2`$ was solved by an **asymmetric** family $`b = k(6, 7, 32)`$ (10 coprime solutions).
- **Five simultaneous base-10 obstructions:** Base $`\beta = 10`$ is the unique base in $`2 \le \beta \le 49`$ simultaneously subject to (A) even dyadic constraints ($`2 \mid \beta`$), (B) composite two-prime pincer ($`\omega(\beta) \ge 2`$), (C) $`v_2 = v_p = 1`$ mod-3 conflict ($`\beta \equiv 2 \pmod 4`$), (D) internal capture of the split prime $`5 \equiv 1 \pmod 4`$ ($`5 \mid \beta`$, $`\beta < 25^{v_5(\beta)}`$), and (E) the squared inert-prime mod-9 obstruction ($`3^2 \mid \beta - 1`$).

### 2.5 Conditional Benchmarks & Branch A2 Global `(V)` (Separate External-Preprint Tier)
See [A2_GLOBAL_VOJTA.md](A2_GLOBAL_VOJTA.md), [verify_a2_global_vojta.py](../verify/verify_a2_global_vojta.py), [CONDITIONAL_BOUNDS.md](CONDITIONAL_BOUNDS.md), and [verify_conditional_bounds.py](../verify/verify_conditional_bounds.py). Kept strictly separate from the unconditional results above:
- **Branch A2 global qualitative `(V)` (`Theorems A2-V1`–`A2-V6`, `Cor. A2-V6a`):** Under qualitative **`(V)`** alone (using Fujino 2017, Cor. 1.6 on the affine normalization $`Z_0^{\mathrm{norm}} \to \mathbb{T}'`$ and Fujino 2024, Thms. 4.3, 6.3, 9.3), **100% of Branch A2** satisfies global conic algebraicity (`A2-V2`, exact primal-dual LP certificates across all regimes and both 2-adic tie lines, minimum $`+0.088531\ldots > 0`$), **all $`\{2, 5\}`$-smooth $`b_2`$ and $`b_3`$** are finite (`A2-V3, V4`), and **all $`\log\widetilde{D} = o(m_2)`$** (including global $`L \mid B`$, Tail-dom $`c_{2,\{2,5\}\text{-free}} = 1`$ / $`c_{2,\mathrm{odd}} = 1`$, Deep-even $`c_u = 1`$, and all $`\log c_u = o(m_2)`$ slices of `(31,51)/(527,3)`) are finite (`A2-V5, V6`). On the sole remaining transcendental-$`\widetilde{D}`$ frontier ($`\log\widetilde{D} \ge \eta m_2`$), an explicit conic 3-fold $`X_{\mathrm{kill}} \to V_3`$ with **$`\bar\kappa(X_{\mathrm{kill}}) = -\infty`$** (carrying an exact rational physical A2 point) and a universal $`j = 1`$ two-square family prove qualitative `(V)` + $`\bar\kappa`$ cannot close it alone. Unconditional spinoffs include **Prop. A2-S10+ & Cor. A2-S10++** (100% emptiness of $`f \ge e + m_2`$ in the 5-adic plus-gap and of `2C-ii-B` for all $`m_2, m_3 \ge 1`$) and the exact 3-line proof of the sharpened Gaussian-norm criterion $`g_- + g_+ > 1`$.
- **Proportional prefix, odd $`e \ge 21`$:** Conditional qualitative finiteness (`Theorem E-PP`) under Vojta **`(V)`** is **now unconditionally superseded by Theorem P7** ([PROPORTIONAL_PREFIX.md](PROPORTIONAL_PREFIX.md)); effective cyclotomic Kummer spectral bounds reach only Case B $`\kappa > 0.8049`$ (best) / $`0.9154`$ (worst), with $`e \le 70\text{–}80`$ ($`d=6`$) as $`\kappa \to 1`$.
- **One-digit prefixes (`Thm R3-C*`):** Conditional on Dec 14 spectral height inequalities, the $`d = 30`$ bound improves Bugeaud–Laurent's $`3.99987^m`$ to **$`3.8746^m`$** ($`m \ge 53{,}801`$, **965×** larger $`\delta`$), and the global variational optimum ($`d = 60, N = 17`$) reaches asymptotic **$`3.8650^m`$** (**1,038×** $`\delta`$, trimming only `2.48%` of the $`k`$-strip). Fixed $`k = 1`$ lies below the classical `abc` ceiling ($`2^m`$).

---

## 3. Scope and Open Questions

1. **Global base-10 conjecture:** Remains open.
2. **Proportional prefix ($`a_1 = a_2, b_1 = b_2`$):** Unconditionally finite (Theorem P7), with Case A 100% closed (Theorem P5), 13 infinite $`5`$-power towers sealed (Theorem P6), and all $`1 \le e \le 4{,}000`$ sealed (Theorem P9). Sole remaining base-10 frontier is **Case B ($`v_2(k) = m_3 - 1`$), odd $`e \ge 4{,}001`$, even $`N \ge 5{,}728`$, and $`\min(k_0, t_0) > 10^{30}`$** (Theorem P8b).
3. **One-digit prefixes ($`1 \le b_1, b_2 \le 9`$):** Obtaining an *effective* absolute upper bound on $`e_3`$ (even for fixed $`k = 1`$ on the singleton $`(7, 5)`$) remains open.
4. **Branch A2 ($`b_1 = 1, m_3 = 4`$ & global conditional frontier):** Unconditionally at $`m_3 = 4`$, Part 1 and Tiers A–C (`5,791 / 6,976` pairs = `83.0%`, including 100% of $`4 \mid b_3`$ and 100% of $`c_{2,\mathrm{odd}} = 1`$) are closed, leaving only **Tier D** (`1,185` pairs = `17.0%`, all with $`4 \nmid b_3`$ and large shared primes $`p \equiv 1 \pmod 4 \mid \gcd(b_2, b_3)`$). Globally under qualitative **`(V)`**, Theorems A2-V1–V6 ([A2_GLOBAL_VOJTA.md](A2_GLOBAL_VOJTA.md)) reduce all of Branch A2 to the single remaining exponential-common-divisor frontier $`\log\widetilde{D} \ge \eta m_2`$, where $`X_{\mathrm{kill}}`$ ($`\bar\kappa = -\infty`$) shows qualitative `(V)` + $`\bar\kappa`$ is insufficient.
5. **Multi-base sparsity:** Bases $`\beta = 17`$ (35.92 billion lattice points searched, 0 solutions) and $`\beta = 20`$ (35.01 billion lattice points searched, 0 solutions) remain the only unsolved bases $`\le 20`$ besides $`\beta = 10`$.
