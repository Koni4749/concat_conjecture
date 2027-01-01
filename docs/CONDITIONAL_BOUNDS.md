# Conditional Bounds, Analytic Benchmarks, and Scope Audit (2026-12 Preprints)

> **Strict Separation Notice.** Results in this document are **conditional** on external December 2026 preprints (OpenAI 2026-12-11 and 2026-12-14) and are kept strictly separate from the unconditional Lean 4 proofs and zero-float certificates in [RESULTS.md](RESULTS.md), [PROPORTIONAL_PREFIX.md](PROPORTIONAL_PREFIX.md), and [EFFECTIVE_BOUND.md](EFFECTIVE_BOUND.md).
>
> **Unconditional Proportional-Prefix Baseline.** The exact $`b`$-elimination identity **`(PP)`** (`Lemma P0`), 100% closure of Case A (`Theorem P5`), unconditional qualitative finiteness (`Theorem P7`, superseding our earlier conditional Vojta proof), and zero-float closure of all $`1 \le e \le 4{,}000`$ (`Theorem P9`) are proved unconditionally in [PROPORTIONAL_PREFIX.md](PROPORTIONAL_PREFIX.md). Consequently, Section 1 below focuses on the remaining **Case B ($`v_2(k) = m_3 - 1`$, odd $`e \ge 4{,}001`$)** frontier.
>
> **Verifier:** [verify_conditional_bounds.py](../verify/verify_conditional_bounds.py) (Python 3.10+ standard library only; separate from the zero-float unconditional suite `verify/run_all.py`).
>
> **Companion Document:** For the global Branch A2 qualitative `(V)` closure (`A2-V1`–`A2-V6`), the $`X_{\mathrm{kill}}`$ ($`\bar\kappa = -\infty`$) barrier, and unconditional Branch A2 spinoffs (`Prop A2-S10+`, `Cor A2-S10++`), see [A2_GLOBAL_VOJTA.md](A2_GLOBAL_VOJTA.md) and [verify_a2_global_vojta.py](../verify/verify_a2_global_vojta.py).

---

## Summary Table

| Target | Method / Assumption | Tier | Key Result |
|---|---|---|---|
| Proportional prefix Case B, $`S^2`$ 3-term `abc` | Exact $`\{2,5\}`$-gcd reduction | Conditional (Dec 11) | Global failure: $`q_{\mathrm{abc}} \le 0.9576 < 1`$ (Case A $`\le 10/13`$, now closed unconditionally by `P5`) |
| Proportional prefix Case B, aux `abc` | $`5^{m_3-v_5}t_0 + 1 = 2^{m_3+s_3-1}q_B`$ | Conditional (Dec 11) | Works only for $`\kappa > 0.12361\text{–}0.39794`$ (tower-4/6 constants) |
| Proportional prefix Case B, Kummer ATG | Cyclotomic $`d`$-th roots ($`x^d = -5^{m_3-v_5}t_0`$) | Conditional (Dec 14) | As $`\kappa \to 1`$: $`d=6`$ gives $`e \le 70\text{–}80`$ ($`43\text{–}48`$ with $`p=5`$ $`[0:1]`$); **global variational floor** $`\kappa > 0.8049`$ (best) / $`0.9154`$ (worst) |
| One-digit prefixes (`Thm R3-C*`) | $`d = 30`$ Kummer ATG ($`x^{30} = -\sigma_5 5^{e_5}u_{\mathrm{odd}}/A_{\mathrm{num}}`$) | Conditional (Dec 14) | Explicit cutoff $`m \ge 53{,}801`$; $`3.9416^m`$ ($`10^5`$), $`3.8912^m`$ ($`4\cdot 10^5`$), asymptotic **$`3.8746^m`$** (**965×** larger $`\delta`$ than $`3.99987^m`$) |
| One-digit prefixes (`Thm R3-C*`) | Global variational optimum over all $`(d, N, a_i)`$ | Conditional (Dec 14) | Achieved at $`d = 60, N = 17`$: asymptotic **$`3.8650^m`$** (**1,038×** $`\delta`$, trims only **2.48%** of the $`k`$-strip; $`O(1)`$ additive constant not computed) |
| Dec 11 effective Vojta on 4D $`\overline{X}_{\mathrm{pp}}`$ | Single-target simulation primes (Thm 3.1(iii)) | Conditional (Dec 11) | Unusable for computation: $`\xi \ge 160 \implies H \ge 10^{27730.52}`$, plus no explicit $`Z_{\mathrm{exc}}`$ bound |

---

## 1. Effective Bounds and Variational Limits on Proportional Prefix (Case B)

Let $`\mu := m_3 / e`$, $`\rho := s_3 / e \in [0, 1/2)`$, $`\kappa := (\log_{10} k_0) / e \in [0, 1]`$, $`f_2 := v_2(k) / m_3`$, and $`f_5 := v_5(k) / m_3 \in [0, 1/3]`$. From $`k \asymp 10^{m_3 - 1 - e}`$, we have $`\mu(1 - f_2 \log_{10} 2 - f_5 \log_{10} 5) = 1 + \kappa + o(1)`$. By [PROPORTIONAL_PREFIX.md](PROPORTIONAL_PREFIX.md) (`Lemma P0` and `Theorems P5, P9`), every surviving proportional-prefix solution lies in **Case B ($`v_2(k) = m_3 - 1`$, odd $`e \ge 4{,}001`$)** and satisfies the exact $`b`$-elimination equation `(PP)`.

1. **Dec 11 effective Vojta (unusable):** On the 4-dimensional variety $`X_{\mathrm{pp}}`$ defined by `(PP)` with $`w_0 := u/M \in \mathbb{G}_m`$, logarithmic 4-forms satisfy $`h_{K+D}(P) \ge \frac{1}{2} e \log 10 - O(1)`$. However, the single-target simulation-prime construction (Dec 11, Theorem 3.1(iii)) requires $`H \ge 900 \xi e^{399 \xi}`$. With $`\dim X_{\mathrm{pp}} = 4`$ and $`\varepsilon \lesssim 1/40`$ ($`\xi \ge 160`$), this forces **$`H \ge 10^{27730.52}`$**. Moreover, $`Z_{\mathrm{exc}} \subset \overline{X}_{\mathrm{pp}}`$ can have dimension $`\le 3`$ and contain $`\bar{\kappa} \le 0`$ components, so Theorem A alone does not even yield automatic decidability.
2. **Three-term `abc` (Dec 11):**
   - For $`S^2 + 2 k (E + 1) M (t + 2) = M^2 R^2 (10E + 1)^2`$, removing the exact $`\{2, 5\}`$-gcd ($`g = 2^{2m_3 + 2s_3} 5^{m_3 + v_5}`$ in Case B) yields global failure: **Case B $`\max q_{\mathrm{abc}} \le 0.9576 < 1`$** (and $`10/13 \approx 0.7692`$ in Case A).
   - The sole equation with $`q_{\mathrm{abc}} > 1`$ is the Case B auxiliary relation $`5^{m_3 - v_5} t_0 + 1 = 2^{m_3 + s_3 - 1} q_B`$, which satisfies $`q_{\mathrm{abc}} > 1`$ precisely when $`\kappa > \frac{1 - c - \rho \log_{10} 2}{1 + c}`$ where $`c := \frac{\log_5 2}{1 - f_5}`$:
     - Worst vertex $`(f_5 = 0, \rho = 0)`$: **$`\kappa > 0.39794`$** ($`\max q_{\mathrm{abc}} = 1.7565`$);
     - Best vertex $`(f_5 = 1/3, \rho = 1/2)`$: **$`\kappa > 0.12361`$** ($`\max q_{\mathrm{abc}} = 3.5877`$);
     - Still governed by tower-4 (`EffectiveABC.lean`) / tower-6 (paper Theorem A) constants, with $`\kappa \le 0.1236`$ completely untouched (matching the unconditional `B-PP3` blind spot in [PROPORTIONAL_PREFIX.md](PROPORTIONAL_PREFIX.md)).
3. **Unramified $`z_1 = S / (M R (10E + 1))`$ contact-to-height ratios:** Strictly below the Roth threshold $`2`$ everywhere — Case B max $`1.1460`$ (finite places $`p = 2, 5`$) / $`1.4859`$ (including $`\infty`$).
4. **Cyclotomic Kummer spectral height inequalities (Dec 14, Theorem 10.2 & Lemma 10.3):** Setting $`x^d = -5^{m_3 - v_5} t_0`$ in Case B gives $`v_2(x^d - 1) \ge (m_3 + s_3 - 1)\log 2`$, $`h(x) = \frac{2}{d} e \log 10 + O(1)`$, and tame ramification cost $`D \le (1 - \kappa) e \log 10 + O(1)`$ for primes $`p \nmid 10 d`$:
   - **`d = 30` (11 layers, additive constant `40,000`):** worst vertex $`\kappa \ge 0.95 \implies e \lesssim 29{,}161`$ ($`\kappa \to 1: e \lesssim 9{,}553`$); best vertex $`\kappa \ge 0.90 \implies e \lesssim 15{,}366`$ ($`\kappa \to 1: e \lesssim 4{,}768`$);
   - **`d = 12` (3 layers, additive constant `10,000`):** best vertex works down to $`\kappa > 0.8603`$ ($`\kappa = 0.90 \implies e \le 44{,}706`$; $`\kappa \to 1: e \le 12{,}701`$);
   - **`d = 6` (8 layers on $`[2/3, 4/3)`$, additive constant $`15.1\text{–}17.3`$):** in the limit $`\kappa \to 1`$ at the best vertex, **$`e \le 69.5\text{–}79.7`$** (adding the $`p = 5`$ flag $`[0:1]`$ extends to $`\kappa > 0.946`$ with $`e \le 42.5\text{–}47.5`$ as $`\kappa \to 1`$; note that finite $`t_0 > 1`$ adds at most $`\frac{5}{6}\log t_0`$ to $`\mathcal{D}_E`$);
   - **Global variational floor across all cyclotomic $`d`$ and all layer profiles $`(N, a_1, \dots, a_N)`$:** For each layer $`i \ge 1`$ with nested interval $`I_i = [a_i, 2 - a_i)`$, write $`R(a) = \frac{1}{a} - \frac{1}{2-a}`$, $`J(a) = 1 - \frac{1}{2-a} - \frac{1}{2}\log(a(2-a))`$, and tame loss $`b_i = \lfloor i/2 \rfloor - \frac{1}{d}\mathbf{1}_{2 \mid i}`$. Since $`J'(a) = \frac{a}{2} R'(a)`$, the unique global maximizer of $`J(a) - c_i R(a)`$ on $`(0, 1]`$ is $`a_i^* = \min(1, 2 c_i)`$, automatically monotone ($`a_1^* \le a_2^* \le \dots`$). Solving over all $`d \ge 6`$ and $`N \ge 1`$ yields absolute floors:
     - Best vertex $`(f_5 = 1/3, \rho = 1/2)`$: **$`\kappa > 0.8049`$** (attained at $`d = 30, N = 7`$);
     - Worst vertex $`(f_5 = 0, \rho = 0)`$: **$`\kappa > 0.9154`$** (attained at $`d = 30, N = 9`$).
     Hence **at least 80.5% of Case B is unreachable** by cyclotomic Kummer spectral inequalities regardless of $`d, N,`$ or interval choices.

---

## 2. One-Digit Prefixes (`Thm R3-C*`) Under Spectral Height Inequalities

Unconditionally, [EFFECTIVE_BOUND.md](EFFECTIVE_BOUND.md) proves $`10^k < 10^9 \cdot (3.99987)^m`$ ($`\delta = 1.3 \times 10^{-4}`$) via Bugeaud–Laurent (1996, Théorème 4), from the 2-adic equation

```math
v_2(5^{e_5} u_{\mathrm{odd}} + \sigma_5 A_{\mathrm{num}}) \ge m - 9, \qquad e_5 \le 2m + 3, \quad A_{\mathrm{num}} \le 374{,}625 < 5^8,
```

together with $`10^k < 20{,}893 \cdot 4^m / u_{\mathrm{odd}}`$ ($`m \ge 121, k \ge 7`$). Setting $`x^d = -\sigma_5 5^{e_5} u_{\mathrm{odd}} / A_{\mathrm{num}}`$ ($`t \neq 0, 1`$ for $`m \ge 18`$, since $`e_5 \ge 29 > 8`$) and applying OpenAI 2026-12-14 Theorem 10.2 & Lemma 10.3:

1. **Explicit `d = 30` bound (11 layers, additive constant `40,000`):** Here $`[\mathbb{Q}(\mu_{30}, t^{1/30}) : \mathbb{Q}] \le 240 \le 15{,}000`$, $`x`$ is tamely ramified at all $`p \ge 7`$, $`W \ge (m - 21)\log 2`$ (using $`v_2(30) = 1`$ and margin $`11\log 2`$), $`h(x) \le \frac{1}{30}((2m+3)\log 5 + \log u_{\mathrm{odd}})`$, and $`D \le \log u_{\mathrm{odd}} + \log 374{,}625`$. Collecting all additive terms ($`40{,}344.32`$) yields:
   - Exact breakeven: **$`m \ge 53{,}801`$**;
   - $`m \ge 100{,}000`$: $`\frac{\log u_{\mathrm{odd}}}{m} \ge 0.014715 \implies`$ base **$`3.9416^m`$** ($`\delta = 0.0584`$, **449×** improvement over Bugeaud–Laurent);
   - $`m \ge 400{,}000`$: $`\frac{\log u_{\mathrm{odd}}}{m} \ge 0.027566 \implies`$ base **$`3.8912^m`$** ($`\delta = 0.1088`$, **837×** improvement);
   - Asymptotic ($`m \to \infty`$): $`\frac{\log u_{\mathrm{odd}}}{m} \ge 0.031850 \implies`$ base **$`3.8746^m`$** ($`\delta = 0.1254`$, **965×** improvement).
   - *(Note on $`p = 5`$ flag $`[0:1]`$:)* Adding $`[0:1]`$ at $`p = 5`$ fails on the $`\varepsilon_g = -1`$ half of active automorphisms (inversion flips $`[0:1] \mapsto [1:0]`$, creating a negative pivot). Restricting to $`\varepsilon_g = +1`$ halves the active fraction and doubles the flag-height penalty from $`2\log 2`$ to $`4\log 2`$, making the net asymptotic margin **negative** ($`-0.0228 < 0`$) even with the $`p = 5`$ contact added.
2. **Global variational optimum across all cyclotomic $`d`$ and all $`(N, a_1, \dots, a_N)`$:** Using the same closed-form layer optimizer $`a_i^* = \min(1, 2 c_i)`$ with flag cost $`\frac{\phi(d)}{4}\log 2`$, the unique global minimum base occurs at **`d = 60, N = 17`** ($`a_1 \approx 0.156`$, $`\theta \approx 0.03434`$): **$`3.8650^m`$** ($`\delta = 0.1350`$, **1,038×** improvement; $`O(1)`$ additive constant is not explicitly bounded for $`d = 60`$, and primes $`p \le 11`$ must be absorbed into the full-field term). Beyond $`d = 60`$, the linear flag cost $`\phi(d)`$ outpaces the logarithmic gain $`J(a_1) \sim \frac{1}{2}\log d`$, so the base retreats back toward $`4^m`$ ($`d = 120: 3.9025^m`$, $`d = 420: 3.9564^m`$, $`d = 2520: 3.9918^m`$).

### Perspective: Analytic Leap vs. Conjecture Ceiling

| Method | Status | Bound ($`10^k < C \cdot B^m`$) | Improvement $`\delta = 4 - B`$ | Share of $`k`$-strip trimmed |
|---|---|---|---|---|
| Elementary (`Thm R3-4`) | Unconditional | $`4.00000^m`$ ($`k < 0.60206 m`$) | $`0`$ | `0.00%` |
| Bugeaud–Laurent 1996 (`Thm R3-C*`) | Unconditional | $`3.99987^m`$ ($`k < 0.60205 m`$) | $`1.3 \times 10^{-4}`$ (1×) | `0.002%` |
| Dec 14 ATG, $`d = 30`$ | Conditional | **$`3.8746^m`$** ($`k < 0.58823 m`$) | **$`0.1254`$** (965×) | `2.30%` |
| Dec 14 ATG, global opt ($`d = 60`$) | Conditional | **$`3.8650^m`$** ($`k < 0.58715 m`$) | **$`0.1350`$** (1,038×) | **`2.48%`** |
| Classical `abc` conjecture | Conjecture / Dec 11 | $`2.0000^m`$ ($`k < 0.30103 m`$) | $`2.0000`$ | `50.00%` |
| **Target: eliminating fixed $`k = 1`$** | Goal | $`O(1)`$ ($`k = 1`$) | — | **`100%`** |

Removing the $`(\log b')^2`$ penalty via continuous frequency integration is a genuine ~1,000× leap in effective $`p`$-adic approximation. Yet even the global cyclotomic Kummer optimum ($`3.8650^m`$) trims only **2.48%** of the exponent strip, and the fixed-$`k = 1`$ core sits strictly **below the `abc` ceiling ($`2^m`$)**.

**Why `abc` gives $`(2 + \varepsilon)^m`$ (and why it does not supersede ATG at concrete $`m`$):** Writing the same 2-adic equation as $`5^{e_5} u_{\mathrm{odd}} + \sigma_5 A_{\mathrm{num}} = 2^{v_2(h) - v_2(F)} q_2`$ ($`q_2 \in \mathbb{Z}`$ odd, $`v_2(h) - v_2(F) \ge m - 9`$, $`2m - 7 \le e_5 \le 2m + 3`$, $`A_{\mathrm{num}} \le 374{,}625`$) and dividing out $`g_0 := \gcd(5^{e_5} u_{\mathrm{odd}}, A_{\mathrm{num}}) \le A_{\mathrm{num}} = O(1)`$ produces a primitive 3-term equation with largest term $`\ge 5^{e_5} u_{\mathrm{odd}} / g_0 = \Omega(5^{2m} u_{\mathrm{odd}})`$ and $`|q_2 / g_0| = O(5^{2m} u_{\mathrm{odd}} / 2^m)`$. Hence $`\mathrm{rad} \le 10\, u_{\mathrm{odd}} A_{\mathrm{num}} |q_2 / g_0| = O(5^{2m} u_{\mathrm{odd}}^2 / 2^m)`$. Applying `abc` ($`\max \ll_\eta \mathrm{rad}^{1+\eta}`$) yields $`5^{2m} u_{\mathrm{odd}} \ll_\eta (5^{2m} u_{\mathrm{odd}}^2 / 2^m)^{1+\eta}`$, so $`u_{\mathrm{odd}} \gg_\varepsilon 2^{(1-\varepsilon)m}`$ and substituting into $`10^k < 20{,}893 \cdot 4^m / u_{\mathrm{odd}}`$ gives $`10^k \ll_\varepsilon (2 + \varepsilon)^m`$ (leaving fixed $`k = 1`$ unreachable). Under the Dec 11 `abc` preprint, however, the implied constant is a 4-fold (Lean) / 6-fold (paper) exponential tower, so for concrete $`m`$ the $`d = 30`$ ATG bound ($`3.8746^m`$, active from $`m \ge 53{,}801`$) still takes effect far earlier.

---

## 3. External Preprint Scope and Three Structural Barriers

Direct inspection of the public `openai/math` repository and Andrew Sutherland's Lean v4.34.1 verification logs (as of 2026-12-28) separates four distinct layers:

1. **Family 383 (Dec 11, 2026 — `abc` & Vojta):** Sutherland verified `drew/abc/` (1,189 modules, 248,201 lines) and `drew/vojta/` (1,789 modules, 374,926 lines). However, `EffectiveABC.lean` encodes a **4-fold exponential tower** (paper Theorem A: 6-fold tower $`\mathrm{tow}_6(10^{15}N)`$), `EffectiveVojta.lean` proves only `Partrec` existence with no closed-form degree/height bound on $`Z_{\mathrm{exc}}`$, and the simulation-prime step (Theorem 3.1(iii)) forces $`H \ge 900 \xi e^{399\xi} \ge 10^{176.24}`$ even at $`\xi = 1`$. Human peer review of the PDFs remains incomplete.
2. **Family 385 (Dec 14, 2026 — Beal & ATG):** Sutherland verified `drew/beal/` (925 modules, 176,218 lines). Documentation (`lean/docs/385.md`) explicitly states that **Theorems 2.1, 8.4, 10.2 and Lemma 10.3** of the companion spectral-height manuscript are **not** formalized there; nevertheless, `OAI/NumberTheory/Beal/Spectral.lean` and `Cyclic/Global.lean` **do** kernel-verify a single-band rank-2 ($`\mathbb{P}^1`$) spectral height inequality and cyclic Kummer consequence with realistic additive budgets (no exponential tower).
3. **Three structural barriers blocking a full base-10 resolution:**
   - **Rank-2 ($`\mathbb{P}^1`$) and symmetric-block barrier:** The spectral engine acts on $`\mathbb{P}^1`$ (rank 2) and symmetric powers of 2D flags; multi-variable / non-arithmetic-progression weight systems escape it.
   - **Unfactored 1-full prime ramification ($`\mathcal{D}_E`$) and `abc` ceiling:** Unlike Beal's equation ($`a^x + b^y = c^z`$, where all terms are $`m`$-full), our residual equations carry unfactored 1-full integers ($`u_{\mathrm{odd}}, t_0, q_B, b_1, b_2`$), whose prime factors create ramification loss $`\mathcal{D}_E`$ upon taking $`d`$-th roots and trap fixed-$`k = 1`$ below $`2^m`$.
   - **High-dimensional exceptional sets & finite combinatorics:** High-dimensional effective Vojta does not output equations for $`Z_{\mathrm{exc}}`$, while finite cores such as Branch A2 $`m_3 = 4`$ Tier D (`1,185` pairs, $`b_3 \le 9999`$, $`4 \nmid b_3`$) are combinatorial quadratic-residue problems orthogonal to asymptotic height inequalities.
