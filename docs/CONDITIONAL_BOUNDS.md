# Conditional Bounds, Analytic Benchmarks, and Scope Audit (2026-12 Preprints)

> **Strict Separation Notice.** Results in Sections 2–5 are **conditional** on external December 2026 preprints (OpenAI 2026-12-11 and 2026-12-14) and are kept strictly separate from the unconditional Lean 4 proofs and zero-float certificates in [RESULTS.md](RESULTS.md), [PROPORTIONAL_PREFIX.md](PROPORTIONAL_PREFIX.md), and [EFFECTIVE_BOUND.md](EFFECTIVE_BOUND.md). Section 1 states an **unconditional** elementary algebraic identity extracted during this analysis.
>
> **Verifier:** [verify_conditional_bounds.py](../verify/verify_conditional_bounds.py) (Python 3.10+ standard library only; separate from the zero-float unconditional suite `verify/run_all.py`).
>
> **Companion Document:** For the global Branch A2 qualitative `(V)` closure (`A2-V1`–`A2-V6`), the $`X_{\mathrm{kill}}`$ ($`\bar\kappa = -\infty`$) barrier, and unconditional Branch A2 spinoffs (`Prop A2-S10+`, `Cor A2-S10++`), see [A2_GLOBAL_VOJTA.md](A2_GLOBAL_VOJTA.md) and [verify_a2_global_vojta.py](../verify/verify_a2_global_vojta.py).

---

## Summary Table

| Target | Method / Assumption | Tier | Key Result |
|---|---|---|---|
| Proportional prefix ($`a_1=a_2, b_1=b_2`$), odd $`e \ge 21`$ | Exact $`b`$-elimination discriminant identity **`(PP)`** | **Unconditional** | $`S^2 = M^2\big(R^2(10E+1)^2 - 2(E+1)^2\big) - 4k(E+1)M`$, $`a_3/a = ((t+1)S+U)/(t(t+2))`$ |
| Proportional prefix, odd $`e \ge 21`$ | Qualitative Vojta **`(V)`** on a general $`\{2,5\}`$-torus | Conditional (Dec 11) — **superseded** | **Theorem E-PP** (finiteness; **now unconditionally superseded by Theorem P7** in [PROPORTIONAL_PREFIX.md](PROPORTIONAL_PREFIX.md)) |
| Proportional prefix, $`S^2`$ 3-term `abc` | Exact $`\{2,5\}`$-gcd reduction | Conditional (Dec 11) | Global failure: Case A $`q_{\mathrm{abc}} \le 10/13 \approx 0.7692`$, Case B $`q_{\mathrm{abc}} \le 0.9576`$ |
| Proportional prefix, Case B aux `abc` | $`5^{m_3-v_5}t_0 + 1 = 2^{m_3+s_3-1}q_B`$ | Conditional (Dec 11) | Works only for $`\kappa > 0.12361\text{–}0.39794`$ (tower-4/6 constants; Case A untouched) |
| Proportional prefix, Case B Kummer ATG | Cyclotomic $`d`$-th roots ($`x^d = -5^{m_3-v_5}t_0`$) | Conditional (Dec 14) | As $`\kappa \to 1`$: $`d=6`$ gives $`e \le 70\text{–}80`$ ($`43\text{–}48`$ with $`p=5`$ $`[0:1]`$); **global variational floor** $`\kappa > 0.8049`$ (best) / $`0.9154`$ (worst); Case A unreachable |
| One-digit prefixes (`Thm R3-C*`) | $`d = 30`$ Kummer ATG ($`x^{30} = -\sigma_5 5^{e_5}u_{\mathrm{odd}}/A_{\mathrm{num}}`$) | Conditional (Dec 14) | Explicit cutoff $`m \ge 53{,}801`$; $`3.9416^m`$ ($`10^5`$), $`3.8912^m`$ ($`4\cdot 10^5`$), asymptotic **$`3.8746^m`$** (**965×** larger $`\delta`$ than $`3.99987^m`$) |
| One-digit prefixes (`Thm R3-C*`) | Global variational optimum over all $`(d, N, a_i)`$ | Conditional (Dec 14) | Achieved at $`d = 60, N = 17`$: asymptotic **$`3.8650^m`$** (**1,038×** $`\delta`$, trims only **2.48%** of the $`k`$-strip; $`O(1)`$ additive constant not computed) |
| Dec 11 effective Vojta on 4D $`\overline{X}_{\mathrm{pp}}`$ | Single-target simulation primes (Thm 3.1(iii)) | Conditional (Dec 11) | Unusable for computation: $`\xi \ge 160 \implies H \ge 10^{27730.52}`$, plus no explicit $`Z_{\mathrm{exc}}`$ bound |

---

## 1. Unconditional $`b`$-Elimination Identity `(PP)`

From [PROPORTIONAL_PREFIX.md](PROPORTIONAL_PREFIX.md) (Theorems P1–P4), every surviving base-10 proportional-prefix solution ($`a_1 = a_2 = a`$, $`b_1 = b_2 = b`$) satisfies:
- $`d = e + 1`$, $`e \ge 21`$ odd, $`0 \le s_3 < e/2`$, $`b \mid b_3`$, $`k = b_3 / b \mid (10^e + 1)10^{m_3}`$, $`t = (10^e + 1)10^{m_3} / k`$, $`\mathrm{odd}(k) \equiv 3 \pmod 4`$;
- $`e + 3 \le m_3 \le (43e + 17)/10`$, $`v_5(k) \le \lfloor m_3/3 \rfloor`$, $`10^{m_3 - 1 - e} < k < \frac{5000}{4949} 10^{m_3 - 1 - e}`$;
- **Case A:** $`v_2(k) \le \lfloor m_3/3 \rfloor`$ (which forces $`m_3 \le 3e + 1`$);
- **Case B:** $`v_2(k) = m_3 - 1`$ (which forces $`v_2(t + 2) \ge m_3 + s_3`$).

Put $`U := (10^{e+1} + 1)10^{m_3 + s_3}`$, so $`(t + 1)H - U a = a_3`$. Substituting into $`H^2 - a_3^2 = 2 k^2 a^2`$ gives a quadratic in $`H`$:

```math
t(t + 2) H^2 - 2(t + 1) U a H + (U^2 + 2 k^2) a^2 = 0.
```

Its reduced discriminant divided by $`a^2`$ is **$`S^2 := U^2 - 2 t(t + 2) k^2 \in \mathbb{Z}_{>0}^2`$**, completely eliminating $`b`$. The positive sign $`H = ((t+1)U + S)a / (t(t+2))`$ is forced (giving $`a_3 / a = ((t+1)S + U)/(t(t+2)) > 0`$). Setting $`E := 10^e`$, $`M := 10^{m_3}`$, $`R := 10^{s_3}`$, $`u := 2^{v_2(k)} 5^{v_5(k)}`$, $`k = u k_0`$, $`k_0 t_0 = E + 1`$ ($`\gcd(k_0 t_0, 10) = 1`$), and $`y := S / M \in \mathbb{Z}[1/10]`$ yields the system **(PP)**:

```math
k_0 t_0 = E + 1, \qquad y^2 = R^2(10E + 1)^2 - 2(E + 1)^2 - 4\frac{u}{M}(E + 1)k_0.
```

This identity is **100% unconditional**, verified in [verify_proportional_prefix_p5_p9.py](../verify/verify_proportional_prefix_p5_p9.py) and [verify_conditional_bounds.py](../verify/verify_conditional_bounds.py), and serves as the starting point for the unconditional **Theorems P5–P9** in [PROPORTIONAL_PREFIX.md](PROPORTIONAL_PREFIX.md).

---

## 2. Conditional Finiteness for Odd $`e \ge 21`$ (`Theorem E-PP` — Superseded Unconditionally by Theorem P7)

> **Update (2026-12-28):** The qualitative finiteness conclusion of Theorem E-PP below is **now proved 100% unconditionally** via Ridout (1958) and Schlickewei (1977) as **Theorem P7** in [PROPORTIONAL_PREFIX.md](PROPORTIONAL_PREFIX.md). This section is retained for reference only.

**Theorem E-PP (Conditional on qualitative Vojta `(V)`).** Assuming the qualitative rational-point form **`(V)`** of Vojta's conjecture (OpenAI, Dec 11, 2026, Theorem A), base-10 proportional-prefix equations have at most finitely many coprime solutions with odd $`e \ge 21`$.

**Proof outline.** Suppose infinitely many solutions exist with $`e \to \infty`$.
1. **General $`\{2, 5\}`$-torus and small field.** Fix a nonprincipal ultrafilter along the sequence and let $`F = \{x : h(x) = o(e)\}`$ be the ordered field of small rational sequences. All quantities $`E, M, R, u, k_0, t_0, y`$ have logarithmic height $`O(e)`$ and are $`S`$-integral for $`S = \{\infty, 2, 5\}`$. Let $`\mathbb{T}`$ be the multiplicative $`\{2, 5\}`$-torus generated by $`E, M, R, u`$ (note that in Case B, $`u / M = 2^{-1} 5^{v_5 - m_3}`$ is not a power of $`10`$, so $`\mathbb{T}`$ is a general $`\{2, 5\}`$-torus rather than a purely decimal torus).
2. **Smooth resolution.** Let $`Z \subset \mathbb{T} \times \mathbb{A}^3_{(k_0, t_0, y)}`$ be the Zariski closure of the sequence, and choose a projective smooth resolution $`X \to Z`$ (avoiding any smoothness assumption on $`Z`$ itself). Qualitative **`(V)`** gives logarithmic Kodaira dimension $`\bar{\kappa}(X) \le 0`$.
3. **Transcendental case impossible.** Put $`A := R^2(10E + 1)^2 - 2(E + 1)^2 > 98 E^2 > 0`$. From `(PP)`, $`k_0 = (A - y^2) / (4 (u/M)(E + 1))`$ and $`t_0 = (E + 1) / k_0`$. If $`k_0`$ is transcendental over $`F(\mathbb{T})`$, the generic fibre $`Z_{\mathrm{gen}}`$ has coordinate ring $`F(\mathbb{T})[y, (A - y^2)^{-1}] \cong \mathbb{P}^1_y \setminus \{\infty, \pm\sqrt{A}\}`$ (geometrically irreducible with $`\bar{\kappa}(Z_{\mathrm{gen}}) = +1`$). By Fujino (2024, Theorem 6.3), $`\bar{\kappa}(X) \ge \bar{\kappa}(\mathbb{T}) + 1 = 1 > 0`$, a contradiction.
4. **Algebraic case impossible.** Thus $`k_0, t_0, y`$ are algebraic over $`F(\mathbb{T})`$. By Fujino (2024, Theorem 9.3), after normalizing $`\mathbb{T}`$ in the function field of $`X`$ and splitting by a finite power map, we have $`k_0, t_0, y \in F(t_1, \dots, t_s)`$.
   - On a general $`\{2, 5\}`$-torus, for any nonzero Laurent polynomial $`P = \sum_i c_i m_i`$ ($`c_i \in F^\times`$, $`m_i`$ distinct modulo $`F^\times`$), setting $`x_i = v_2(m_i)\log 2`$ and $`y_i = v_5(m_i)\log 5`$, the $`S`$-unit Subspace Theorem and product formula give $`\sum_{p \notin \{2,5\}} v_p(P)\log p = \max_i(x_i + y_i) - \min_i x_i - \min_i y_i + o(e)`$, which is $`o(e)`$ if and only if all $`(x_i, y_i)`$ coincide (a single monomial). Together with Laurent coprimality, $`k_0 t_0 = E + 1`$ ($`E = c W^d`$, $`c \in F_{>0}`$, $`d \ge 1`$, $`W`$ primitive on the decimal diagonal $`v_2(W) = v_5(W) = e/d + o(e)`$) forces $`k_0 = M_0 P_1(W)`$ with $`P_1 P_2 = c W^d + 1`$ and $`P_1(0) \neq 0`$. Using **both** $`v_2(k_0) = 0`$ and $`v_5(k_0) = 0`$ gives $`v_2(M_0) = v_5(M_0) = o(e)`$, hence $`M_0 \in F^\times`$ by the product formula. Absorbing $`M_0`$ into $`P_1`$ yields $`k_0 = P_1(W)`$ with $`P_1(0) > 0`$ (since $`c W^d + 1 > 0`$ on $`W > 0`$).
   - Put $`V := u / M`$ and split on the divisible subgroup $`\langle W, R \rangle_{\mathbb{Q}} \cdot F^\times`$:
     - **Subcase 4a ($`V \notin \langle W, R \rangle_{\mathbb{Q}} \cdot F^\times`$):** Extending a primitive basis for the saturation of $`\langle W, R \rangle`$ to a basis containing an independent coordinate $`U`$ appearing in $`V`$ with exponent $`\gamma \in \mathbb{Z} \setminus \{0\}`$, we have $`V = c_V W^\alpha R^\beta U^\gamma`$. Then `(PP)` becomes $`y^2 = \alpha_0 + \beta_0 U^\gamma`$ with $`\alpha_0 = A > 0`$ and $`\beta_0 \neq 0`$ independent of $`U`$. Clearing negative powers if $`\gamma < 0`$, the polynomial $`U^{|\gamma|}`$-factorization yields $`|\gamma| \ge 1`$ distinct simple nonzero roots over the algebraic closure of the base field, so it cannot be a square.
     - **Subcase 4b ($`V \in \langle W, R \rangle_{\mathbb{Q}} \cdot F^\times`$):** Since both $`W`$ and $`R`$ lie on the decimal diagonal ($`v_2 = v_5 + o(e)`$), so does $`V`$. Write $`V = c_V W^\alpha R^\beta`$ ($`\alpha, \beta \in \mathbb{Q}`$, $`c_V \in F_{>0}`$). The window bound $`1 < k / 10^{m_3 - 1 - e} < 5000/4949`$ yields $`V P_1(W) \asymp E^{-1}`$, so $`\log_{10}(V)/e = -(d + d_1)\log_{10}(W)/e + o(1)`$ where $`d_1 = \deg_W P_1 \ge 0`$. If $`R`$ is multiplicatively independent of $`W`$ modulo $`F^\times`$, then $`\log_{10} W / e`$ and $`\log_{10} R / e`$ are $`\mathbb{Q}`$-linearly independent (by the product formula on the decimal diagonal), forcing $`\beta = 0`$ and $`V = c_u W^{-d-d_1}`$ ($`c_u \in F_{>0}`$); then `(PP)` becomes $`y^2 = \alpha_1(W) R^2 - \beta_1(W)`$ with $`\alpha_1, \beta_1 \in F(W)_{>0}`$, which has distinct simple roots in an independent coordinate of $`R`$ and cannot be a square. If instead $`R = c_R W^r`$ ($`r \in \mathbb{Q}_{\ge 0}`$, $`c_R \in F_{>0}`$), then $`V = c_u W^{-d-d_1}`$ ($`c_u \in F_{>0}`$); setting $`W = Z^q`$ to clear denominators of $`r`$, the unique lowest-degree term in $`Z`$ on the right-hand side of `(PP)` is $`-4 c_u P_1(0) Z^{-q(d+d_1)}`$ (degree $`\le -1`$), whose coefficient is **strictly negative** in the ordered field $`F`$, so it cannot be a square in $`F((Z))`$, nor in any purely transcendental extension thereof. $`\blacksquare`$

---

## 3. Effective Bounds and Variational Limits on Proportional Prefix

Let $`\mu := m_3 / e`$, $`\rho := s_3 / e \in [0, 1/2)`$, $`\kappa := (\log_{10} k_0) / e \in [0, 1]`$, $`f_2 := v_2(k) / m_3`$, and $`f_5 := v_5(k) / m_3 \in [0, 1/3]`$. From $`k \asymp 10^{m_3 - 1 - e}`$, we have $`\mu(1 - f_2 \log_{10} 2 - f_5 \log_{10} 5) = 1 + \kappa + o(1)`$.

1. **Dec 11 effective Vojta (unusable):** On the 4-dimensional variety $`X_{\mathrm{pp}}`$ defined by `(PP)` with $`w_0 := u/M \in \mathbb{G}_m`$, logarithmic 4-forms satisfy $`h_{K+D}(P) \ge \frac{1}{2} e \log 10 - O(1)`$. However, the single-target simulation-prime construction (Dec 11, Theorem 3.1(iii)) requires $`H \ge 900 \xi e^{399 \xi}`$. With $`\dim X_{\mathrm{pp}} = 4`$ and $`\varepsilon \lesssim 1/40`$ ($`\xi \ge 160`$), this forces **$`H \ge 10^{27730.52}`$**. Moreover, $`Z_{\mathrm{exc}} \subset \overline{X}_{\mathrm{pp}}`$ can have dimension $`\le 3`$ and contain $`\bar{\kappa} \le 0`$ components, so Theorem A alone does not even yield automatic decidability.
2. **Three-term `abc` (Dec 11):**
   - For $`S^2 + 2 k (E + 1) M (t + 2) = M^2 R^2 (10E + 1)^2`$, removing the exact $`\{2, 5\}`$-gcd ($`g = 2^{m_3 + v_2 + 2} 5^{m_3 + v_5}`$ in Case A, $`g = 2^{2m_3 + 2s_3} 5^{m_3 + v_5}`$ in Case B) yields global failure: **Case A $`\max q_{\mathrm{abc}} = 10/13 \approx 0.7692 < 1`$**, **Case B $`\max q_{\mathrm{abc}} \le 0.9576 < 1`$**.
   - The sole equation with $`q_{\mathrm{abc}} > 1`$ is the Case B auxiliary relation $`5^{m_3 - v_5} t_0 + 1 = 2^{m_3 + s_3 - 1} q_B`$, which satisfies $`q_{\mathrm{abc}} > 1`$ precisely when $`\kappa > \frac{1 - c - \rho \log_{10} 2}{1 + c}`$ where $`c := \frac{\log_5 2}{1 - f_5}`$:
     - Worst vertex $`(f_5 = 0, \rho = 0)`$: **$`\kappa > 0.39794`$** ($`\max q_{\mathrm{abc}} = 1.7565`$);
     - Best vertex $`(f_5 = 1/3, \rho = 1/2)`$: **$`\kappa > 0.12361`$** ($`\max q_{\mathrm{abc}} = 3.5877`$);
     - Still governed by tower-4 (`EffectiveABC.lean`) / tower-6 (paper Theorem A) constants, with $`\kappa \le 0.1236`$ and **all of Case A untouched**.
3. **Unramified $`z_1 = S / (M R (10E + 1))`$ contact-to-height ratios:** Strictly below the Roth threshold $`2`$ everywhere — Case A max $`0.6000`$ (finite places $`p = 2, 5`$) / $`1.0000`$ (including $`\infty`$); Case B max $`1.1460`$ (finite) / $`1.4859`$ (including $`\infty`$).
4. **Cyclotomic Kummer spectral height inequalities (Dec 14, Theorem 10.2 & Lemma 10.3):** Setting $`x^d = -5^{m_3 - v_5} t_0`$ in Case B gives $`v_2(x^d - 1) \ge (m_3 + s_3 - 1)\log 2`$, $`h(x) = \frac{2}{d} e \log 10 + O(1)`$, and tame ramification cost $`D \le (1 - \kappa) e \log 10 + O(1)`$ for primes $`p \nmid 10 d`$:
   - **`d = 30` (11 layers, additive constant `40,000`):** worst vertex $`\kappa \ge 0.95 \implies e \lesssim 29{,}161`$ ($`\kappa \to 1: e \lesssim 9{,}553`$); best vertex $`\kappa \ge 0.90 \implies e \lesssim 15{,}366`$ ($`\kappa \to 1: e \lesssim 4{,}768`$);
   - **`d = 12` (3 layers, additive constant `10,000`):** best vertex works down to $`\kappa > 0.8603`$ ($`\kappa = 0.90 \implies e \le 44{,}706`$; $`\kappa \to 1: e \le 12{,}701`$);
   - **`d = 6` (8 layers on $`[2/3, 4/3)`$, additive constant $`15.1\text{–}17.3`$):** in the limit $`\kappa \to 1`$ at the best vertex, **$`e \le 69.5\text{–}79.7`$** (adding the $`p = 5`$ flag $`[0:1]`$ extends to $`\kappa > 0.946`$ with $`e \le 42.5\text{–}47.5`$ as $`\kappa \to 1`$; note that finite $`t_0 > 1`$ adds at most $`\frac{5}{6}\log t_0`$ to $`\mathcal{D}_E`$);
   - **Global variational floor across all cyclotomic $`d`$ and all layer profiles $`(N, a_1, \dots, a_N)`$:** For each layer $`i \ge 1`$ with nested interval $`I_i = [a_i, 2 - a_i)`$, write $`R(a) = \frac{1}{a} - \frac{1}{2-a}`$, $`J(a) = 1 - \frac{1}{2-a} - \frac{1}{2}\log(a(2-a))`$, and tame loss $`b_i = \lfloor i/2 \rfloor - \frac{1}{d}\mathbf{1}_{2 \mid i}`$. Since $`J'(a) = \frac{a}{2} R'(a)`$, the unique global maximizer of $`J(a) - c_i R(a)`$ on $`(0, 1]`$ is $`a_i^* = \min(1, 2 c_i)`$, automatically monotone ($`a_1^* \le a_2^* \le \dots`$). Solving over all $`d \ge 6`$ and $`N \ge 1`$ yields absolute floors:
     - Best vertex $`(f_5 = 1/3, \rho = 1/2)`$: **$`\kappa > 0.8049`$** (attained at $`d = 30, N = 7`$);
     - Worst vertex $`(f_5 = 0, \rho = 0)`$: **$`\kappa > 0.9154`$** (attained at $`d = 30, N = 9`$).
     Hence **at least 80.5% of Case B and 100% of Case A are unreachable** by cyclotomic Kummer spectral inequalities regardless of $`d, N,`$ or interval choices.

---

## 4. One-Digit Prefixes (`Thm R3-C*`) Under Spectral Height Inequalities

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

## 5. External Preprint Scope and Three Structural Barriers

Direct inspection of the public `openai/math` repository and Andrew Sutherland's Lean v4.34.1 verification logs (as of 2026-12-28) separates four distinct layers:

1. **Family 383 (Dec 11, 2026 — `abc` & Vojta):** Sutherland verified `drew/abc/` (1,189 modules, 248,201 lines) and `drew/vojta/` (1,789 modules, 374,926 lines). However, `EffectiveABC.lean` encodes a **4-fold exponential tower** (paper Theorem A: 6-fold tower $`\mathrm{tow}_6(10^{15}N)`$), `EffectiveVojta.lean` proves only `Partrec` existence with no closed-form degree/height bound on $`Z_{\mathrm{exc}}`$, and the simulation-prime step (Theorem 3.1(iii)) forces $`H \ge 900 \xi e^{399\xi} \ge 10^{176.24}`$ even at $`\xi = 1`$. Human peer review of the PDFs remains incomplete.
2. **Family 385 (Dec 14, 2026 — Beal & ATG):** Sutherland verified `drew/beal/` (925 modules, 176,218 lines). Documentation (`lean/docs/385.md`) explicitly states that **Theorems 2.1, 8.4, 10.2 and Lemma 10.3** of the companion spectral-height manuscript are **not** formalized there; nevertheless, `OAI/NumberTheory/Beal/Spectral.lean` and `Cyclic/Global.lean` **do** kernel-verify a single-band rank-2 ($`\mathbb{P}^1`$) spectral height inequality and cyclic Kummer consequence with realistic additive budgets (no exponential tower).
3. **Three structural barriers blocking a full base-10 resolution:**
   - **Rank-2 ($`\mathbb{P}^1`$) and symmetric-block barrier:** The spectral engine acts on $`\mathbb{P}^1`$ (rank 2) and symmetric powers of 2D flags; multi-variable / non-arithmetic-progression weight systems escape it.
   - **Unfactored 1-full prime ramification ($`\mathcal{D}_E`$) and `abc` ceiling:** Unlike Beal's equation ($`a^x + b^y = c^z`$, where all terms are $`m`$-full), our residual equations carry unfactored 1-full integers ($`u_{\mathrm{odd}}, t_0, q_B, b_1, b_2`$), whose prime factors create ramification loss $`\mathcal{D}_E`$ upon taking $`d`$-th roots and trap fixed-$`k = 1`$ below $`2^m`$.
   - **High-dimensional exceptional sets & finite combinatorics:** High-dimensional effective Vojta does not output equations for $`Z_{\mathrm{exc}}`$, while finite cores such as Branch A2 $`m_3 = 4`$ Tier D (`1,185` pairs, $`b_3 \le 9999`$, $`4 \nmid b_3`$) are combinatorial quadratic-residue problems orthogonal to asymptotic height inequalities.
