# Branch A2 Global Reduction Under Qualitative Vojta `(V)` and Exact Geometric Barriers

> **Strict Separation Notice.** Theorems **A2-V1 through A2-V6** and Corollary **A2-V6a** (Sections 2–6) are **conditional** on the qualitative rational-point form **`(V)`** of Vojta's conjecture (OpenAI, Dec 11, 2026, Theorem A) together with published birational-geometry theorems of O. Fujino (2017, 2024). They are kept strictly separate from the unconditional Lean 4 proofs and zero-float certificates in [RESULTS.md](RESULTS.md), [PROPORTIONAL_PREFIX.md](PROPORTIONAL_PREFIX.md), [A2_M3_4_TIERD.md](A2_M3_4_TIERD.md), and [EFFECTIVE_BOUND.md](EFFECTIVE_BOUND.md).
>
> **Unconditional Spinoffs.** Section 1 (**Theorem A2-T0**, **Proposition A2-S10+**, **Corollary A2-S10++**, and **`2C-ii-B` emptiness**), the algebraic identities in Sections 2–3 (`F10(5)` discriminant, `C04` duals, `2B-ii` dyadic unit lock), the $`\mathrm{dP}_6`$ classification in Section 6, and the sharpened Gaussian-norm lowest-term criterion in Section 7.4 (**$`g_- + g_+ > 1`$**) are **100% unconditional**.
>
> **Verifier:** [verify_a2_global_vojta.py](../verify/verify_a2_global_vojta.py) — Python 3.10+ standard library only (zero external packages), combining exact symbolic polynomial verification over $`\mathbb{Q}`$ with exact fraction-free primal-dual LP certificates over $`\mathbb{Q}(\log 2, \log 5)`$ and rigorous `Fraction` interval arithmetic. Kept separate from the unconditional CI suite `verify/run_all.py`.

---

## 0. Setup, Notation, and Summary of Results

In base-10 **Branch A2** ($`s_3 = 1`$, $`s_2 = -1`$, $`m_2 \ge 2`$), the following unconditional baseline facts are already known (see [RESULTS.md](RESULTS.md) and `ddy314/decimal-fraction-concatenation-conjecture`, `a2-reduction.md` & `a2-special-denominators.md`):
- $`b_1 \in \{1, 2\}`$, leaving exactly **13 first blocks** $`(b_1, a_1)`$: $`(1, 1\text{..}8)`$ with $`1 < r_3 < 2`$, and $`(2, 5, 7, 9, 11, 13)`$ with $`1 < r_3 < 6/5`$;
- Odd tails ($`2 \nmid b_3`$) satisfy $`m_3 \le 6`$ and are finite (effectively bounded);
- Every fixed $`m_3`$ has an effective upper bound on $`m_2`$, every fixed significand $`r`$ has finitely many solutions, and $`\{2, 5\}`$-smooth $`b_2`$ with $`C \equiv 1 \pmod 4`$ is closed;
- Globally, $`10 m_3 < 43 m_2`$ (and $`7 m_3 < 18 m_2`$ in the 5-adic plus-gap).

Hence every hypothetical infinite Branch A2 sequence satisfies

```math
b_1 \in \{1, 2\}, \qquad 2 \mid b_3, \qquad m_2 \to \infty, \qquad m_3 \to \infty, \qquad 10 m_3 < 43 m_2,
```

and splits into two disjoint channels:
1. **Deep-even channel ($`f > \max(e, g)`$):** $`b_2`$ is 2-adically dominant ($`g = e + m_2 + m_3`$, $`f \ge g + 2`$, $`L = 5^\lambda`$, Types I–III).
2. **Tail-dominance channel ($`g > \max(e, f)`$):** $`b_3`$ is 2-adically dominant ($`g < d_2 + m_3`$).

Write $`T = 10^{m_2}`$, $`U = 10^{m_3}`$, $`E = T U = 10^{m_2 + m_3}`$, $`Q = b_1 T + b_2`$, $`\beta = Q U + b_3`$, $`C_2 = b_1 E + b_3`$, and valuations

```math
e = v_2(b_1) \in \{0, 1\}, \quad f = v_2(b_2), \quad g = v_2(b_3) \ge 1, \quad F = v_5(b_2), \quad J = v_5(b_3), \quad d_p = v_p(Q), \quad e_p' = v_p(C_2).
```

Set $`P_2 = 2^f 5^F`$, $`P_3 = 2^g 5^J`$, $`M_2 := \max(f, g)`$, and $`S_2 := 2^{M_2} 5^J`$. Across all even-tail Branch A2 solutions, $`v_2(\beta) = M_2`$ and $`v_5(\beta) = J \ge F`$ unconditionally. Factor out the $`\{2, 5\}`$-free parts:

```math
b_2 = P_2 \widetilde{b}_2, \qquad b_3 = P_3 \widetilde{b}_3, \qquad \widetilde{D} := \gcd(\widetilde{b}_2, \widetilde{b}_3), \qquad \widetilde{b}_2 = \widetilde{D}\widetilde{X}, \qquad \widetilde{b}_3 = \widetilde{D}\widetilde{Y}.
```

Then $`\gcd(\widetilde{X}, \widetilde{Y}) = 1`$, and $`\widetilde{D}`$ is a **unitary** divisor of both $`\widetilde{b}_2`$ and $`\widetilde{b}_3`$ supported exclusively on primes $`p \equiv 1 \pmod 4, p \ge 13`$. In particular,

```math
\widetilde{D} = 1 \iff L \mid B \iff \text{Deep-even } c_u = 1 \iff \text{Tail-dom } c_{2,\{2,5\}\text{-free}} = 1.
```

Fixing a nonprincipal ultrafilter at scale $`l = m_2 \to \infty`$, let $`F = \{x : h(x) = o(m_2)\}`$ be the ordered field of small rational sequences, $`\mathbb{T} = \mathbb{T}_2 \times \mathbb{T}_5`$ the split general $`\{2, 5\}`$-torus (Section 1.1), $`K = F(\mathbb{T})`$, and $`j := \mathrm{trdeg}_K K(\widetilde{b}_2, \widetilde{b}_3) \in \{0, 1, 2\}`$.

### Summary Table

| Result | Tier | Outcome | Scope |
|---|---|---|---|
| **Theorem A2-T0** (§1.2) | **Unconditional** (Subspace Thm) | Proved | Exact tropicalization and Laurent divisibility on split $`\mathbb{T} = \mathbb{T}_2 \times \mathbb{T}_5`$ allowing archimedean valuation ties |
| **Prop. A2-S10+ & Cor. A2-S10++** (§1.3) | **Unconditional** (elementary) | Proved | $`2^g 5^F (5/2)^{m_3} < \frac{1}{4} 10^{m_2}`$; **100% of $`f \ge e + m_2`$ in the 5-adic plus-gap** and **all of `2C-ii-B`** ($`F = m_2, d_5 \ge J + 1`$) are **empty for all $`m_2, m_3 \ge 1`$** |
| **Theorem A2-V1** (§2) | Conditional `(V)` | Proved | Global linear tail lower bound $`\varepsilon_0 m_2 \le m_3 < 4.30 m_2`$ across all 13 first blocks |
| **Theorem A2-V2** (§3) | Conditional `(V)` | Proved | **100% global Branch A2 conic algebraicity**: $`[y_0' : y_2' : y_3']`$ is algebraic over $`K(\widetilde{b}_2, \widetilde{b}_3)`$ for **arbitrary unbounded $`\widetilde{D}`$** (exact primal-dual LP certificates; tightest tie-line minimum $`+0.088531\ldots > 0`$) |
| **Theorems A2-V3 & A2-V4** (§4) | Conditional `(V)` | Proved | Eliminates $`j = 0`$ and $`j = 1`$ single-algebraic-denominator cases (`1b`, `1c`) $`\implies`$ finiteness of **all $`\{2, 5\}`$-smooth $`b_2`$** (closing the $`C \equiv 3 \pmod 4`$ half of `A2-G21`) and **all $`\{2, 5\}`$-smooth $`b_3`$** |
| **Theorem A2-V5** (§5) | Conditional `(V)` | Proved | Eliminates $`j = 1`$ whenever $`\widetilde{D}`$ is algebraic over $`K`$ (via positivity width kill + holomorphic top form $`\omega_{\mathrm{new}} = \frac{1}{G}\eta_0 \wedge d\log\widetilde{Y}`$ working for all even and odd $`k \ge 1`$) |
| **Theorem A2-V6 & Cor. A2-V6a** (§6) | Conditional `(V)` (pure, zero extra conjectures) | Proved | Eliminates $`j = 2`$ whenever $`\widetilde{D}`$ is algebraic over $`K`$ via log Calabi–Yau surface $`V_1 \subset \mathrm{dP}_6`$ + 2D dlt toric discrepancy ($`\bar\kappa(X_2^{\mathrm{norm}}) \ge 1`$) + **Fujino (2017, Cor. 1.6)** on affine $`Z_0^{\mathrm{norm}} \to \mathbb{T}'`$. **Closes all $`\log\widetilde{D} = o(m_2)`$** (all $`L \mid B`$, Tail-dom $`c_{2,\{2,5\}\text{-free}} = 1`$ / $`c_{2,\mathrm{odd}} = 1`$, Deep-even $`c_u = 1`$, and all $`\log c_u = o(m_2)`$ slices of `(31,51)/(527,3)`) |
| **Barriers 1–4** (§7) | Exact witnesses + unconditional proof (§7.4) | Proved | Remaining transcendental $`\widetilde{D}`$ ($`\log\widetilde{D} \ge \eta m_2`$, $`j \in \{1, 2\}`$) cannot be closed by qualitative `(V)` + $`\bar\kappa`$: $`\bar\kappa(X_3) \ge +1`$ yet explicit conic 3-fold $`X_{\mathrm{kill}} \to V_3`$ has **$`\bar\kappa(X_{\mathrm{kill}}) = -\infty`$** with a physical A2 point; universal $`j = 1`$ two-square family; exact 3-line proof of Gaussian-norm criterion $`g_- + g_+ > 1`$ |

---

## 1. Split General $`\{2, 5\}`$-Torus and Unconditional Structural Theorems

### 1.1 Denominator Identity, `C04` Duals, and Split Torus $`\mathbb{T} = \mathbb{T}_2 \times \mathbb{T}_5`$

Put $`\widetilde{\beta} := \beta / S_2 \in \mathbb{Z}_{>0}`$ ($`\gcd(\widetilde{\beta}, 10) = 1`$). Prime-power complement divisibility (`C04`) forces $`v_p(\widetilde{X}\widetilde{Y}) \le v_p(\widetilde{\beta})`$ at every prime $`p \notin \{2, 5\}`$, so $`\widetilde{R} := \widetilde{\beta} / (\widetilde{X}\widetilde{Y}) \in \mathbb{Z}_{>0}`$ ($`\gcd(\widetilde{R}, 10) = 1`$) satisfies

```math
S_2 \widetilde{R}\widetilde{X}\widetilde{Y} = b_1 E + U P_2 \widetilde{D}\widetilde{X} + P_3 \widetilde{D}\widetilde{Y}.
```

Writing $`Q = 2^{d_2} 5^{d_5}\widetilde{Q}`$ and $`C_2 = 2^{e_2'} 5^{e_5'}\widetilde{C}_2`$ with $`\gcd(\widetilde{Q}\widetilde{C}_2, 10) = 1`$, for every prime $`p \notin \{2, 5\}`$: if $`p \mid \widetilde{D}`$ then $`v_p(\widetilde{b}_2) = v_p(\widetilde{b}_3)`$, while if $`p \nmid \widetilde{D}`$ then `C04` gives $`v_p(\widetilde{b}_3) \le v_p(\widetilde{Q})`$ and $`v_p(\widetilde{b}_2) \le v_p(\widetilde{C}_2)`$. Hence **globally and unconditionally**:

```math
\widetilde{b}_3 W_3 = \widetilde{b}_2 \widetilde{Q}, \qquad \widetilde{b}_2 W_2 = \widetilde{b}_3 \widetilde{C}_2, \qquad W_2, W_3 \in \mathbb{Z}_{>0}, \quad \gcd(W_2 W_3, 10) = 1.
```

Unlike purely decimal tori ($`v_2 = v_5`$), Branch A2 independently varies 2-adic and 5-adic exponents. Define the **split** $`\{2, 5\}`$-torus $`\mathbb{T} = \mathbb{T}_2 \times \mathbb{T}_5 \cong \mathbb{G}_m^{s_2 + s_5}`$ ($`s_2, s_5 \le 6`$) generated separately by

```math
\Gamma_2 := \langle 2^{m_2}, 2^{m_3}, 2^f, 2^g, 2^{d_2}, 2^{e_2'} \rangle \bmod F^\times, \qquad \Gamma_5 := \langle 5^{m_2}, 5^{m_3}, 5^F, 5^J, 5^{d_5}, 5^{e_5'} \rangle \bmod F^\times.
```

Finite power divisions preserve the split product structure $`\mathbb{T}' = \mathbb{T}_2' \times \mathbb{T}_5'`$, and the limiting valuation map $`\Phi = (\mathbf{v}_2, \mathbf{v}_5) : \Gamma_2 \oplus \Gamma_5 \to \mathbb{R}^2`$ is injective (even when archimedean weights $`\mathbf{v}_\infty = \mathbf{v}_2 \log 2 + \mathbf{v}_5 \log 5`$ exhibit ties).

### 1.2 Theorem A2-T0 (Exact Tropicalization and Laurent Divisibility — Unconditional)

On any split $`\{2, 5\}`$-torus $`\mathbb{T}' = \mathbb{T}_2' \times \mathbb{T}_5'`$, using only the small-field $`S`$-unit Subspace Theorem over $`S = \{\infty, 2, 5\}`$ (and no assumption `(V)`):
1. **($`F`$-linear independence):** Distinct monomials $`M_1, \dots, M_r`$ are linearly independent over $`F`$.
2. **(Exact tropicalization allowing archimedean ties):** For any nonzero $`P(\mathbf{t}) = \sum_{k=1}^r c_k M_k \in F[\mathbb{T}']`$ ($`c_k \in F^\times`$),
   ```math
   \log |P(\mathbf{t})|_\infty = \max_k (\mathbf{v}_\infty \cdot \mathbf{m}_k)\, l + o(l), \qquad v_p(P(\mathbf{t})) = \min_k (\mathbf{v}_p \cdot \mathbf{m}_k)\, l + o(l) \quad (p \in \{2, 5\}).
   ```
   In particular, if the $`S`$-external logarithmic size of $`P(\mathbf{t})`$ is $`o(l)`$, then $`r = 1`$.
3. **(Laurent divisibility allowing ties):** For coprime nonzero $`A, B \in F[\mathbb{T}']`$, $`\sum_{p \notin \{2, 5\}} \min(v_p(A), v_p(B))_+ \log p = o(l)`$.

*Proof.* (1) Take a minimal counterexample $`M_r = -\sum_{k=1}^{r-1} \lambda_k M_k`$ ($`r \ge 3`$) and put $`x_k = (\mathbf{v}_2 \cdot \mathbf{m}_k)\log 2`$, $`y_k = (\mathbf{v}_5 \cdot \mathbf{m}_k)\log 5`$. Replacing the maximal coordinate at each place $`w \in \{\infty, 2, 5\}`$ by $`-\sum \lambda_k X_k`$ in the small-field Subspace inequality gives $`\exp(-(\max_k(x_k+y_k) - \min_k x_k - \min_k y_k) l + o(l)) \ge e^{-o(l)}`$, forcing $`(x_k, y_k)`$ to coincide for all $`k \le r - 1`$, contradicting injectivity of $`\Phi`$ (note that an archimedean tie $`x_i + y_i = x_j + y_j`$ with $`(x_i, y_i) \neq (x_j, y_j)`$ still gives strict inequality $`\max(x_k+y_k) > \min x_k + \min y_k`$). (2) Replacing only the collapsing place $`\nu \in \{\infty, 2, 5\}`$ yields an immediate Subspace contradiction, and the product formula gives the external size. (3) The row-reduction argument for Laurent divisibility remains intact when breaking ties arbitrarily in descending order of $`|M_i|_\nu`$. $`\square`$

### 1.3 Proposition A2-S10+ and Corollary A2-S10++ (Unconditional Elementary Eliminations)

1. **($`2^g`$-strengthened 5-adic plus-gap inequality):** In base-10 Branch A2 Tail-dominance ($`g > \max(e, f)`$) with 5-adic plus-gap ($`J = m_3 + v_5(Q)`$, $`m_2 \ge 2`$, $`m_3 \ge 1`$),
   ```math
   2^g \cdot 5^F \cdot \left(\frac{5}{2}\right)^{m_3} < \frac{1}{4} \cdot 10^{m_2}.
   ```
   *Proof (3 lines).* We have $`F < m_2`$ ($`v_5(Q) = F, J = m_3 + F`$), $`d_2 + m_3 \ge g + 1 \implies v_2(B + b_3) = v_2(Q \cdot 10^{m_3} + 2 b_3) \ge g + 1`$, and the universal 5-adic Branch (+) law gives $`v_5(B + b_3) \ge \min(2 m_3 + F + 1, 3 m_3 + F) = 2 m_3 + F + 1`$. Thus $`2^{g+1} 5^{2m_3 + F + 1} \le Q \cdot 10^{m_3} + 2 b_3 < (\frac{12}{5} + \frac{2}{100}) 10^{m_2 + m_3} < \frac{5}{2} \cdot 2^{m_3} 5^{m_3} 10^{m_2}`$. Dividing by $`2 \cdot 5^{m_3 + 1}`$ finishes the proof. $`\square`$
2. **(Corollary A2-S10++ — Complete unconditional emptiness of $`f \ge e + m_2`$ in the 5-adic plus-gap):** Every base-10 Branch A2 5-adic plus-gap solution ($`J = m_3 + v_5(Q)`$, $`m_2 \ge 2, m_3 \ge 1`$) satisfies $`f < e + m_2`$, $`F < m_2`$, $`g > \max(e, f)`$, and $`\delta_2 \ge 2`$. In particular, **all 5-adic plus-gap subcases of Deep-even, `2B-i`, and `2B-ii` are unconditionally empty**.
   *Proof (6 lines).* Plus-gap forces $`2 \mid b_3`$ and excludes Deep-even ($`J < m_3`$), leaving Tail-dominance. Suppose $`f \ge e + m_2`$. Since $`2^g 5^{m_3} \le b_3 < 10^{m_3}`$, we have $`g \le m_3 - 1`$, immediately ruling out `2p` ($`g = d_2 + m_3 - 1 \ge m_2 + m_3 - 1 > m_3`$). In both the critical regime ($`d_2 \ge g + 1 \implies 2(g - f) \ge m_3 + 2`$) and the ordinary `2m` regime ($`3 g = 2 f + d_2 + m_3 + 1 \ge 3 m_2 + m_3 + 1`$), we obtain $`3 g \ge 3 m_2 + m_3 + 1`$. Combining with $`g \le m_3 - 1`$ yields $`2 m_3 \ge 3 m_2 + 4`$. Raising Proposition A2-S10+ to the 6th power and substituting $`6 g \ge 6 m_2 + 2 m_3 + 2`$ gives $`(125/4)^{2 m_3} < 4^{-7} \cdot 125^{2 m_2}`$; substituting $`2 m_3 \ge 3 m_2 + 4`$ yields $`(125/64)^{m_2} \cdot 125^4 \cdot 4^3 < 1`$, impossible for all $`m_2 \ge 0`$. $`\square`$
3. **(`2C-ii-B` unconditional emptiness):** The 5-adic critical regime $`F = m_2`$, $`d_5 \ge J + 1`$ is **empty for all $`m_2 \ge 1, m_3 \ge 1`$**.
   *Proof (4 lines).* Here $`2(J - m_2) \ge m_3 + 1`$ and $`d_5 \ge J + 1 \ge m_2 + \frac{m_3 + 3}{2}`$. From $`5^{d_5} \le Q < \frac{12}{5} 10^{m_2}`$ we get $`5^{m_3 + 5} < 144 \cdot 4^{m_2} < 5^5 \cdot 4^{m_2} \implies m_3 < m_2`$. Meanwhile $`5^J \le b_3 < 10^{m_3} \implies 5^{2 m_2 + 1} < 4^{m_3} 5^{m_3}`$. Multiplying the two inequalities, canceling $`5^{m_3}`$, and using $`m_3 < m_2`$ gives $`(25/16)^{m_2} \cdot 15625 < 144`$, impossible for all $`m_2 \ge 0`$. $`\square`$

---

## 2. Theorem A2-V1: Global Linear Tail Lower Bound $`\varepsilon_0 m_2 \le m_3 < 4.30 m_2`$

**Theorem A2-V1 (Conditional on `(V)`).** Assuming qualitative `(V)`, there exists an absolute constant $`\varepsilon_0 > 0`$ such that every Branch A2 solution satisfies $`\varepsilon_0 m_2 \le m_3 < 4.30 m_2`$ (no infinite sequence has $`m_3 = o(m_2)`$).

*Proof.* Suppose $`m_3 = o(m_2)`$ along an infinite sequence. At scale $`l = m_2`$, the quantities $`U = 10^{m_3}, b_3, a_3`$, the `F10` factorization parameters $`c_2 \le 2 b_3`$, $`q = (b_1 E + b_3)/b_2^* < c_2 (10 b_1 + 1) U = 10^{O(m_3)}`$, and $`U_F = c_2 U, T_F = q + U_F, S_0 = 10 U_F`$ all belong to the small field $`F`$. The `F10(5)` covering polynomial $`Z^2 = P(E) = p_2 E^2 + p_1 E + p_0 \in F[E]`$ has exact discriminant and coefficient difference (verified symbolically in [verify_a2_global_vojta.py](../verify/verify_a2_global_vojta.py)):

```math
\mathrm{disc}_E P = 4 b_1^2 b_3^2 q^2 (T_F^2 - S_0^2)(a_1^2 b_3^2 + b_1^2 a_3^2)(a_1 b_3 - b_1 a_3)^2, \qquad \frac{p_2}{b_1^2} - \frac{p_0}{b_3^2} = q^2 (a_1^2 b_3^2 - b_1^2 a_3^2).
```

Across all 13 first blocks, $`a_1 b_3 - b_1 a_3 \neq 0`$ (for $`(1, 1)`$, $`a_1/b_1 = 1 < r_3`$; for $`b_1 = 1, a_1 \ge 2`$, $`a_1/b_1 \ge 2 > r_3`$; for $`b_1 = 2`$, $`a_1/b_1 \ge 5/2 > 6/5 > r_3`$), and $`T_F = S_0 \iff q = 9 c_2 U \implies U \mid b_3`$, impossible since $`0 < b_3 < U`$. Thus $`\mathrm{disc}_E P \neq 0`$ and $`(p_2, p_0) \neq (0, 0)`$. Since $`E = 10^{m_2 + m_3}`$ is an $`S`$-unit transcendental over $`F`$, the smooth affine curve $`C = \{Z^2 = P(E)\} \subset \mathbb{G}_{m, E} \times \mathbb{A}^1_Z`$ is isomorphic to $`\mathbb{P}^1`$ minus 3 or 4 points, so $`\bar\kappa(C) = +1 > 0`$, contradicting `(V)` ($`\bar\kappa \le 0`$). $`\square`$

---

## 3. Theorem A2-V2: 100% Global Branch A2 Conic Algebraicity

**Theorem A2-V2 (Conditional on `(V)`).** Across 100% of Branch A2 — Deep-even (Types I–III) and Tail-dominance (all 5 ordinary pairs plus all 4 boundary regimes `2B-i`, `2B-ii` including both tie lines and critical region, `2C-i`, `2C-ii`), **for arbitrary unbounded $`\widetilde{D}`$** — the rescaled projective point $`[y_0' : y_2' : y_3'] = [S_2 : \frac{S_2}{P_2} a_2 : \frac{S_2}{P_3} a_3]`$ is algebraic over $`K(\widetilde{b}_2, \widetilde{b}_3)`$.

### 3.1 $`S_2`$-Balanced Differential Form, Universal 3-Pivot Minor Bound, and `Choice A+B1`

In coordinates $`(y_0', y_2', y_3')`$ (so $`y_0' = S_2`$ is a $`\{2, 5\}`$-unit, incurring zero external hyperplane cost), the sphere/word conic is

```math
\widehat{q}_0(y_0', y_2', y_3') := (a_1 E y_0' + 10 U P_2 y_2' + P_3 y_3')^2 - S_2^2 \widetilde{\beta}^2 \left(\frac{a_1^2}{b_1^2} y_0'^2 + \frac{y_2'^2}{\widetilde{b}_2^2} + \frac{y_3'^2}{\widetilde{b}_3^2}\right) = 0.
```

Cover the affine base $`(\mathbb{T}^{\pm 1}, \widetilde{D}, \widetilde{X}, \widetilde{Y}, \widetilde{R}, W_2, W_3)`$ by Chart 1 ($`\widetilde{D} \neq 0, D_1 = 1`$) and Chart 2 ($`\widetilde{X}\widetilde{Y} \neq 0, D_1 = \widetilde{b}_2`$), which cover the entire locus because $`\widetilde{D} = 0 \implies S_2 \widetilde{R}\widetilde{X}\widetilde{Y} = b_1 E \in \mathbb{T}^\times`$. On both charts, the rescaled conic $`q_1`$ has rank $`\ge 2`$ everywhere and is basepoint-free. Assuming for contradiction that $`[y_0' : y_2' : y_3']`$ is transcendental over $`K(\widetilde{b}_2, \widetilde{b}_3)`$, define the $`S_2`$-balanced top form

```math
\omega_{\mathrm{clean}} := S_2 \cdot \eta \wedge \frac{\widetilde{R}}{\widetilde{D}^2} \frac{y_2'\, dy_3' - y_3'\, dy_2'}{y_0'\, (\widehat{q}_0)_{y_0'}},
```

where the base form $`\eta`$ has coefficient $`\widetilde{M}_0`$ given by $`\widetilde{D}`$ ($`j = 2`$), $`\min(\widetilde{b}_2, \widetilde{b}_3)`$ (`1a`), $`\min(\widetilde{b}_3, W_3)`$ (`1b`, regular via `C04` dual), $`\min(\widetilde{b}_2, W_2)`$ (`1c`), or $`1`$ ($`j = 0`$), with $`d\log\widetilde{D}`$ appended if $`\widetilde{D}`$ is transcendental. Then $`\operatorname{div}_X(\omega_{\mathrm{clean}}) + \{y_0' = 0\} \ge 0`$.

- **At $`v = \infty`$:** Exact cancellation of $`S_2`$ yields $`-\log |f_\infty|_\infty = \log E - \log \widetilde{M}_0 + O(1)`$.
- **At $`p \in \{2, 5\}`$ (Universal 3-Pivot Bound):** The three principal $`2 \times 2`$ minors of $`M_{\widehat{q}}`$ have numerators $`N_{23} = Q U(\beta + b_3) - 100 U^2 b_2^2`$, $`N_{03} = Q U(\beta + b_3) - b_1^2 E^2`$, and $`N_{02} = \beta^2 - b_1^2 E^2 - 100 U^2 b_2^2`$. Diagonalizing any principal $`2 \times 2`$ block and taking the maximum of the two cyclic logarithmic coordinates gives
  ```math
  B_p := v_p(f_p) \ge \max\left(-\frac{1}{2} v_p(N_{23}),\; -g_p - \frac{1}{2} v_p(N_{02}),\; -f_p - \frac{1}{2} v_p(N_{03})\right) - O(1).
  ```
- **Repair on Both 2-Adic Tie Lines (`Choice A+B1`):** Exact valuation cancellation in $`N_{23}`$ occurs only on two 2-adic tie lines: **`2B-i`** ($`g = e + m_2 + m_3 - 1, f = e + m_2 + (m_3 - 3)/2`$) and **`2B-ii`** ($`f = e + m_2, d_2 = g = f + (m_3 + 1)/2`$, where the extended Dyadic Unit Lock gives $`Q_{\mathrm{odd}} b_{3,\mathrm{odd}} \equiv 1 \pmod 4`$, forcing $`N_{23}`$ cancellation). On both lines $`v_2(M_{22}) = 2 g`$ has zero cancellation. Completing the square only in $`y_2'`$ ($`u_1 = y_2' + L_{12} y_0' + L_{13} y_3'`$) and taking the maximum of Choice A ($`d\log(y_3'/y_0')`$, valuation $`-g - 1 - v_2(u_1)`$) and Choice B1 ($`d\log(u_1/y_3')`$, valuation $`v_2(u_1) - v_2((\widehat{q}_0)_{u_2})`$) cancels the unknown depth $`v_2(u_1)`$ identically and yields $`B_2 \ge -\frac{3}{2}(m_2 + m_3) - O(1)`$ on **`2B-i`** and $`B_2 \ge -(\frac{3}{2} m_2 + m_3) - O(1)`$ on **`2B-ii`**.

### 3.2 Closed-Form and Exact Primal-Dual LP Positivity Across All Regimes

By the differential test (`window-torus.md`, Lemma 2), $`\mathrm{Gain} := \log E + B_2 \log 2 + B_5 \log 5 - \log\widetilde{M}_0 \le o(m_2)`$. Let $`\mu := m_3 / m_2 \in [\varepsilon_0, 4.30]`$.

- **Ordinary Tail-dominance (2-line closed-form proof):** Here $`f < m_2, F < m_2 \implies \log\widetilde{Q} = \log\widetilde{b}_2 + O(1)`$, so `1b` automatically satisfies $`\min(\log\widetilde{b}_3, \log W_3) \le \frac{1}{2}(\log\widetilde{b}_3 + \log W_3) = \log\widetilde{b}_2 + O(1)`$. Hence $`\mathrm{Gain}/m_2 \ge (\mu + f + B_2)\log 2 + (\mu + \phi + B_5)\log 5`$, which is at least $`\frac{1}{3}\mu\log 2 \ge 0.2310\,\varepsilon_0 > 0`$ across all five nonempty ordinary pairs (`(2p, 5p)` is unconditionally empty).
- **Boundaries & Deep-even:** By Corollary A2-S10++ and Proposition A2-S10+(3), all `5p` subcases on `2B-i`/`2B-ii`/`2C-i`/`2C-ii` and all of `2C-ii-B` are unconditionally empty, and no 5-adic tie line exists. Every remaining subcase is certified strictly positive by exact primal-dual LP over $`\mathbb{Q}(\log 2, \log 5)`$ ([verify_a2_global_vojta.py](../verify/verify_a2_global_vojta.py)):

| Regime | Subcase | $`j = 2`$, `1a` min | `1b` min | `1c` min |
|---|---|---:|---:|---:|
| **Deep-even** | Types I / II / III (general $`\psi \ge \phi`$) | **`+1.6031`** (`+1.4979`) | **`+1.4324`** (`+1.3738`) | **`+0.7944`** |
| **Ordinary Tail-dom** | `(2m, 50)`, `(2m, 5m)` | **`+0.7675 μ`** | **`+0.7675 μ`** | **`+0.7675 μ`** |
| **Ordinary Tail-dom** | `(2m, 5p)` | **`+0.2310 μ`** | **`+0.2310 μ`** | **`+0.2310 μ`** |
| **Ordinary Tail-dom** | `(2p, 50)`, `(2p, 5m)` | **`+0.5365 μ`** | **`+0.5365 μ`** | **`+0.5365 μ`** |
| **Boundary `2B-i`** | `2m` / `2p_low` / `2p_high` | **`+0.8702`** | **`+0.6710`** | **`+0.4351`** |
| **Boundary `2B-i`** | **Tie line** (`Choice A+B1`) | **`+0.5236`** | **`+0.3245`** | **`+0.0885`**\* |
| **Boundary `2B-ii`** | `2m` / `2p` / critical `B_crit` | **`+0.8702`** | **`+1.0260`** | **`+0.4351`** |
| **Boundary `2B-ii`** | **Tie line** (`Choice A+B1`) | **`+0.5236`** | **`+0.6795`** | **`+0.0885`**\* |
| **Boundary `2C-i`** | All `2m`/`2p` | **`+1.1513`** | **`+1.1513`** | **`+0.8047`** |
| **Boundary `2C-ii`** | All `2m`/`2p` (`2C-ii-B` empty) | **`+0.8047`** | **`+0.9780`** | **`+0.4581`** |

*\*Exact closed-form global minimum on both `2B-i` and `2B-ii` tie lines (`1c`):*

```math
\min \frac{\mathrm{Gain}}{m_2} = \frac{2(\log 5)^2 - 2(\log 2)(\log 5) - 3(\log 2)^2}{2(3\log 2 + 4\log 5)} = +0.088531\ldots > 0.
```

This contradicts Lemma 2 everywhere and completes Theorem A2-V2. $`\square`$

---

## 4. Theorems A2-V3 & A2-V4: $`j = 0`$ and Smooth $`b_2, b_3`$ Closure

- **Theorem A2-V3 ($`j = 0`$, conditional on `(V)`):** No infinite Branch A2 sequence has both $`\widetilde{b}_2, \widetilde{b}_3`$ algebraic over $`K`$.
  *Proof sketch.* By Theorem A2-V2, Fujino (2024, Thm. 9.3), and Theorem A2-T0(3), after finite power division on the split torus $`\mathbb{T}' = \mathbb{T}_2' \times \mathbb{T}_5'`$, all of $`\widetilde{b}_2, \widetilde{b}_3, \widetilde{D}, \widetilde{X}, \widetilde{Y}, \widetilde{R}`$ lie in $`F[\mathbb{T}']`$ (using the split structure to normalize $`v_2(G_1) = v_5(G_1) = o(m_2)`$ independently). First-zero positivity on $`\mathbb{R}_{>0}^s`$ forces $`0 < b_3 < \frac{99}{2} U b_2`$. Taking generic perturbations $`\mathbf{w}_{\pm\varepsilon} = \mathbf{v}_\infty \pm \varepsilon \mathbf{u}`$ ($`\varepsilon \to 0^+`$) collapses $`\mathrm{Supp}(b_3)`$ to the single point $`\{\mathbf{m}_U\}`$, forcing $`g = m_3 + o(m_2)`$ and $`J = m_3 + o(m_2)`$ simultaneously — a simultaneous $`2/5`$-adic plus-gap contradicting Theorem A2-V1 ($`m_3 \ge \varepsilon_0 m_2`$). $`\square`$
- **Theorem A2-V4 ($`j = 1`$, single algebraic denominator `1b`/`1c`, conditional on `(V)`):** No infinite Branch A2 sequence has exactly one of $`\widetilde{b}_2, \widetilde{b}_3`$ algebraic over $`K`$.
  *Proof.* In `1b` ($`\widetilde{b}_2`$ algebraic), the `C04` dual $`\widetilde{b}_3 W_3 = \widetilde{b}_2 \widetilde{Q} \in F(\mathbb{T}')^\times`$ makes $`\widetilde{b}_3`$ a regular unit on the 1-dimensional generic fibre, so real-closed specialization sends $`\widetilde{b}_3 \to +\infty`$, driving $`\Delta_{\mathrm{dec}} = 99(U b_2)^2 - 2 b_1 E(U b_2 + b_3) - 2 U b_2 b_3 \to -\infty < 0`$, contradiction. Symmetrically, in `1c`, $`\widetilde{b}_2 W_2 = \widetilde{b}_3 \widetilde{C}_2`$ lets $`\widetilde{b}_2 \to 0^+`$, driving $`\Delta_{\mathrm{dec}} \to -2 b_1 E b_3 < 0`$. $`\square`$
- **Corollary A2-V4a (Conditional on `(V)`):** All $`\{2, 5\}`$-smooth $`b_2`$ (closing the $`C \equiv 3 \pmod 4`$ half left open by `A2-G21`, and indeed all $`\log\widetilde{b}_2 = o(m_2)`$) and all $`\{2, 5\}`$-smooth $`b_3`$ (all $`\log\widetilde{b}_3 = o(m_2)`$) have only finitely many Branch A2 solutions.

---

## 5. Theorem A2-V5: $`j = 1`$ with Algebraic $`\widetilde{D}`$

**Theorem A2-V5 (Conditional on `(V)`).** No infinite Branch A2 sequence has $`j = 1`$ and $`\widetilde{D}`$ algebraic over $`K`$.

*Proof.* By Theorems A2-V2, A2-V4, Fujino (2024, Thms. 6.3 and 9.3), and pole-order comparison on $`x y z = 1 + x + y`$, the generic fibre over a divided split torus $`\mathbb{T}'`$ is $`C \cong \mathbb{G}_{m, s}`$. Positivity on $`s > 0`$ gives $`x(s) > 2/99`$ and $`0 < y(s) < \frac{99}{2} x(s)`$, preventing leading/trailing cancellation in $`1 + x(s) + y(s)`$; equating degree intervals $`[a_X, b_X]`$ forces width sum $`w(\widetilde{Y}) + w(\widetilde{R}) = 0`$. Hence $`\widetilde{Y} = c_Y s^k`$, $`\widetilde{R} = c_R s^{-k}`$ ($`k \ge 1`$), $`A(\mathbf{t}) := \widetilde{R}\widetilde{Y} \in F[\mathbb{T}']`$, and $`G(\mathbf{t})\widetilde{X} = b_1 E + P_3 \widetilde{D}\widetilde{Y}`$ where $`G(\mathbf{t}) := S_2 A(\mathbf{t}) - U P_2 \widetilde{D}(\mathbf{t}) \in F[\mathbb{T}']`$.

*(Caution: a naive specialization at $`t = 1`$ fails for even $`k`$, as witnessed by $`k = 2, \widetilde{D} = 1, A = c_Y = -(u + 1)`$ which has zero poles and $`\Delta_{\mathrm{dec}} > 0`$ on $`\mathbb{R}_{>0} \times \mathbb{R}`$ — verified in [verify_a2_global_vojta.py](../verify/verify_a2_global_vojta.py).)*

To handle **all $`k \ge 1`$ uniformly**, consider on the smooth open model $`X`$ the top form

```math
\omega_{\mathrm{new}} := \frac{1}{G(\mathbf{t})}\,\eta_0 \wedge d\log\widetilde{Y} = \frac{1}{P_3 \widetilde{D}(\mathbf{t})\widetilde{Y}}\,\eta_0 \wedge d\widetilde{X}.
```

Along any divisor $`E_{\mathrm{div}} \subset X`$: if $`G \not\equiv 0`$ and $`\widetilde{Y} \equiv 0`$, then $`A(\mathbf{t}) = \widetilde{R}\widetilde{Y} \equiv 0`$ drops the image dimension in $`\mathbb{T}'`$, so $`\eta_0|_{E_{\mathrm{div}}} \equiv 0`$ cancels the pole of $`d\log\widetilde{Y}`$; if $`G \equiv 0`$, then $`P_3 \widetilde{D}\widetilde{Y} = -b_1 E \in \mathbb{T}'^\times`$ is a local unit, so the right-hand expression is regular. Thus $`\operatorname{div}_X(\omega_{\mathrm{new}}) \ge 0`$. Applying Lemma 2 with $`x_0 = 1`$ and $`f_v = 1/G(\mathbf{t})`$ gives $`\sum_{p \notin S} v_p(G(\mathbf{t}))_+ \log p = o(m_2)`$, so by Theorem A2-T0(2), $`G(\mathbf{t}) = c_G \mathbf{t}^{\mathbf{m}_G}`$ ($`c_G > 0`$) is a **single positive monomial**.

Sending $`s \to +\infty`$ in $`\Delta_{\mathrm{dec}} / (b_1 E)^2 = ((99 - 2 r_0)(1 + t)^2 - 2 r_0^2 t)/r_0^2 \ge 0`$ forces $`r_0(\mathbf{t}) = c_G \mathbf{t}^{\mathbf{m}_G} / (U P_2 \widetilde{D}(\mathbf{t})) \le 99/2`$ everywhere $`\widetilde{D}(\mathbf{t}) \neq 0`$. Hence $`\widetilde{D} > 0`$ on $`\mathbb{R}_{>0}^s`$, Newton-polytope dominance gives $`\mathrm{Newt}(S_2 A) \subseteq \mathbf{m}_{U P_2} + \mathrm{Newt}(\widetilde{D})`$, and 2/5-adic tropicalization (Theorem A2-T0(2)) forces $`M_2 \ge m_3 + f - o(m_2)`$ and $`J \ge m_3 + F - o(m_2)`$ simultaneously — contradicting every channel (Deep-even $`\lambda \ge \frac{\log 2}{\log 5} m_2`$, Tail-dom `(2p, 5p)` emptiness, Corollary A2-S10++, and Proposition A2-S10+(3)). $`\square`$

---

## 6. Theorem A2-V6: Log Calabi–Yau Surface $`V_1 \subset \mathrm{dP}_6`$ and Global $`\log\widetilde{D} = o(m_2)`$ Finiteness

**Theorem A2-V6 (Conditional purely on qualitative `(V)` — zero extra conjectures).** Base-10 Branch A2 has at most finitely many solutions with $`\widetilde{D} = \gcd(\widetilde{b}_2, \widetilde{b}_3)`$ algebraic over $`K = F(\mathbb{T})`$.

**Corollary A2-V6a.** Assuming qualitative `(V)`, all of the following Branch A2 families are **finite**:
1. **All $`\log\widetilde{D} = o(m_2)`$** — in particular **all $`L \mid B`$ ($`\widetilde{D} = 1`$)** across both Deep-even and Tail-dominance;
2. **Tail-dominance with $`c_{2,\{2,5\}\text{-free}} = 1`$** (and $`c_{2,\mathrm{odd}} = 1`$);
3. **Deep-even with $`c_u = 1`$**, and every $`\log c_u = o(m_2)`$ slice (including all bounded $`c_u`$) of the residual Deep-even slots `(31, 51)` and `(527, 3)`.

*Proof.*
1. **Finite cover of $`V_1`$:** By Theorems A2-V2–V5, $`j = 2`$ and the Stein factorization of $`X_{\mathrm{tot}} \to Z_0 := \mathrm{Spec}\,F[\mathbb{T}'^{\pm 1}, \widetilde{X}, \widetilde{Y}, \widetilde{R}]`$ yields a proper birational morphism $`X_{\mathrm{tot}} \to Z_0^{\mathrm{norm}}`$ onto the **affine** normalization $`Z_0^{\mathrm{norm}}`$, whose generic fibre is a finite surjective morphism of normal affine surfaces $`\pi : X_2^{\mathrm{norm}} \to V_1 := \{x y z - x - y = 1\} \subset \mathbb{A}^3_{K_1}`$.
2. **Geometry of $`V_1 \subset \mathrm{dP}_6`$ (unconditional):** Blowing up $`P_1 = (0, -1)`$ and $`P_2 = (-1, 0)`$ on $`\mathbb{P}^1_x \times \mathbb{P}^1_y`$ gives $`\overline{V}_1 = \mathrm{dP}_6`$, with boundary $`D = \overline{V}_1 \setminus V_1`$ a 4-cycle of self-intersections $`(-1, -1, 0, 0)`$, $`K_{\overline{V}_1} + D \sim 0`$, nowhere-vanishing log 2-form $`\omega_{V_1} = \frac{dx \wedge dy}{xy}`$, $`\bar\kappa(V_1) = 0`$, and $`\pi_1(V_1) = 1`$. Degree comparison on $`x y z = 1 + x + y`$ confines every nonconstant morphism $`\mathbb{A}^1 \to V_1`$ to 5 explicit lines, all disjoint from $`V_1(\mathbb{R}_{>0})`$. Hence every irreducible curve $`B \subset V_1`$ meeting $`V_1(\mathbb{R}_{>0})`$ satisfies $`\bar\kappa(B) \ge 0`$.
3. **Real branch curve $`B`$:** Over a real closure $`R_0`$, the closed semialgebraic image $`I := \pi(X_2^{\mathrm{norm}}(R_0)) \cap V_1(R_0)_{>0}`$ has 2-dimensional interior yet omits the open region $`\{\Delta_{\mathrm{dec}} < 0\} \cap V_1(R_0)_{>0}`$ (where $`C_\Delta = \{99 x^2 - 2 x y - 2 x - 2 y = 0\} \sim 2 H_1 + H_2`$ avoids $`P_1, P_2`$, has $`C_\Delta^2 = 4, C_\Delta \cdot D = 6`$, and meets $`D`$ in 4 distinct points). Because singularities of normal surfaces are isolated, the 1-dimensional boundary $`\partial I`$ lies in $`\mathrm{Branch}(\pi)`$, yielding a branch curve $`B`$ meeting $`V_1(R_0)_{>0}`$ ($`\bar\kappa(B) \ge 0`$) and a ramified prime divisor $`E_0 \subset X_2^{\mathrm{norm}}`$ with ramification index $`e \ge 2`$ and $`\bar\kappa(E_0) \ge 0`$.
4. **2D dlt dual-graph & toric discrepancy proof ($`\bar\kappa(X_2^{\mathrm{norm}}) \ge 1`$):** On an snc compactification $`(\overline{X}_2, D_{X_2})`$ with $`D_{X_2} + E`$ snc, $`Z := \mathrm{div}(\overline{\pi}^* \omega_{V_1}) + D_{X_2} \in |K_{\overline{X}_2} + D_{X_2}|`$ is effective with $`\mathrm{ord}_E(Z) = e - 1 \ge 1`$. If $`\bar\kappa(X_2^{\mathrm{norm}}) = 0`$, running the 2D dlt $`(K_{\overline{X}_2} + D_{X_2})`$-MMP gives a pure divisorial contraction $`\mu : (\overline{X}_2, D_{X_2}) \to (S_{\min}, D_{\min})`$ with $`K_{S_{\min}} + D_{\min} \equiv 0`$. By the Negativity Lemma, $`E`$ contracts to a point $`q \in S_{\min}`$ with discrepancy $`a(E; S_{\min}, D_{\min}) = e - 1 \ge 1`$. Because $`q`$ is a 2D dlt surface singularity, $`g(E) = 0`$ and the local dual graph $`\Gamma_q`$ of $`\mu^{-1}(q) \cup \mu_*^{-1} D_{\min}`$ is a tree with at most two local branches $`B_1, B_2`$ of $`D_{\min}`$. Now $`\bar\kappa(E^\circ) \ge 0`$ forces $`|E \cap D_{X_2}| \ge 2`$, giving two neighbors $`F_1, F_2 \subset D_{X_2}`$ in disjoint components $`T_1, T_2`$ of $`\Gamma_q \setminus \{E\}`$. Since $`X_2^{\mathrm{norm}}`$ is affine, $`D_{X_2}`$ is connected and cannot lie inside the negative-definite fibre $`\mu^{-1}(q)`$; as $`E \not\subset D_{X_2}`$, paths in $`D_{X_2}`$ from $`F_1, F_2`$ to $`D_{X_2} \setminus \mu^{-1}(q)`$ must exit through distinct branches $`B_1 \subset T_1`$ and $`B_2 \subset T_2`$. Thus $`(S_{\min}, D_{\min})`$ at $`q`$ is a two-branch toric cyclic quotient singularity and $`E`$ lies on the unique geodesic between $`B_1`$ and $`B_2`$, forcing toric discrepancy $`a(E; S_{\min}, D_{\min}) = -1`$, contradicting $`a(E) \ge 1`$. Hence $`\bar\kappa(X_2^{\mathrm{norm}}) \ge 1`$.
5. **Affine log subadditivity (Fujino 2017, Cor. 1.6):** Since $`Z_0^{\mathrm{norm}}`$ is **affine** and $`X_{\mathrm{tot}} \to Z_0^{\mathrm{norm}}`$ is proper birational, $`\bar\kappa(X_{\mathrm{tot}}) = \bar\kappa(Z_0^{\mathrm{norm}})`$. Applying **O. Fujino (2017, *J. Math. Soc. Japan* 69(4), Cor. 1.6)** (proved via Theorem 1.3 and Gongyo's Proposition 4.1 using BCHM — unconditional in all dimensions for dominant morphisms out of affine varieties!) and **O. Fujino (2024, `arXiv:2402.04595v2`, Thm. 4.3)** ($`\bar\kappa(\mathbb{T}') = 0`$) to $`g : Z_0^{\mathrm{norm}} \to \mathbb{T}'`$ gives
   ```math
   \bar\kappa(X_{\mathrm{tot}}) = \bar\kappa(Z_0^{\mathrm{norm}}) \ge \bar\kappa(F') + \bar\kappa(\mathbb{T}') \ge 1 + 0 = 1 > 0,
   ```
   contradicting `(V)` ($`\bar\kappa(X_{\mathrm{tot}}) \le 0`$). *(Note: Kawamata 1981, Thm. 30 requires a base of log general type $`\bar\kappa(Y) = \dim Y`$ — confirmed by Fujino 2024, Rem. 6.2 — so it does not apply to $`\mathbb{T}'`$; applying Fujino 2017, Cor. 1.6 directly to affine $`Z_0^{\mathrm{norm}}`$ removes all extra hypotheses.)* $`\square`$

---

## 7. Four Exact Barriers for Remaining Transcendental $`\widetilde{D}`$ ($`\log\widetilde{D} \ge \eta m_2`$)

Theorems A2-V1–V6 collapse the entire open Branch A2 problem under qualitative `(V)` to the single remaining region

```math
\varepsilon_0 m_2 \le m_3 < 4.30 m_2, \qquad \log\widetilde{D} \ge \eta m_2 \;\; (\widetilde{D}\text{ transcendental over } K), \qquad j \in \{1, 2\}.
```

Four exact results show why qualitative `(V)` + $`\bar\kappa`$ stops sharply here (all verified symbolically in [verify_a2_global_vojta.py](../verify/verify_a2_global_vojta.py)):

### 7.1 Barrier 1 ($`j = 2`$): $`\bar\kappa(X_3) \ge +1`$, Yet Explicit Branch A2 Conic 3-Fold $`X_{\mathrm{kill}}`$ Has $`\bar\kappa(X_{\mathrm{kill}}) = -\infty`$

Write $`V_3 := \{(D, u, v, w) \in \mathbb{A}^4 : u v w = 1 + D(u + v)\}`$ ($`D = \widetilde{D}, x = D u, y = D v`$).
1. **The discriminant double cover $`X_3 = \{z^2 = \Delta_{\mathrm{dec}}\} \to V_3`$ actually satisfies $`\bar\kappa(X_3) \ge +1`$:** Parametrizing $`v = r u, s = D u = \frac{2(1+r)}{99 - 2 r - t^2}, z = t s`$, the two globally regular 3-forms $`\Omega_0 = -\frac{du \wedge dr \wedge dt}{u r (2 r + t^2 - 99)}`$ and $`\Omega_1 = r\,\Omega_0`$ produce two linearly independent pluricanonical sections $`\Omega_0^{\otimes 2}, \Omega_0 \otimes \Omega_1 \in H^0(\overline{X}_3, 2(K_{\overline{X}_3} + D_{X_3}))`$, proving $`\bar\kappa(X_3) \ge +1`$.
2. **Yet actual Branch A2 splits $`\Delta_{\mathrm{dec}} = U_0^2 + V_0^2`$, admitting a conic 3-fold $`X_{\mathrm{kill}} \to V_3`$ with $`\bar\kappa(X_{\mathrm{kill}}) = -\infty`$:** The map $`V_3 \to \mathbb{A}^2_{(x, y)}`$ fills in the blowup divisor over $`(0, 0)`$ inside $`V_3`$, collapsing $`V_3^\circ \cong \mathbb{G}_{m, u} \times \mathbb{G}_{m, r} \times \mathbb{A}^1_x`$ ($`\bar\kappa = -\infty`$). Explicitly, the 3-fold $`X_{\mathrm{kill}} \to V_3`$ given by
   ```math
   t = \frac{1 - s^2}{1 + s^2}, \quad r = \frac{99 - 101 t^2}{2}, \quad x = \frac{1 - t^2 + z^2}{t^2}, \quad y = r x, \quad D = \frac{x}{u}, \quad v = r u, \quad w = \frac{1 + x(1 + r)}{r u^2}
   ```
   has generic fibre $`\mathbb{A}^1_z`$ over $`(u, s)`$ (hence **$`\bar\kappa(X_{\mathrm{kill}}) = -\infty`$**), represents $`\Delta_{\mathrm{dec}} = U_0^2 + V_0^2`$ identically over $`\mathbb{Q}(s, z)`$ with $`U_0 = \frac{z(20 s - z(1 + s^2))}{1 - s^2}`$ and $`V_0 = \frac{z(2 s + 10 z(1 + s^2))}{1 - s^2}`$, and carries **exact rational Branch A2 conic points inside the physical decimal window** (at $`r_1 = 2, s = \frac{1}{14}, z = \frac{1}{3}`$: $`x = 0.1340 \in (\frac{1}{10}, \frac{2}{5})`$, $`y = 0.0027 > 0`$, $`10 x r_2 = 0.7184 < 1`$, $`r_3 = 1.2023 > 1`$, exact sphere and word residual `0`). Geometrically, this is isomorphic to the DD moving-divisor barrier (`dd-moving-divisor.md`, §1).

### 7.2 Barrier 2 ($`j = 1`$): Universal Two-Square Conic Family ($`\bar\kappa = 0`$)

For every rational $`m \in (0, \sqrt{99})`$ and $`\lambda \in \mathbb{Q}_{>0}`$, setting $`r_0 = \frac{99 - m^2}{2}`$, $`a = \frac{101 - m^2 + \lambda^2}{2 m \lambda}`$, $`c = \frac{101 - m^2 - \lambda^2}{2\lambda}`$, $`u = s`$, $`v = r_0 s`$, and $`D = s + a^2 / s`$ gives $`w \in \mathbb{Q}[s, s^{-1}]`$ on $`\mathbb{G}_{m, s}`$ ($`\bar\kappa = 0`$) with the exact two-square identity

```math
\Delta_{\mathrm{dec}}(s) = (m s^2 - a c)^2 + ((m a + c) s)^2
```

(for example $`m = 9, \lambda = 4 \implies r_0 = 9`$, and $`m = \frac{497}{50}, \lambda = 1 \implies r_0 = 0.0982`$, matching arbitrarily small $`y / x`$). Hence qualitative `(V)` cannot exclude $`j = 1`$ transcendental $`\widetilde{D}`$.

### 7.3 Barrier 3: Local Arithmetic Congruences Do Not Raise $`\bar\kappa`$

Once $`m_3 \ge \varepsilon_0 m_2`$, the `F10(5)` polynomial $`P(E) = (q Z_2)^2`$ has coefficients of height $`\ge \varepsilon_0 m_2`$ outside $`F`$ and reproduces the same conic discriminant, while `NormMod9` and the Deep-even $`3/7`$-adic Hensel lifts on `(31, 51)` / `(527, 3)` are local congruences outside $`S = \{\infty, 2, 5\}`$ leaving Zariski-dense subsets and therefore cannot increase $`\bar\kappa`$.

### 7.4 Barrier 4 (Unconditional): Sharpened Gaussian-Norm Lowest-Term Criterion ($`g_- + g_+ > 1`$)

An unrestricted rule asserting that a unique lowest-weight term of a Laurent Gaussian norm $`G(s) = N(f(s))`$ always has odd part $`\equiv 1 \pmod 4`$ is **false**, as shown by the counterexample $`N(1 + s + (1+i)/s) = 3 + 2s + 2/s + s^2 + 2/s^2`$. The exact sharp condition is:

**Proposition (Unconditional).** Let $`f(s) = \sum_k c_k s^k \in \mathbb{Q}(i)[s, s^{-1}]`$ with irrational weight $`q = w(s)`$, and let $`G(s) = N(f(s)) = \sum_n A_n s^n`$ have unique lowest-weight term $`A_{n_0} s^{n_0}`$ ($`w_0 = w(A_{n_0} s^{n_0})`$) with left/right gaps $`g_-(G) := \min_{n < n_0}(w(A_n s^n) - w_0)`$ and $`g_+(G) := \min_{n > n_0}(w(A_n s^n) - w_0)`$. Then $`n_0 = 2 k_0`$ is even, and whenever **$`g_-(G) + g_+(G) > 1`$**, one has $`\mathrm{odd}(A_{n_0}) \equiv 1 \pmod 4`$.

*Proof (3 lines).* Since $`q`$ is irrational, $`w(c_k s^k) := \frac{1}{2} v_2(N(c_k)) + k q`$ attains a unique minimum $`w_f = w_0 / 2`$ at $`k_0`$ ($`n_0 = 2 k_0`$). For every $`z \in \mathbb{Q}(i)`$, $`v_2(2\mathrm{Re}(z)) \ge v_2(z) + \frac{1}{2}`$. If $`\mathrm{odd}(A_{2 k_0}) \equiv 3 \pmod 4`$, some cross-term $`2\mathrm{Re}(c_{k_0 - j} \bar c_{k_0 + j})`$ ($`j \ge 1`$) has 2-adic valuation $`\le v_2(N(c_{k_0})) + 1`$, forcing $`g_-(f) + g_+(f) \le \frac{1}{2}`$ (so each is $`< \frac{1}{2}`$). At the index $`j_- < k_0`$ attaining $`g_-(f) > 0`$, the diagonal term $`N(c_{j_-}) s^{2 j_-}`$ has weight $`2 w_f + 2 g_-(f)`$, whereas every cross-term at $`s^{2 j_-}`$ has weight $`\ge 2 w_f + \frac{1}{2} + g_-(f) > 2 w_f + 2 g_-(f)`$ and cannot cancel it; hence $`g_-(G) \le 2 g_-(f)`$ and symmetrically $`g_+(G) \le 2 g_+(f)`$, giving $`g_-(G) + g_+(G) \le 1`$, contradiction. $`\square`$

The bound is **sharp**: $`N(1 + s + (1+i)/s)`$ with $`0 < q < \frac{1}{2}`$ has $`g_- = 1 - 2 q`$, $`g_+ = 2 q`$, hence $`g_- + g_+ = 1`$ and $`\mathrm{odd}(A_0) = 3 \equiv 3 \pmod 4`$. Theorems A2-V1–V6 never invoke this rule (100% immune), and Barrier 2's $`\Delta_{\mathrm{dec}}(s)`$ is already an exact Gaussian norm, so $`g_- + g_+ > 1`$ does not break Barrier 2.

---

## 8. Verified External Literature Citations

- **O. Fujino**, *On quasi-Albanese maps*, `arXiv:2402.04595v2` (2024): **Theorem 4.3** (p. 25, $`\bar\kappa(G) = 0`$), **Theorem 6.1 & Remark 6.2** (p. 29, confirming Kawamata 1981 Thm. 30 requires $`\bar\kappa(Y) = \dim Y`$), **Theorem 6.3** (p. 29, rel-dim-1 log subadditivity), **Theorem 9.3** (p. 37, normal finite cover of quasi-abelian variety with $`\bar\kappa = 0`$ is étale).
- **O. Fujino**, *On subadditivity of the logarithmic Kodaira dimension*, *J. Math. Soc. Japan* **69**(4) (2017), 1565–1581 (`arXiv:1406.2759v8`; Corrigendum: *J. Math. Soc. Japan* **72**(4) (2020), 1181–1187): **Theorem 1.3** (p. 2), **Proposition 4.1** (p. 15, Y. Gongyo via BCHM 2010), and **Corollary 1.6** (p. 3, proof pp. 16–17: unconditional log subadditivity $`\bar\kappa(V) \ge \bar\kappa(F') + \bar\kappa(W)`$ for any dominant morphism out of an affine variety $`V`$ in arbitrary dimension).
