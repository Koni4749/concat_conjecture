# Proportional Prefix Closures ($`a_1 / b_1 = a_2 / b_2`$)

Assume positive integers $`a_1, a_2, a_3, b_1, b_2, b_3`$ with $`\gcd(a_i, b_i) = 1`$ satisfy the base-$`\beta`$ concatenation equation and $`a_1 / b_1 = a_2 / b_2`$. Coprimality forces $`a_1 = a_2 =: a`$ and $`b_1 = b_2 =: b`$. Write

```math
d = \mathrm{digits}_\beta(a), \quad e = \mathrm{digits}_\beta(b), \quad n_3 = \mathrm{digits}_\beta(a_3), \quad m_3 = \mathrm{digits}_\beta(b_3), \quad s_3 = n_3 - m_3,
```

and $`F_a = \beta^d + 1`$, $`F_b = \beta^e + 1`$, $`A = a F_a \beta^{n_3} + a_3`$, $`B = b F_b \beta^{m_3} + b_3`$, $`x = a / b`$, $`X = a_3 / b_3`$, $`Y = A / B`$ (so $`Y^2 = 2 x^2 + X^2`$).

*(Note that coprime solutions with $`d \neq e`$ exist in other bases: e.g., $`(2, 2, 1)/(1, 1, 1)`$ in base $`\beta = 2`$ has $`d = 2 = e + 1`$ and $`s_3 = 0`$.)*

---

## Theorem P1 (All-Base Divisibility — Lean 4 Certified)

**Statement.** In every integer base $`\beta \ge 2`$, any coprime proportional-prefix solution satisfies:
1. $`b \mid b_3`$;
2. writing $`k := b_3 / b \in \mathbb{Z}_{>0}`$, we have $`L = \mathrm{lcm}(b, b_3) = b_3`$, $`\gcd(k, H) = 1`$, and $`k \mid (\beta^e + 1)\beta^{m_3}`$.

**Proof.** Let $`g = \gcd(b, b_3)`$, $`b' = b / g`$, $`b_3' = b_3 / g`$, so $`\gcd(b', b_3') = 1`$ and $`L = g b' b_3'`$. The integer sphere and word equations give $`H^2 = 2(b_3' a)^2 + (b' a_3)^2`$ and $`B H = L A`$. Cancelling $`g`$ from $`B = g(b'(\beta^e + 1)\beta^{m_3} + b_3')`$ yields

```math
\big(b'(\beta^e + 1)\beta^{m_3} + b_3'\big) H = b' b_3' A.
```

Since $`\gcd(b', b'(\beta^e + 1)\beta^{m_3} + b_3') = \gcd(b', b_3') = 1`$, we get $`b' \mid H`$. Then $`(b')^2 \mid H^2 - (b' a_3)^2 = 2(b_3' a)^2`$. Since $`\gcd(b', b_3' a) = 1`$, $`(b')^2 \mid 2`$, forcing $`b' = 1`$, i.e., $`b \mid b_3`$.

Setting $`k = b_3 / b`$ gives $`((\beta^e + 1)\beta^{m_3} + k) H = k A`$ and $`H^2 = 2 k^2 a^2 + a_3^2`$. Any prime $`p \mid \gcd(k, H)`$ divides $`a_3^2`$ and $`b_3 = k b`$, contradicting $`\gcd(a_3, b_3) = 1`$. Thus $`\gcd(k, H) = 1`$, and $`k \mid (\beta^e + 1)\beta^{m_3}`$. $`\blacksquare`$

Formalized in [ProportionalPrefix.lean](../lean/ConcatConjecture/ProportionalPrefix.lean) (`proportional_prefix_b_dvd_b3_base`, `proportional_prefix_b_dvd_b3`).

---

## Theorem P2 (All-Base $`d < e`$ Impossibility — Lean 4 Certified)

**Statement.** In every integer base $`\beta \ge 2`$ (even without assuming coprimality), no proportional-prefix solution has $`d < e`$.

**Proof.** Write $`\beta_3 = b_3 / \beta^{m_3} \in [1/\beta, 1)`$ and $`\alpha = a_3 / \beta^{m_3} = X \beta_3`$. Since $`Y^2 = 2 x^2 + X^2 > X^2`$, we have $`Y > X > 0`$. From $`A / \beta^{m_3} = Y (B / \beta^{m_3})`$,

```math
(Y - X)\beta_3 = \beta^{s_3} a F_a - Y b F_b > 0 \implies \frac{Y}{x} < \beta^{s_3} \frac{\beta^d + 1}{\beta^e + 1}.
```

Meanwhile, $`a \le \beta^d - 1`$, $`b \ge \beta^{e-1}`$, $`a_3 \ge \beta^{n_3 - 1}`$, and $`b_3 < \beta^{m_3}`$ imply

```math
\frac{X}{x} > \beta^{s_3 - 1} \frac{\beta^{e - 1}}{\beta^d - 1} = \beta^{s_3} \frac{\beta^{e - 2}}{\beta^d - 1}.
```

Since $`X / x < Y / x`$, cancelling $`\beta^{s_3} > 0`$ gives $`\beta^{2 e - 2} + \beta^{e - 2} < \beta^{2 d} - 1`$. However $`d < e \implies e \ge d + 1 \implies 2e - 2 \ge 2d`$, a contradiction. $`\blacksquare`$

Formalized in [ProportionalPrefix.lean](../lean/ConcatConjecture/ProportionalPrefix.lean) (`proportional_prefix_d_lt_e_false_base`, `proportional_prefix_d_lt_e_false`).

---

## Theorem P3 (Base-10 Structural Collapse and Closure of All Even $`e \ge 2 \to \infty`$ — Lean 4 Certified)

**Statement.** Assume a coprime base-10 solution with $`a_1 = a_2 = a`$ and $`b_1 = b_2 = b`$, and let $`k = b_3 / b`$, $`t = (10^e + 1)10^{m_3} / k`$. Then:
1. **$`d = e + 1`$** and **$`s_3 \ge 0`$** ($`n_3 \ge m_3`$); moreover $`e \ge 2`$.
2. **$`2 s_3 < e`$**, $`e + 3 \le m_3 \le (43 e + 17) / 10`$ (and $`m_3 \le 3 e + 1`$ when $`v_2(k) \neq m_3 - 1`$), and $`10^{m_3 - 1 - e} < k < C(e, s_3) \cdot 10^{m_3 - 1 - e}`$, with $`C(3, 0) = \frac{250}{247}`$, $`C(e, 0) = \frac{5000}{4949}`$ ($`e \ge 5`$), and $`C(e, s_3) = \frac{2500}{2497}`$ ($`s_3 \ge 1`$).
3. **$`p`$-adic and mod-9 locks:**
   - $`v_5(k) \le \lfloor m_3 / 3 \rfloor`$, and $`v_5(k) \ge 1 \implies 2 \mid (m_3 - 3 v_5(k))`$;
   - $`v_2(k) \in \{0\} \cup [1, \lfloor m_3 / 3 \rfloor] \cup \{m_3 - 1\}`$, where $`v_2(k) = 0 \implies 2 \mid m_3`$, $`1 \le v_2(k) \le \lfloor m_3 / 3 \rfloor \implies 2 \mid (m_3 - 3 v_2(k))`$, and $`v_2(k) = m_3 - 1 \implies 2^{m_3 - 1 + s_3} \mid ((10^e + 1)5^{m_3} + \mathrm{odd}(k))`$;
   - $`k \bmod 9 \notin \{1, 7\}`$;
   - **$`\mathrm{odd}(k) \equiv 3 \pmod 4`$ unconditionally.**
4. **Closure of all even $`e \ge 2 \to \infty`$:** Every even $`e = 2r \ge 2`$ is impossible; hence **$`e \ge 3`$ is odd**.

**Proof outline.**
1. **Digit lock ($`d = e + 1`$, $`s_3 \ge 0`$):** $`d < e`$ fails by Theorem P2, and $`d = e`$ is closed because $`x \in (1/10, 10)`$ with $`Y^2 = 2 x^2 + X^2`$ contradicts the base-10 concatenation ratio bounds. If $`s_3 = -g \le -1`$, the carrier inequality forces $`d - e \ge g + 1 \ge 2`$, yielding $`X/x < 1/10`$ while $`Y/x > 25/3`$, contradicting $`(Y/x)^2 = 2 + (X/x)^2`$. If $`d - e = \delta \ge 2`$ and $`s_3 \ge 0`$, then $`X/x < 10^{s_3 + \delta - 2}`$ while $`Y/x > \frac{5}{6} 10^{s_3 + \delta}`$, again contradicting $`(Y/x)^2 = 2 + (X/x)^2`$. One-digit prefixes ($`e = 1`$) with $`n_3 \ge m_3`$ are empty, so $`e \ge 2`$.
2. **Archimedean bounds:** For $`e \ge 2`$, $`\beta_3 / b < 1/10`$ gives $`Y/x > \frac{99}{10} 10^{s_3}`$, hence $`X/x > \frac{97}{10} 10^{s_3}`$, $`b > \frac{97}{100} 10^e`$, and $`10^{m_3 - 1 - e} < k < \frac{100}{97} 10^{m_3 - 1 - e}`$, which immediately eliminates $`m_3 \le e + 2`$ (no integer in $`(1, 100/97)`$ or $`(10, 1000/97)`$). Bootstrapping $`\beta_3 / b < 2 / 10^e`$ gives $`2 = (Y/x)^2 - (X/x)^2 > 17 \cdot 10^{2 s_3 - e}`$ for $`s_3 \ge 1, e \ge 3`$ (and $`s_3 = 0`$ directly for $`e = 2`$), forcing $`2 s_3 < e`$ and the sharp upper constants $`C(e, s_3)`$.
3. **$`p`$-adic locks and upper bounds on $`m_3`$:** If $`v_5(k) = m_3`$, the 5-adic word balance forces $`5^{m_3} \mid (t + 2)`$, so $`5^{m_3} < 11 \cdot 10^{2e}`$, while $`5^{m_3} \le k < \frac{11}{10} 10^{m_3 - 1 - e}`$ gives $`10^{e+2} < 11 \cdot 2^{m_3}`$; squaring yields $`10^{2e+4} < 121 \cdot 4^{m_3} < 121 \cdot 5^{m_3} < 1331 \cdot 10^{2e}`$, contradiction. For $`1 \le v_5(k) \le m_3 - 1`$, equating 5-adic valuations of $`H^2 - a_3^2 = 2 k^2 a^2`$ gives $`m_3 = 3 v_5(k) + 2 v_5(a)`$. The exact same valuation match at $`p = 2`$ yields $`m_3 = 3 v_2(k) + 2 v_2(a)`$ for $`1 \le v_2(k) \le m_3 - 2`$ (eliminating $`\lfloor m_3/3 \rfloor < v_2(k) \le m_3 - 2`$), while $`v_2(k) = m_3 - 1`$ forces $`v_2(t + 2) \ge n_3 = m_3 + s_3 \ge 5`$. Combining $`k \le 2^{v_2(k)} 5^{v_5(k)} (10^e + 1)`$ with $`k > 10^{m_3 - 1 - e}`$ yields $`10 m_3 \le 43 e + 17`$ (and $`m_3 \le 3 e + 1`$ when $`v_2(k) \neq m_3 - 1`$).
4. **Unconditional $`\mathrm{odd}(k) \equiv 3 \pmod 4`$:**
   - When $`v_2(k) \le m_3 - 3`$, the scaled conic discriminant satisfies $`\Delta_{\mathrm{dec}} / b^2 = 10^{2 m_3}\big(10^{2 s_3}(10^{2e+2}+1) - (10^e+1)^2\big) - 2 k (10^e+1) 10^{m_3}`$. The first term has 2-adic valuation $`\ge 2 m_3`$, exceeding the second term's valuation $`m_3 + 1 + v_2(k) \le 2 m_3 - 2`$ by at least 2. Since $`(10^e+1)5^{m_3} \equiv 1 \pmod 4`$, we get $`\mathrm{odd}(\Delta_{\mathrm{dec}}/b^2) \equiv -\mathrm{odd}(k) \pmod 4`$; since $`\Delta_{\mathrm{dec}}`$ is represented by a sum of two squares times a square, $`\mathrm{odd}(\Delta_{\mathrm{dec}}/b^2) \equiv 1 \pmod 4`$, forcing $`\mathrm{odd}(k) \equiv 3 \pmod 4`$.
   - When $`v_2(k) = m_3 - 1`$, $`v_2(t + 2) \ge 5`$ implies $`4 \mid ((10^e+1)5^{m_3} + \mathrm{odd}(k))`$, again forcing $`\mathrm{odd}(k) \equiv 3 \pmod 4`$.
5. **All even $`e = 2r \ge 2`$ closed in 3 lines:** By Theorem P1, $`k \mid ((10^r)^2 + 1^2) 10^{m_3}`$. Every odd prime divisor of $`(10^r)^2 + 1^2`$ is $`\equiv 1 \pmod 4`$, as is $`5`$. Hence $`\mathrm{odd}(k) \equiv 1 \pmod 4`$, contradicting $`\mathrm{odd}(k) \equiv 3 \pmod 4`$. $`\blacksquare`$

Formalized in [ProportionalPrefix.lean](../lean/ConcatConjecture/ProportionalPrefix.lean) (`same_prefix_equal_digits_impossible`, `proportional_prefix_d_eq_e_add_one_and_s3_nonneg`, `proportional_prefix_padic_and_odd_k_mod4`, `proportional_prefix_even_e_false`, `proportional_prefix_odd_e_ge_three`). *(The earlier $`1 \le e \le 20`$ closure — Theorem P4 — is strictly subsumed by Theorem P9 below, which closes all $`1 \le e \le 4{,}000`$ in zero-float arithmetic; the Lucas primality certificate $`a = 22`$ for 19-digit $`p_{19} = (10^{19}+1)/11`$ is verified both in Lean 4 as `pp_prime_p19` and in [verify_proportional_prefix_p5_p9.py](../verify/verify_proportional_prefix_p5_p9.py).)*

---

## Lemma P0 (Exact $`b`$-Elimination Discriminant Identity `(PP)`, Coprime Odd Reduction & Mod-9 Lock — Lean 4 Certified)

For any surviving odd-$`e \ge 3`$ base-10 proportional-prefix solution with $`U := (10^{e+1} + 1)10^{m_3 + s_3}`$, $`E := 10^e`$, $`M := 10^{m_3}`$, $`R := 10^{s_3}`$, $`u := 2^{v_2(k)} 5^{v_5(k)}`$, and $`k = u k_0`$ ($`k_0 t_0 = E + 1`$, $`\gcd(k_0 t_0, 10) = 1`$), eliminating $`a_3 = (t + 1)H - U a`$ in $`H^2 - a_3^2 = 2 k^2 a^2`$ yields

```math
t(t + 2) H^2 - 2(t + 1) U a H + (U^2 + 2 k^2) a^2 = 0.
```

Hence $`S^2 := U^2 - 2 t(t + 2) k^2 \in \mathbb{Z}_{>0}^2`$, independent of $`b`$, with unique positive root $`a_3 / a = ((t + 1)S + U) / (t(t + 2))`$ (the opposite sign gives $`U - (t+1)S < 0`$ since $`2(t+1)^2 k^2 < 2(E+2)^2 M^2 < (10E+1)^2 M^2 \le U^2`$). Setting $`y := S / M \in \mathbb{Z}[1/10]`$ gives the system **(PP)**:

```math
k_0 t_0 = E + 1, \qquad y^2 = R^2(10E + 1)^2 - 2(E + 1)^2 - 4\frac{u}{M}(E + 1)k_0.
```

Moreover:
1. **Coprime odd reduction:** Since $`H^2 - a_3^2 = 2 k^2 a^2`$ and $`\gcd(k, H) = 1`$, any prime power $`p^r \parallel \gcd(H, a_3)`$ satisfies $`p \nmid k`$ and $`p^{2r} \mid 2 a^2`$, hence $`p^r \mid a`$; conversely $`p^r \mid \gcd(a, a_3) \implies p^{2r} \mid H^2 \implies p^r \mid H`$. Thus $`g := \gcd(a, a_3) = \gcd(H, a_3)`$. Dividing by $`g`$ gives $`\tilde{H} := H/g`$, $`\tilde{a}_3 := a_3/g`$, $`\tilde{a} := a/g`$ with $`\gcd(\tilde{H}, \tilde{a}_3) = 1`$ and $`\tilde{H}^2 - \tilde{a}_3^2 = 2 k^2 \tilde{a}^2`$, which forces both $`\tilde{H}, \tilde{a}_3`$ odd, $`\gcd(\tilde{H} + \tilde{a}_3, \tilde{H} - \tilde{a}_3) = 2`$, and $`(\tilde{H} + \tilde{a}_3)(\tilde{H} - \tilde{a}_3) = 2 k^2 \tilde{a}^2`$.
2. **Mod-9 lock:** Since $`E, M, R \equiv 1 \pmod 9`$, reducing **`(PP)`** modulo $`9`$ gives $`S^2 \equiv 11^2 - 2 \cdot 2^2 - 8 k \equiv k + 5 \pmod 9`$, forcing $`k \bmod 9 \in \{2, 4, 5, 8\}`$ (in particular $`3 \nmid k`$).

Formalized in [ProportionalPrefixP5P6.lean](../lean/ConcatConjecture/ProportionalPrefixP5P6.lean) (`proportional_prefix_lemma_P0`) and verified identically in [verify_proportional_prefix_p5_p9.py](../verify/verify_proportional_prefix_p5_p9.py) and [verify_conditional_bounds.py](../verify/verify_conditional_bounds.py). $`\blacksquare`$

---

## Extension: Theorems P5–P9 (Zero-Float Verifier: `verify_proportional_prefix_p5_p9.py`)

In what follows, write $`E := 10^e`$, $`M := 10^{m_3}`$, $`R := 10^{s_3}`$, $`k = 2^{v_2} 5^{v_5} k_0`$ ($`\gcd(k_0, 10) = 1`$), $`t_0 := (E + 1) / k_0`$ ($`k_0 t_0 = E + 1`$), $`N := m_3 - v_5`$, $`t = 2^{m_3 - v_2} 5^N t_0`$, and use the coprime odd reduction $`(\tilde{H}, \tilde{a}_3, \tilde{a})`$ and mod-9 lock of Lemma P0 above.

The $`2`$-adic dichotomy of Theorem P3(3) splits all odd-$`e \ge 3`$ solutions into:
- **Case A:** $`0 \le v_2 \le \lfloor m_3 / 3 \rfloor`$ (forces $`2 \mid (m_3 + v_2)`$);
- **Case B:** $`v_2 = m_3 - 1`$ (forces $`v_2(t + 2) \ge m_3 + s_3`$).

---

### Theorem P5 (100% Zero-Computation Closure of Case A, All Odd $`e \ge 3 \to \infty`$ — Lean 4 Certified)

**Statement.** No coprime base-10 proportional-prefix solution with any odd $`e \ge 3`$ lies in Case A ($`0 \le v_2(k) \le \lfloor m_3/3 \rfloor`$). Consequently, **every remaining proportional-prefix solution lies in Case B ($`v_2(k) = m_3 - 1`$)**.

**Proof.**
1. **Universal Jacobi lock:** Since $`e`$ is odd and $`10^e \equiv -1 \pmod{k_0}`$, we have $`-10 \equiv (10^{(e+1)/2})^2 \pmod p`$ for every prime $`p \mid k_0`$, so $`(-10/k_0) = +1`$. Since $`k_0 \equiv \mathrm{odd}(k) \equiv 3 \pmod 4`$ and $`5 \equiv 1 \pmod 4`$, quadratic reciprocity gives $`(2/k_0)(k_0/5) = -1`$.
2. **Universal $`5`$-adic lock on `(PP)`:** Write $`S^2 = T_1 - T_2`$ with $`T_1 := M^2(R^2(10E+1)^2 - 2(E+1)^2)`$ and $`T_2 := 4k(E+1)M`$. Since $`v_5(T_1) = 2 m_3 > m_3 + v_5 = v_5(T_2)`$ (as $`v_5 \le \lfloor m_3/3 \rfloor`$, $`m_3 \ge 6`$), we obtain $`v_5(S^2) = m_3 + v_5`$ (forcing $`2 \mid (m_3 + v_5)`$, i.e., **$`N`$ is even**) and $`S^2/5^{m_3+v_5} \equiv -4 \cdot 2^{m_3+v_2} k_0 (E+1) \equiv 2^{m_3+v_2} k_0 \pmod 5`$, whence $`(k_0/5) = (-1)^{m_3 + v_2}`$.
3. **Case A contradiction:** In Case A, $`2 \mid (m_3 + v_2)`$, so $`(k_0/5) = +1`$. Meanwhile $`v_2(T_1) - v_2(T_2) = m_3 - v_2 - 2 + \mathbf{1}_{s_3 \ge 1} \ge 3`$ everywhere except $`(e, m_3, v_2, s_3) = (3, 6, 2, 0)`$, where $`100 < k < \frac{250}{247}\cdot 100 < 102`$ forces odd $`k = 101`$, contradicting $`v_2 = 2`$. Hence $`S^2/2^{m_3+v_2+2} \equiv -5^{m_3+v_5}(E+1)k_0 \equiv -k_0 \pmod 8`$, forcing $`k_0 \equiv 7 \pmod 8`$ and $`(2/k_0) = +1`$. This contradicts $`(2/k_0)(k_0/5) = -1`$. $`\blacksquare`$

Formalized in [ProportionalPrefixP5P6.lean](../lean/ConcatConjecture/ProportionalPrefixP5P6.lean) (`pp_jacobi_lock`, `pp_5adic_valuation_and_unit_lock`, `proportional_prefix_caseA_false`, `proportional_prefix_caseB_forced`).

---

### Theorem P6 (Case B Exact Locks, Square-Splitting, 13 Certified Infinite 5-Power Towers & Odd $`1 \le m \le 99`$ Classification — Part I & $`\Phi_5`$ Criterion Lean 4 Certified)

**Part I — Exact Structural Locks.** Every remaining base-10 proportional-prefix solution lies in Case B ($`e \ge 3`$ odd, $`v_2(k) = m_3 - 1`$, $`N = m_3 - v_5`$ even, $`t = 2 \cdot 5^N t_0`$) and satisfies:
1. **Mod-40 lock:** $`(k_0/5) = -1`$, $`k_0 \equiv t_0 \equiv 7 \pmod 8`$, and $`\{k_0 \bmod 40,\; t_0 \bmod 40\} = \{7, 23\}`$ (so $`k_0, t_0 \ge 7`$).
2. **Exact $`5`$- and $`2`$-adic valuations of $`\tilde{a}`$:** $`v_5(\tilde{a}) = (m_3 - 3 v_5)/2`$ and $`v_2(\tilde{a}) = v_2(a)`$. In particular, $`5 \nmid b`$ whenever $`3 v_5 < m_3`$ (including all $`v_5 = 0`$, where $`5^{m_3/2} \mid a`$).
3. **Archimedean window:** $`5^{N-1} < E k_0 < C_e \cdot 5^{N-1}`$ ($`C_3 = 250/247`$, $`C_e = 5000/4949`$ for $`e \ge 5`$).
4. **Exact $`2`$-adic locks:** Putting $`M_2 := m_3 + s_3 - 1 + v_2(a)`$ and $`q_B := (5^N t_0 + 1)/2^{M_2}`$, we have $`v_2(5^N t_0 + 1) = M_2 \ge m_3 - 1 \ge N - 1`$ ($`q_B`$ odd) and **$`v_2(5^N + k_0) = e`$ exact** (since $`t_0(5^N + k_0) = (5^N t_0 + 1) + 10^e`$ and $`M_2 \ge e + 2 > e`$).
5. **Exact square-splitting:** Writing $`\tilde{H} + \tilde{a}_3 = 4 Y^2`$, $`\tilde{H} - \tilde{a}_3 = 2 X^2`$ ($`\gcd(X, 2Y) = 1`$), $`X = 5^{N/2} k_X' a_X'`$, $`Y = 2^{m_3 - 2 + v_2(a)} k_Y' a_Y'`$ ($`k_0 = k_X' k_Y'`$, $`\tilde{a}' = a_X' a_Y'`$), we have $`a_X' \mid t_0`$, $`a_Y' \mid q_B`$, $`W_+ := t_0 (k_Y')^2 a_Y' / a_X'`$, $`W_- := q_B (k_X')^2 a_X' / a_Y'`$, $`W_+ W_- = t_0 q_B k_0^2`$,

```math
5^{N/2 + s_3}(10E + 1) = 2^{m_3 - s_3 - 2 + v_2(a)} W_+ + W_-, \qquad q_B \tilde{a}' \equiv 5^{N/2 + s_3} \pmod 8.
```

**Part II — 13 Deterministically Certified Infinite $`5`$-Power Towers.** If $`m \ge 1`$ is odd and every prime factor $`p \mid (10^m + 1)`$ satisfies $`p \equiv 1, 4 \pmod 5`$, then by induction every prime $`p \mid (10^{m \cdot 5^r} + 1)`$ satisfies $`(p/5) = +1`$ (since any prime dividing $`y^4 - y^3 + y^2 - y + 1`$ satisfies $`\mathrm{ord}_p(-y) = 5 \mid (p - 1)`$), contradicting $`(k_0/5) = -1`$ for **all $`e = m \cdot 5^r`$ ($`r \ge 0`$)**. Using deterministic recursive Lucas and Brillhart–Lehmer–Selfridge (1975, Theorem 5, $`B_1 = 1`$) certificate trees verified down to trial division in [verify_proportional_prefix_p5_p9.py](../verify/verify_proportional_prefix_p5_p9.py) (zero floats, stdlib only), all 13 primitive odd exponents below are sealed unconditionally:

```math
m \in \{1,\; 7,\; 13,\; 19,\; 29,\; 31,\; 43,\; 53,\; 61,\; 67,\; 71,\; 293,\; 641\}.
```

Notable certified large primes: 292-digit $`p_{292} = (10^{293}+1)/11`$ (BLS75 Thm 5, $`a = 3`$, 141-digit $`F_1`$) and 640-digit $`p_{640} = (10^{641}+1)/11`$ (BLS75 Thm 5, $`a = 3`$, $`s = 0`$, 320-digit $`F_1 = 10(10^{320}-1)/11`$). Part I, the $`\Phi_5`$ tower criterion, and the four small infinite towers $`m \in \{1, 7, 13, 19\}`$ (including `pp_prime_p19`) are formalized in [ProportionalPrefixP5P6.lean](../lean/ConcatConjecture/ProportionalPrefixP5P6.lean) (`proportional_prefix_caseB_locks`, `proportional_prefix_caseB_square_splitting`, `proportional_prefix_phi5_tower_false`, `proportional_prefix_tower_m{1,7,13,19}_false`).

**Part III — 100% Classification of All 50 Odd $`1 \le m \le 99`$.** Every odd $`m \in [1, 99]`$ is classified with zero gaps: **10** multiples of $`5`$, **11** primitive certified tower bases ($`\{1, 7, 13, 19, 29, 31, 43, 53, 61, 67, 71\}`$), and **29** primitive disproved bases each carrying a certified prime $`p \mid (10^m + 1)`$ with $`p \equiv 2, 3 \pmod 5`$ (including $`m = 59`$: $`p_{22} = 1090805842068098677837 \equiv 2`$; $`m = 97`$: $`p_{24} = 102527361354613106010527 \equiv 2`$, $`p_{33} = 323338434891034089173475790125293 \equiv 3`$).

---

### Theorem P7 (Unconditional Global Finiteness)

**Statement.** There are at most **finitely many** coprime base-10 proportional-prefix solutions across all digit lengths $`d, e, n_3, m_3 \ge 1`$. *(100% unconditional via Ridout 1958 and Schlickewei 1977.)*

**Proof.** Set $`S := \{\infty, 2, 5\}`$ and $`\lambda := \frac{\log 2}{\log 5} \approx 0.43068`$. By Theorem P5 and P6, every solution lies in Case B with $`5^{N-1} \asymp 10^e k_0`$ and $`v_2(5^N t_0 + 1) = M_2 \ge N - 1`$. Since fixing $`e`$ admits only finitely many solutions, it suffices to bound $`e`$ in both complementary branches:
- **Branch 1 ($`t_0 \le k_0`$, $`n = 2`$ — Ridout 1958 / Schlickewei 1977):** For primitive $`\mathbf{x}_A = (5^N t_0, 1) \in \mathbb{Z}^2`$ ($`H(\mathbf{x}_A) \asymp 10^{2e}`$), taking unimodular forms $`(x_1, x_2)`$ at $`\infty, 5`$ and $`(x_1 + x_2, x_2)`$ at $`v = 2`$ gives product $`\le 2 t_0 \cdot 2^{-N} \ll 10^{(0.5 - 1.5\lambda)e} \approx 10^{-0.1460 e} \ll H(\mathbf{x}_A)^{-0.073}`$. Thus solutions lie in finitely many lines $`c_1(5^N t_0) + c_2 = 0`$, bounding $`e`$.
- **Branch 2 ($`k_0 < t_0`$, $`n = 3`$ — Schlickewei 1977):** For primitive $`\mathbf{x}_B = (10^e 5^N, 5^N, k_0) \in \mathbb{Z}^3`$ ($`H(\mathbf{x}_B) \ll 10^{2.5 e}`$), note $`x_1 + x_2 + x_3 = k_0(5^N t_0 + 1)`$ has $`v_2 \ge N - 1`$. Taking $`(x_1, x_2, x_3)`$ at $`\infty, 5`$ and $`(x_1+x_2+x_3, x_1, x_3)`$ ($`\det = -1`$) at $`v = 2`$ gives product $`\le 2 k_0 \cdot 2^{-N} \ll 10^{(\kappa - (1+\kappa)\lambda)e} \le 10^{-0.1460 e} \ll H(\mathbf{x}_B)^{-0.058}`$ (writing $`k_0 = 10^{\kappa e}`$, $`\kappa \le 0.5 + O(e^{-1}) < \frac{\lambda}{1-\lambda} \approx 0.7565`$). Thus solutions lie in finitely many planes $`c_1(10^e 5^N) + c_2(5^N) + c_3 k_0 = 0`$: if $`c_1 \neq 0`$, Archimedean dominance bounds $`e`$; if $`c_1 = 0, c_2 \neq 0`$, $`5^N \mid c_3`$ bounds $`N`$ and $`e`$; $`c_1 = c_2 = 0`$ is impossible. $`\blacksquare`$

---

### Theorems P8 & P8b (Effective Exponential Lower Bounds & Unconditional $`\min(k_0, t_0) > 10^{30}`$)

In Case B, $`\alpha_1 := 5 \in 1 + 4\mathbb{Z}_2`$, $`\alpha_1' := 25 \in 1 + 8\mathbb{Z}_2`$, and $`\alpha_2 \in \{-k_0, -t_0^{-1}\} \subset 1 + 8\mathbb{Z}_2`$ (multiplicatively independent from $`5`$, $`g = 1`$) satisfy $`v_2(25^{N/2} - (-t_0^{-1})) = M_2 \ge m_3 - 1 \ge N - 1`$ and $`v_2(25^{N/2} - (-k_0)) = e`$.

- **Theorem P8 (Bugeaud 2002, *Compositio Math.* 132, Theorem 2, $`m = 8, \mu = 4, c_2(4) = 53.6`$):** Every base-10 proportional-prefix solution satisfies (without computation) $`\log t_0 > 4.88 \times 10^{-4}(m_3 - 1) > 6.98 \times 10^{-4} e`$ and $`\log k_0 > 4.40 \times 10^{-4} e`$. Combined with Theorem P9 ($`e \ge 4{,}001`$) and Theorem P8b ($`\min(k_0, t_0) > 10^{30}`$), these sharpen to

```math
\log t_0 > 5.21 \times 10^{-4}(m_3 - 1) > 7.45 \times 10^{-4} e, \qquad \log k_0 > 4.70 \times 10^{-4} e \qquad (\forall\, e \ge 3).
```

- **Theorem P8b (Unconditional $`\min(k_0, t_0) > 10^{30}`$ via Bugeaud–Laurent 1996 + 128-bit Sweep):** Combining Theorem P9 ($`e \ge 4{,}001 > 128 \implies N \ge 5{,}728`$) with **both** Bugeaud–Laurent (1996) Théorème 4 ($`c = 18`$) and Corollaire 1 ($`c = 24`$) confines any solution with $`k_0 \le 10^{30}`$ to $`N \le 4{,}002{,}566`$ and any with $`t_0 \le 10^{30}`$ to $`N \le 2{,}578{,}449`$. An exact 128-bit zero-float sweep over all even $`N \in [4{,}294,\; 4{,}003{,}000]`$ in [verify_proportional_prefix_p5_p9.py](../verify/verify_proportional_prefix_p5_p9.py) returns **0 hits**, proving **$`\min(k_0, t_0) > 10^{30}`$ unconditionally for all $`e \ge 3 \to \infty`$**. (All cutoffs and derivative-monotonicity inequalities are checked in exact `Fraction` arithmetic.)

---

### Theorem P9 (3-Way Zero-Float Closure of All $`1 \le e \le 4{,}000`$)

**Statement.** No coprime base-10 proportional-prefix solution has $`\mathrm{numDigits}(b) \le 4{,}000`$ ($`b_1 = b_2 < 10^{4000}`$). Every remaining solution therefore lies in **Case B with odd $`e \ge 4{,}001`$, even $`N \ge 5{,}728`$, and $`\min(k_0, t_0) > 10^{30}`$**.

**Verification (`verify_proportional_prefix_p5_p9.py`, zero floats, stdlib only, `~0.8s` for Suite 3):** Every Case B pair $`(k_0, t_0)`$ with $`3 \le e \le 3{,}999`$ falls into one of three disjoint/covering integer sweeps:
1. **Part A ($`t_0 \le k_0 \implies t_0 < 2^{N-1}`$):** Downward $`\times 25`$ sweep of $`(-5^{-N}) \bmod 2^{N-1}`$ over even $`N \in [4, 11{,}444]`$ (`0` survivors).
2. **Part B ($`k_0 < t_0 \land k_0 < 2^e`$):** Upward $`\times 25`$ sweep of $`V = (-5^N) \bmod 2^{4001}`$ over even $`N \in [4, 7{,}446]`$, exploiting exact bit-$`e`$ equality $`v_2(5^N + k_0) = e`$ and proven bit-length window $`k_0.\mathrm{bit\_length}() \in \{\mathrm{bl}, \mathrm{bl} + 1\}`$ (`0` survivors).
3. **Part C ($`2^e \le k_0 \le \lfloor \sqrt{10^e+1}\rfloor < 2^{N-1}`$):** Narrow-band upward $`\times 25`$ sweep of $`(-5^N(10^e+1)) \bmod 2^{N-1}`$ across all 1,999 odd $`e \in [3, 3{,}999]`$ (`0` survivors).

Validated with 6 planted synthetic-$`N`$ self-tests covering small and high-$`e`$ / 60-bit-slice paths across Parts A, B, and C, plus naive brute-force divisor enumeration on odd $`3 \le e \le 35`$. $`\blacksquare`$

---

## Case B Deep Structural Attack: Theorems P10–P16 & Barriers B-PP1–B-PP4 (Zero-Float Verifier: `verify_proportional_prefix_caseB_attack.py`)

By Theorems P5–P9, every remaining base-10 proportional-prefix solution lies in **Case B** ($`v_2(k) = m_3 - 1`$, odd $`e \ge 4{,}001`$, even $`N = m_3 - v_5 \ge 5{,}728`$, $`\min(k_0, t_0) > 10^{30}`$). Retaining the notation of Theorem P6, put $`u_1 := t_0 / a_X'`$, $`u_2 := q_B / a_Y'`$, $`L_2 := m_3 - s_3 - 2 + v_2(a)`$, $`a = E + \delta_a`$, $`b = E - \delta_b`$, $`\kappa := (\log_{10} k_0)/e`$, and $`\rho := s_3 / e`$, so that Theorem P6(5)'s square-splitting equation reads

```math
5^{N/2 + s_3}(10 E + 1) = 2^{L_2} W_+ + W_-, \qquad W_+ = u_1 (k_Y')^2 a_Y', \qquad W_- = u_2 (k_X')^2 a_X', \qquad W_+ W_- = t_0 q_B k_0^2.
```

Combining the previously unused constraints — $`a < 10^{e+1}`$, $`b < 10^e`$, $`\gcd(a_3, b_3) = 1`$, $`a = g \cdot 2^{v_2(a)} 5^{(m_3 - 3 v_5)/2} a_X' a_Y'`$, integrality of $`a_3/a = ((t+1)S+U)/(t(t+2))`$, and the square-splitting equation above — yields seven unconditional theorems (**P10–P16**) and four sharp theoretical barriers (**B-PP1–B-PP4**), all independently verified in exact zero-float `int`/`Fraction` arithmetic in [verify_proportional_prefix_caseB_attack.py](../verify/verify_proportional_prefix_caseB_attack.py) (stdlib only, 8/8 suites).

---

### Theorem P10 (Symbolic Elimination of $`s_3 = (e-1)/2`$, Joint Trapping & Universal $`5`$-Adic Divisibility — Parts (1) & (3) Lean 4 Certified)

**Statement.** Every remaining base-10 proportional-prefix solution satisfies:
1. **Top boundary $`s_3 = (e - 1)/2`$ is impossible symbolically for all odd $`e \ge 3`$:** hence **$`0 \le s_3 \le (e - 3)/2`$** and $`L_2 \ge (e + 5)/2 \ge 4`$.
2. **Joint trapping chain:** With $`\varepsilon := \frac{10 R}{X/x} - 1 > 0`$, $`a / b < 1 + \varepsilon`$, $`\delta_a + \delta_b < \varepsilon E`$, $`E \le a < E + \varepsilon E - 1`$, $`E - \varepsilon E < b \le E - 1`$, and in Case B $`b k_0 > 5^{N - 1}`$ (strict) and $`a k_0 < 5^{N - 1}(1 + \varepsilon)`$.
3. **Universal $`5`$-adic divisibility and $`e`$-only $`2`$-adic reciprocal identity (all odd $`e \ge 3`$):** Putting $`r_0 := E k_0 - 5^{N - 1}`$, we have $`N - 1 \ge e + 2 > e`$, $`r_0 = 5^e r_1`$ with $`v_5(r_0) = e`$ exact, $`r_1 = 2^e k_0 - 5^{N - 1 - e} \equiv 7 \pmod 8`$ ($`r_1 \ge 7`$), and $`r_0 > \delta_b k_0`$. Setting $`m := r_1 t_0 - 2^e \in \mathbb{Z}_{>0}`$ gives $`m > (\delta_b - 1) 2^e`$ and

```math
5^{e + 1} m = 5 E^2 + 1 - 2^{M_2} q_B \qquad \big(\text{so } v_2(5^{e + 1} m - 1) = 2 e \text{ exact whenever } M_2 > 2 e\big).
```

4. **All-odd-$`e \ge 5`$ symbolic rational trapping:** With $`u := 10^{e - 2 s_3 - 2} = \frac{E}{100 R^2} \ge 10`$,
   - $`7 \cdot 5^e \le r_0 < \left(1 + \frac{101}{100} u\right) k_0`$ for all $`0 \le s_3 \le (e - 3)/2`$;
   - $`\delta_a + \frac{r_0}{k_0} < 1 + c u`$ with $`c = \frac{101}{100}`$ ($`s_3 \ge 1`$) and $`c = \frac{102}{100}`$ ($`s_3 = 0`$), implying $`a < \frac{10102}{10000} E`$.

**Proof outline.**
1. If $`s_3 = (e - 1)/2`$ ($`R^2 = E/10`$), $`X/x < 10 R(E-1)/E`$ while $`Y/x > R(10E-4)/(E+1/2)`$ (since $`\beta_3/b < \frac{25}{247 E}`$). Squaring and subtracting gives the exact rational identity $`(Y/x)^2 - (X/x)^2 - 2 > \frac{7.1 E^2 - 5.5 E - 2.5}{E(E+1/2)^2} > 0`$ for all $`E \ge 2`$, contradicting $`(Y/x)^2 - (X/x)^2 = 2`$. (An independent proof via Lemma P0's convex combination $`X/x = \frac{1}{t+2}\frac{R(10E+1)}{E+1} + \frac{t+1}{t+2}\frac{S}{M(E+1)}`$ uses $`(100u^3+u)^2 - (10u^2+1)^2(100u^2-18+u^{-2}) = 161 u^2 - 2 - u^{-2}`$ for $`u = R \ge 10`$.)
2. Immediate from $`b k = b_3 \ge M/10`$, $`a k < \frac{M}{10}(1+\varepsilon)`$, and $`5 \nmid k_0, k_0 \ge 7`$.
3. $`5^{N-1} > \frac{247}{250}\cdot 7 \cdot 10^e > 48 \cdot 5^e > 5^{e+2}`$ forces $`N - 1 \ge e + 2`$ (even $`N - 1 - e`$), giving $`v_5(r_0) = e`$ and $`r_1 \equiv -5^{N-1-e} \equiv 7 \pmod 8`$. Multiplying $`m = r_1 t_0 - 2^e`$ by $`5^{e+1}`$ and substituting $`k_0 t_0 = E + 1`$ and $`5^N t_0 = 2^{M_2} q_B - 1`$ yields $`5^{e+1} m = 5 E^2 + 1 - 2^{M_2} q_B`$.
4. From $`\frac{X/x}{10R} > \frac{S}{10RM(E+1)}`$, exact polynomial comparison of $`\left(\frac{S}{10RM(E+1)}\right)^2`$ against $`(1 - \delta_1)^2`$ and $`(1 + \delta_c)^{-2}`$ holds uniformly for all $`E \ge 10^5`$. $`\blacksquare`$

Parts (1) and (3) are formalized in [ProportionalPrefixP10P16.lean](../lean/ConcatConjecture/ProportionalPrefixP10P16.lean) (`proportional_prefix_s3_upper_bound`, `proportional_prefix_p10_5adic_and_m_identity`).

---

### Theorem P11 (Universal Quadratic Reciprocity Law & Zero-Computation Global Closure of $`u_2 = \square`$, $`a_Y' = q_B`$, and $`q_B = 1`$ — Lean 4 Certified)

**Statement.** For every odd-$`e \ge 3`$ Case B solution (zero computation, independent of P8/P9):
1. **Unitary divisor locks:** $`\gcd(E + 1, 10 E + 1) = 1`$, $`\gcd(W_+, W_-) = \gcd(a_Y', u_2) \mid \gcd(q_B, 10 E + 1)`$, and $`\gcd(u_1, a_X') = \gcd(u_1, k_X') = \gcd(u_1, u_2) = \gcd(u_2, k_Y') = 1`$. Any prime $`p \mid \gcd(q_B, 10 E + 1)`$ divides $`\gcd(a_Y', u_2)`$, forcing $`p^2 \mid q_B`$ and $`p \mid a_Y' \mid a`$.
2. **Universal reciprocity on divisors of $`q_B`$:** For every odd divisor $`d \mid q_B`$, $`(-t_0 / d) = +1`$ and **$`(d / t_0) = +1`$** (in particular $`(a_Y' / t_0) = (u_2 / t_0) = +1`$).
3. **Universal QR Law:**

```math
\left(\frac{2}{a_X'}\right) = (-1)^{N/2 + s_3 + 1}, \qquad \left(\frac{2}{u_2}\right) = -1 \iff u_2 \equiv 3 \text{ or } 5 \pmod 8.
```

4. **Immediate global closures (all odd $`e \ge 3 \to \infty`$):**
   - **$`u_2 = q_B / a_Y'`$ is never a perfect square;**
   - **$`u_2 = 1`$ ($`a_Y' = q_B`$) and $`q_B = 1`$ ($`5^N t_0 + 1 = 2^{M_2}`$) are 100% impossible** — hence $`q_B \ge u_2 \ge 3`$ and $`a_Y' \le q_B / 3`$ always;
   - whenever $`(2 / a_X') = +1`$ (e.g., $`a_X' = 1`$), **$`N/2 + s_3`$ is odd** and $`u_2 a_X' \equiv 5 \pmod 8`$ (if $`a_X' = 1`$, $`u_2 \equiv 5 \pmod 8, u_2 \ge 5`$).

**Proof.**
1. Odd $`e \implies 3 \nmid (E+1) \implies \gcd(E+1, 10E+1) = \gcd(E+1, 9) = 1`$. Since $`\gcd(W_+, W_-) \mid (10E+1)`$ is coprime to $`t_0 k_0 = u_1 a_X' k_X' k_Y'`$, the coprimality identities follow; reducing the square-splitting equation mod $`p \mid \gcd(q_B, 10E+1)`$ forces $`p \mid \gcd(a_Y', u_2)`$.
2. From $`5^N t_0 \equiv -1 \pmod p`$ ($`N`$ even) for every prime $`p \mid q_B`$, $`(-t_0 / p) = +1`$, so $`(-t_0 / d) = +1`$ by multiplicativity. Since $`t_0 \equiv 7 \equiv 3 \pmod 4`$, quadratic reciprocity gives $`(d / t_0) = (-1 / d)(t_0 / d) = (-t_0 / d) = +1`$.
3. Modulo any $`d \mid t_0`$, $`10 E + 1 \equiv -9 \pmod d`$ and $`2^{M_2} q_B \equiv 1 \pmod d \implies (q_B / d) = (2/d)^{M_2}`$. Reducing $`5^{N/2+s_3}(10E+1) = 2^{L_2} W_+ + W_-`$ mod $`u_1`$ and mod $`a_X'`$, taking Jacobi symbols, and multiplying (using $`u_1 a_X' = t_0 \equiv 7 \pmod 8`$, $`(5/t_0) = (-1/t_0) = -1`$, $`(a_X'/u_1)(u_1/a_X') = +1`$, $`(u_2/u_1)(a_Y'/a_X') = (u_2/a_X')(a_Y'/a_X') = (q_B/a_X') = (2/a_X')^{M_2}`$ from (2), and $`L_2 + M_2 = 2 m_3 + 2 v_2(a) - 3`$ odd) gives $`(2/a_X') = (-1)^{N/2+s_3+1}`$. Taking $`(2 / \cdot)`$ of $`u_2 a_X' \equiv W_- \equiv 5^{N/2+s_3} \pmod 8`$ gives $`(2/u_2)(2/a_X') = (-1)^{N/2+s_3}`$, hence $`(2/u_2) = -1`$.
4. Immediate since $`(2 / \square) = +1 \neq -1`$. $`\blacksquare`$

Formalized in [ProportionalPrefixP10P16.lean](../lean/ConcatConjecture/ProportionalPrefixP10P16.lean) (`proportional_prefix_p11_universal_qr`, `proportional_prefix_qB_ge_three`).

---

### Theorem P12 (Universal Mod-3 & Mod-16 Locks, Exact Quotient / $`W_-`$ / X-Size Locks, Upgraded P8 & Quantitative $`q_B`$ Bounds — Parts (1), (2), (5) Lean 4 Certified)

**Statement.** Every Case B solution satisfies:
1. **Universal Mod-3 lock (no hypothesis on $`k_0 \bmod 3`$, all odd $`e \ge 3`$):** $`3 \nmid X`$, $`k \equiv t_0 \equiv -k_0 \pmod 3`$, $`3 \nmid \tilde{a}_3`$, and **$`\tilde{a} \equiv 2 \pmod 3`$ is 100% impossible**: either $`3 \nmid a_Y' \implies (\tilde{a}, \tilde{a}_3, \tilde{H}) \equiv (1, 1, 0) \pmod 3`$, or $`3 \mid a_Y' \implies 3 \mid \tilde{a}, t_0 \equiv 2 \pmod 3, v_3(a_Y') = v_3(q_B), (\tilde{a}_3, \tilde{H}) \equiv (2, 1) \pmod 3`$.
2. **Mod-16 lock (all odd $`e \ge 5`$):** $`k_0 \equiv t_0 \equiv 15 \pmod{16}`$ if $`4 \mid N`$, and $`\equiv 7 \pmod{16}`$ if $`N \equiv 2 \pmod 4`$.
3. **Exact $`W_-`$ formula and upper bound (all odd $`e \ge 5`$):**

```math
2^{L_2} W_+ = \frac{U + S}{2^{m_3 + s_3 + 1} 5^{(m_3 + v_5)/2}}, \qquad W_- = \frac{U - S}{2^{m_3 + s_3 + 1} 5^{(m_3 + v_5)/2}} < \frac{51}{1000} E \cdot \frac{5^{N/2 - s_3}}{4^{s_3}}.
```

4. **Exact quotient lock (all odd $`e \ge 5`$):**

```math
\frac{u_2}{u_1 (k_Y')^2} = \frac{q_B}{W_+} = \frac{W_-}{t_0 k_0^2} \in \left(\frac{11}{100}\frac{\sqrt{t_0}}{20^{s_3}},\; \frac{12}{100}\frac{\sqrt{t_0}}{20^{s_3}}\right).
```

5. **Sharpened X-size lock:** Setting $`Q := \frac{25 \cdot 10^{s_3} g (k_X' a_X')^2}{2^{N - 3} 10^{v_5}} = \frac{200 R(E + 1) k a}{U + S}`$, we have **$`Q > 1`$ strictly for all odd $`e \ge 3`$** and **$`1 < Q < \frac{1016}{1000}`$ for all odd $`e \ge 5`$**, forcing $`2^{N - 3} 10^{v_5} > \frac{3125}{127} \cdot 10^{s_3} > \frac{123}{5} \cdot 10^{s_3}`$.
6. **Upgraded Theorem P8 & quantitative $`q_B`$ lower bounds:** Replacing $`m_3 - 1`$ by $`M_2 = m_3 + s_3 - 1 + v_2(a)`$ preserves every Bugeaud (2002, Thm 2) inequality verbatim, yielding **$`\log t_0 > 5.21 \times 10^{-4} M_2`$** (with P9; computation-free: $`> 4.88 \times 10^{-4} M_2`$). Moreover, for all odd $`e \ge 5`$:
   - at $`s_3 = 0`$: $`q_B > \frac{11}{100}\sqrt{t_0}`$ ($`> 1.1 \times 10^{14}`$ via P8b);
   - at $`v_5 = 0`$: $`q_B > 9.79 \cdot 10^{(0.9188 + 0.0693\kappa) e}`$ ($`> 9.79 \cdot 10^{(1.0693 + 0.0693\kappa) e}`$ at $`v_5 = s_3 = 0`$);
   - at $`a = 10^e`$ or $`v_2(a) = 0`$: **$`q_B > 10^{0.557455 e}`$** (since $`v_5 \ge 1, a = 10^e \implies m_3 = \frac{3}{2} N - e`$ cancels $`+e`$ in $`M_2`$).

**Proof outline.** (1) Reduce $`\tilde{H} = 2 Y^2 + X^2`$, $`\tilde{a}_3 = 2 Y^2 - X^2`$, $`(t+1)\tilde{H} - \tilde{a}_3 = U\tilde{a} \equiv -\tilde{a} \pmod 3`$ using $`3 \nmid X`$ and $`t \equiv 2 t_0 \pmod 3`$. (2) Follows from $`v_2(5^N + k_0) = e \ge 5`$ and $`k_0 t_0 \equiv 1 \pmod{16}`$. (3)–(5) Follow directly from $`2 t Y^2 = \frac{U+S}{2}\tilde{a}`$, $`(t+2)X^2 = \frac{U-S}{2}\tilde{a}`$, $`U^2 - S^2 = 4(E+1)M k(5^N t_0 + 1)`$, and $`S/U > 9899/10000`$ ($`e \ge 5`$). (6) Combines (3)–(4), $`a < \frac{10102}{10000} E`$, and $`5^N < \frac{5}{7}E(E+1) < E^2`$. $`\blacksquare`$

Parts (1), (2), and (5) ($`Q > 1`$) are formalized in [ProportionalPrefixP10P16.lean](../lean/ConcatConjecture/ProportionalPrefixP10P16.lean) (`proportional_prefix_p12_mod3_lock`, `proportional_prefix_p12_mod16_lock`, `proportional_prefix_p12_x_size_lock`).

---

### Theorem P13 (AM-GM $`v_5 = 0`$ Closures, $`a = 10^e`$ Rigidity & $`\{2,5\}`$-Smooth $`a`$ Collapse — $`a = 10^e`$ Rigidity Lean 4 Certified)

**Statement.**
1. **3-term AM-GM $`v_5 = 0`$ closures (all odd $`e \ge 5`$, zero dependence on P8/P8b/P9):**
   - If $`v_5 = 0`$ and $`s_3 \ge \frac{2 - \log_{10} 5}{6} e - 1.372`$ (safe decimal: $`s_3 \ge 0.216839 e - 1.372`$; for $`e \ge 4{,}001`$: $`- 1.3926`$), then **$`a = 10^e`$** ($`\delta_a = 0`$).
   - If $`a = 10^e`$ and $`v_5 = 0`$, then $`N/2`$ is odd, $`g = 5^{e - N/2} = \square`$, and **$`s_3`$ is even** (for all $`s_3 \ge 0`$).
   - Consequently, across **all Case B (arbitrary $`a`$, all odd $`e \ge 5`$)**, $`v_5 = 0`$ is **100% closed** for:
     - (i) **all odd $`s_3 \ge \frac{2 - \log_{10} 5}{6} e - 1.372`$** (safe: $`0.216839 e - 1.372`$); and
     - (ii) **all $`s_3 \ge 1`$ (even and odd) with $`34 \cdot 10^{2 s_3 + 2} \ge 5^e`$** (safe decimal: $`s_3 \ge 0.349486 e - 1.765`$, sealing 100% of $`s_3 = (e-3)/2`$).
2. **Complete $`a = 10^e`$ rigidity:** Any Case B solution with $`a = 10^e`$ satisfies $`a_X' = a_Y' = 1`$, $`\gcd(q_B, 10E+1) = 1`$, $`g = 1`$ ($`v_5 \ge 1`$) or $`g = 5^{e-N/2} = \square`$ ($`v_5 = 0`$), **$`v_5 \equiv s_3 \pmod 2`$**, $`N/2 + s_3`$ odd, **$`M_2`$ even**, $`L_2`$ odd, **$`q_B \equiv 21 \pmod{40}`$** ($`4 \mid M_2`$) or **$`29 \pmod{40}`$** ($`M_2 \equiv 2 \pmod 4`$), $`q_B \equiv t_0 + 1 \pmod 3`$, $`q_B > 10^{0.557455 e}`$, **$`p \bmod 40 \in \{1, 7, 9, 23\}`$ for every prime $`p \mid t_0`$** (hence $`11^{v_{11}(10^e+1)} \mid k_0`$), $`(-t_0/p) = (-10(10E+1)/p) = +1`$ ($`\forall p \mid q_B`$), $`(q_B/p) = (2 t_0 / p)`$ ($`\forall p \mid 10E+1`$), and elementary exponential lower bounds ($`e \ge 4{,}001`$):
   - $`v_5 \ge 1`$: $`k_0 > 5(5/2)^e`$ ($`\kappa > 0.397940`$, all odd $`e \ge 3`$);
   - $`v_5 = s_3 = 0`$: **$`\log k_0 > 0.4980 e`$** ($`\kappa > 0.2162`$);
   - **globally for all $`a = 10^e`$:** **$`\log k_0 > 0.1190 e`$** ($`\kappa > 0.0516`$, **$`253\times`$ stronger** than Theorem P8's $`4.70 \times 10^{-4} e`$).
3. **$`\{2, 5\}`$-smooth $`a \neq 10^e`$ Legendre pinning ($`e \ge 5`$):** Writing $`a = 2^A 5^B \neq 10^e`$, we have $`q := |B - e| \in [1, e]`$; whenever $`5 \cdot 10^{2 s_3 + 2} > 16 e`$ (already $`s_3 \ge 2`$ at $`e = 4{,}001`$), the reduced fraction $`|A - e| / |B - e|`$ is a continued-fraction convergent of $`\log 5 / \log 2`$.

**Proof outline.** (1) If $`\delta_a \ge 1`$ and $`v_5 = 0`$, then $`5^{\min(e, N/2)} \mid \delta_a`$. For $`N/2 < e`$, 3-term AM-GM eliminates $`k_0`$ from $`r_0/k_0 + \delta_a > \frac{7 \cdot 5^e}{k_0} + 2 \cdot \frac{1}{2}\sqrt{4.949 E k_0} \ge 3(\frac{34643}{4000} 50^e)^{1/3}`$; comparing with Theorem P10(4)'s upper bound $`1 + c u`$ forces $`a = 10^e`$ above the threshold. Mod-3 (Theorem P12(1)) forces $`N/2`$ odd, and Theorem P11(4) forces $`s_3`$ even. For (ii), $`a = 10^e \implies N \le 2 e \implies \frac{35}{C_e} < 2^{-e} + \frac{101}{100}\frac{5^e}{10^{2s_3+2}}`$, contradicting $`34 \cdot 10^{2s_3+2} \ge 5^e`$. (2) Parity and mod-40/QR locks follow directly from Theorems P11–P12; the global $`k_0`$ bound eliminates $`\rho`$ between $`Q > 1`$ ($`\kappa > \frac{\alpha - \log_{10} 5 - \rho}{2-\alpha} + \frac{C_{2,\mathrm{num}}}{(2-\alpha)e}`$) and $`r_0 \ge 7\cdot 5^e`$ ($`\kappa > 2\rho - \log_{10} 2 + C_1/e`$), with $`C_1 + 2 C_{2,\mathrm{num}} = -0.47282 < 0`$ ensuring strict monotonicity in $`e \ge 4{,}001`$. (3) Follows from $`|\frac{\log 5}{\log 2} - \frac{p}{q}| < \frac{102}{100\log 2}\frac{1}{q \cdot 10^{2 s_3 + 2}} < \frac{1}{2 q^2}`$. $`\blacksquare`$

The algebraic/QR rigidity of $`a = 10^e`$ (Part (2), incl. $`v_5 \equiv s_3 \pmod 2`$, $`2 \mid M_2`$, $`q_B \bmod 40 \in \{21, 29\}`$, and $`p \mid t_0 \implies p \bmod 40 \in \{1, 7, 9, 23\}`$) is formalized in [ProportionalPrefixP10P16.lean](../lean/ConcatConjecture/ProportionalPrefixP10P16.lean) (`proportional_prefix_p13_a_eq_ten_pow_rigidity`).

---

### Theorem P14 (Top Boundary $`s_3 = (e - 3)/2`$ Sieve & $`\delta_a = 1`$ High-$`s_3`$ Closure — $`\delta_a = 1`$ Core Lean 4 Certified)

**Statement.** For all odd $`e \ge 5`$:
1. **$`a = 10^e + 1`$ ($`\delta_a = 1`$) global high-$`s_3`$ closure:** Any solution with $`a = 10^e + 1`$ has $`m_3 = 3 v_5`$, $`N = 2 v_5`$, $`k_X' = 1`$, $`k_Y' = a_Y' = k_0 \mid q_B`$, $`g a_X' = t_0`$, $`g \equiv 2 \pmod 3 \implies g \ge 11`$, and **$`s_3 < 0.340329 e - 1.598`$** (closing 100% of $`s_3 \ge 0.3404 e`$).
2. **Top boundary $`s_3 = (e - 3)/2`$ — 31 of 55 pairs closed unconditionally:** Symbolically $`\delta_a + \delta_b \le 10`$ (55 pairs), $`E k_0 / 5^{N - 1} < 1 + (10.95 - \delta_a)/E`$, $`v_5 \ge 1`$, $`N \ge 2 e + 4`$, and $`M_2 > 4.146014 e - 2.427`$. All 9 pairs with $`\delta_a = 1`$ (by (1)), both pairs with $`\delta_a = 8`$ (by $`\gcd(a, b) \in \{2, 3\}`$), 20 further coprimality kills, and $`(\delta_a = 0, v_5 = 0)`$ (by Theorem P13(1)) are eliminated.
3. **Rigid profile & $`e`$-only collapse of the 24 surviving pairs (8 $`\delta_a`$ classes: $`\delta_a \in \{0, 2, 3, 4, 5, 6, 7, 9\}`$):** Every surviving pair satisfies $`a_X' = 1`$, $`v_5 \ge 1`$, $`N/2 + s_3`$ odd, $`u_2 \equiv 5 \pmod 8`$, $`a_Y' \le q_B < 27 \cdot 10^{0.75193 e}`$, $`k_Y' > \frac{1}{2}(5/2)^{e/4}`$ (via Theorem P12(3)'s $`W_-`$ bound), and for $`\delta_a \neq 0`$: $`g > \frac{1}{270} 10^{0.24807 e}`$, $`k_X' > \frac{1}{5} 10^{0.2235 e}`$, and individual-prime lock $`(g/p) = ((\delta_a-1)/p)(-1/p)^{v_5(a)}(2/p)`$ for all $`p \mid t_0`$ (giving $`(g/t_0) = -1 \implies g \neq \square`$ for $`\delta_a \in \{5, 6\}`$). All 24 surviving pairs collapse to the single $`e`$-only 2-adic reciprocal test

```math
m(e) := 5^{-(e + 1)} \bmod 2^{2 e} \in \big((\delta_b - 1) 2^e,\; (9.95 - \delta_a) 2^e + 1\big) \subset (0,\; 10 \cdot 2^e),
```

whose sole hits across all odd $`3 \le e \le 3{,}999`$ are $`e = 3`$ ($`m = 17`$) and $`e = 5`$ ($`m = 313`$). $`\blacksquare`$

The algebraic $`\delta_a = 1`$ rigidity ($`k_X' = 1`$, $`k_Y' = a_Y' = k_0 \mid q_B`$, $`g a_X' = t_0`$, $`g \ge 11`$) is formalized in [ProportionalPrefixP10P16.lean](../lean/ConcatConjecture/ProportionalPrefixP10P16.lean) (`proportional_prefix_p14_delta_a_one`).

---

### Theorem P15 (Exact $`Y_0 = \mathrm{isqrt}(5^N D_0)`$, Pell Collapse & Corrected IFF Characterization — Parts (1)–(3) Lean 4 Certified)

**Statement.** Set $`D_0 := R^2(10E+1)^2 - 2(E+1)^2`$ and $`Y_0 := S / (2^{m_3} 5^{(m_3+v_5)/2})`$. For all odd $`e \ge 3`$:
1. $`Y_0^2 = 5^N D_0 - 2 k_0(E+1)`$ and **$`Y_0 = \mathrm{isqrt}(5^N D_0)`$ exact**.
2. **$`2^{s_3} \parallel Y_0`$** and odd $`\tilde{S} := Y_0 / 2^{s_3} = 2^{L_2} W_+ - W_-`$ satisfies $`\tilde{S} \equiv -5^{N/2+s_3}(10E+1) \pmod{2^{M_2-2s_3}}`$ (in particular **$`\tilde{S} \equiv -5^{N/2+s_3} \pmod 8`$** and **$`\tilde{S} \equiv 3 \pmod 4`$**).
3. **Completed-square & $`s_3 = 0`$ Pell-norm identity:** $`(50 R^2 - 1) D_0 = 2((50 R^2 - 1)E + (5 R^2 - 1))^2 - 81 R^2`$, giving at $`s_3 = 0`$:

```math
(7 Y_0)^2 - 2\big(5^{N/2}(49 E + 4)\big)^2 = -\big(81 \cdot 5^N + 98 k_0(E + 1)\big).
```

4. **Exact IFF characterization:** A Case B candidate tuple lifts to a coprime base-10 solution **if and only if**: (C1) $`Y_0^2 = 5^N D_0 - 2 k_0(E+1)`$ is a square; (C2') $`2^{s_3} \parallel Y_0`$, **$`\tilde{S} \equiv 3 \pmod 4`$**, $`v_2(5^N t_0 + 1) = M_2`$, and $`v_5(a) \ge (m_3 - 3 v_5)/2`$ (equality if $`v_5 \ge 1`$); (C3) $`t_0 q_B \mid ((U+(t+1)S)a)`$, $`\gcd(a, b) = \gcd(a_3, k_0 b) = 1`$; (C4) digit windows hold. *(The sign lock $`\tilde{S} \equiv 3 \pmod 4`$ in (C2') is sharp: choosing the opposite $`2`$-adic root $`\tilde{S} \equiv 1 \pmod 4`$ forces $`2^{m_3 - s_3 - 2} \mid \tilde{a}_3`$, destroying coprimality — explicitly verified on 4 Hensel lifts in Suite 5.)* $`\blacksquare`$

Parts (1)–(3) are formalized in [ProportionalPrefixP10P16.lean](../lean/ConcatConjecture/ProportionalPrefixP10P16.lean) (`proportional_prefix_p15_discriminant_and_pell`).

---

### Theorem P16 ($`H_{40}`$ Subgroup Uniqueness & Complete 50/50 Odd $`1 \le m \le 99`$ Towers for $`a = 10^e`$ — $`\Phi_5`$ Tower Criterion Lean 4 Certified)

**Statement.**
1. **Uniqueness of $`q = 5`$ for general Case B character towers:** $`H_{40} = \{r \bmod 40 : (-10/r) = +1\} = \{1, 7, 9, 11, 13, 19, 23, 37\} \cong \mathbb{Z}/2 \times \mathbb{Z}/4`$ has $`S_1 = \{1, 9, 11, 19\} = \ker(\chi_5)`$ as its unique index-2 (maximal) subgroup containing $`11`$ and disjoint from $`\{7, 23\}`$ (every proper subgroup with this property — $`\{1, 11\}`$ and $`S_1`$ — lies inside $`S_1`$). Thus $`q = 5`$ is the unique odd prime generating cyclotomic character towers for general Case B. Exhaustive base-2 PRP testing across all 135 primes $`m \in [643, 1600]`$ finds **0** new probable primes $`(10^m + 1)/11`$.
2. **$`a = 10^e`$ tower criterion & COMPLETE 50/50 classification of odd $`1 \le m \le 99`$ (`0` unresolved):** By Theorem P13(2) ($`p \mid t_0 \implies p \bmod 40 \in \{1, 7, 9, 23\}`$), any odd $`m`$ whose $`10^m + 1`$ has **no prime factor $`\equiv 7, 23 \pmod{40}`$** seals $`e = m \cdot 5^r`$ ($`\forall r \ge 0`$) for $`a = 10^e`$. Recursive deterministic Lucas certification (43-node tree in Suite 6, zero floats) yields **4 new primitive $`a = 10^e`$ infinite $`5`$-power towers** (15 primitive towers $`\le 99`$, **17 total** including P6's $`m = 293, 641`$):
   - **$`m = 37`$:** $`10^{37} + 1 = 11 \cdot 7253 \cdot 422650073734453 \cdot 296557347313446299`$ ($`\bmod\,40 \in \{11, 13, 13, 19\}`$);
   - **$`m = 49`$:** $`10^{49} + 1 = 11 \cdot 197 \cdot 909091 \cdot p_{40}`$ ($`\bmod\,40 \in \{11, 37, 11, 13\}`$);
   - **$`m = 73`$:** $`10^{73} + 1 = 11 \cdot 293 \cdot 10826684964539959837294043117 \cdot 286578888976194997999922592330908602103011`$ ($`\bmod\,40 \in \{11, 13, 37, 11\}`$, 29-digit $`\times`$ 42-digit deterministic Lucas-certified primes);
   - **$`m = 89`$:** $`10^{89} + 1 = 11 \cdot 179 \cdot 12147237304901893 \cdot p_{70}`$ ($`\bmod\,40 \in \{11, 19, 13, 13\}`$).
   Together with **25** certified disproof witnesses $`\equiv 7, 23 \pmod{40}`$ (incl. new Lucas-certified $`m = 41, 59`$) and **10** multiples of 5, **all 50 of 50** odd $`1 \le m \le 99`$ are completely classified with **zero unresolved cases**. $`\blacksquare`$

The $`a = 10^e`$ $`\Phi_5`$ infinite $`5`$-power tower criterion is formalized in [ProportionalPrefixP10P16.lean](../lean/ConcatConjecture/ProportionalPrefixP10P16.lean) (`proportional_prefix_p16_a_eq_ten_pow_phi5_tower_false`).

---

### Four-Fold Theoretical Barriers to Global 0-Solution Closure (`B-PP1`–`B-PP4`)

Exact zero-float verification in Suites 7–8 of [verify_proportional_prefix_caseB_attack.py](../verify/verify_proportional_prefix_caseB_attack.py) proves why all current unconditional effective methods cannot close Case B globally (nor close $`s_3 = 0`$ or $`v_5 = 0`$ globally):

1. **`B-PP1` (Local, Hilbert, Mod-27, & Quartic Mod-$`p`$ Solvability):** Fixed-place Hilbert symbols of the square-splitting ternary form equal $`+1`$ identically at $`v \in \{\infty, 2, 5\}`$ (at $`v = 2`$, $`c_2 c_3 \equiv 1 \pmod 8`$), while variable-prime Hilbert conditions coincide with the QR locks of P11/P13; mod-27 admits solutions for all 27 triples $`(e, m_3, s_3) \bmod 3`$ (2/3 of $`k \equiv 4 \pmod 9`$ survive) and all 24 surviving top-boundary coprime pairs; and exact local + quartic mod-$`p`$ counts for $`p \in \{17, 73, 101, 137\}`$ remain abundant (uncoupled $`s_3 = 0`$: `448, 22,680, 100,000, 309,808`; fully coupled $`v_5 = s_3 = 0`$: `64, 1,368, 2,000, 3,808` per unified period, minimal period `1,000` at $`p = 101`$).
2. **`B-PP2` (Full-Dimensional Exponent Polytope Interior):** The 9-variable logarithmic polytope has an explicit strictly interior point at $`s_3 = v_5 = v_2(a) = 0, \kappa = 7/20`$ (preserving every equation, quotient lock, X-size lock, and strict positive perturbation), ruling out purely Archimedean/valuation linear-programming contradictions.
3. **`B-PP3` (Exact 1D `abc` / LFL / Pell Blind Spot):** At $`s_3 = v_5 = v_2(a) = 0`$, the interval **$`\kappa \in [\log_{10} 2,\; \log_{10}(5/2)] = [0.301030,\; 0.397940]`$** defeats every 3-term `abc` equation simultaneously (at $`\kappa = 7/20`$: $`q_1 = 0.9668`$, $`q_2 = 0.9650`$, $`q_3 = 0.4900`$, $`q_{\mathrm{PP}} = \frac{134}{187} \approx 0.7166`$, $`q_4 = 0.6504`$, all $`< 1`$) as well as Pell approximation on Theorem P15(3) ($`\mu = 80/67 \approx 1.1940 < 2`$). Penetrating this blind spot effectively requires an **effective 3-dimensional $`p`$-adic Subspace Theorem** (matching Theorem P7).
4. **`B-PP4` (Quantitative 2-Adic LFL Gaps & Frey Conductor Divergence):** Even outside the blind spot, Bugeaud (2002, Thm 2) falls short by **$`1{,}895\times`$** globally (P8), **$`320\times`$** on top-boundary $`\Lambda_t`$, and **$`664\times`$** on top-boundary $`m(e)`$, while Frey–Hellegouarch conductors $`\ge \mathrm{rad}(t_0 q_B) \to \infty`$ diverge unconditionally. $`\blacksquare`$
