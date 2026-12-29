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

### Theorem P7 (Unconditional Global Finiteness — Supersedes Conditional `Theorem E-PP`)

**Statement.** There are at most **finitely many** coprime base-10 proportional-prefix solutions across all digit lengths $`d, e, n_3, m_3 \ge 1`$. *(100% unconditional via Ridout 1958 and Schlickewei 1977; supersedes the conditional Vojta-based `Theorem E-PP` in [CONDITIONAL_BOUNDS.md](CONDITIONAL_BOUNDS.md).)*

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
