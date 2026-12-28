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

## Theorem P3 (Base-10 Structural Collapse and Closure of All Even $`e \ge 2 \to \infty`$)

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

---

## Theorem P4 (Exact Zero-Float Closure of All $`1 \le e \le 20`$)

**Statement.** No coprime base-10 solution satisfies $`a_1 / b_1 = a_2 / b_2`$ with $`b_1 = b_2 < 10^{20}`$ (i.e., $`1 \le e \le 20`$, arbitrary $`a_1, a_3, b_3 \ge 1`$).

**Verification.** Even $`e \in \{2, 4, \dots, 20\}`$ and $`e = 1`$ are closed by Theorem P3. For the 9 odd values $`e \in \{3, 5, 7, 9, 11, 13, 15, 17, 19\}`$, [verify_proportional_prefix.py](../verify/verify_proportional_prefix.py) certifies the complete prime factorizations of $`10^e + 1`$ (including a complete Lucas primality certificate with base $`a = 22`$ for the 19-digit prime $`p_{19} = 909090909090909091 = (10^{19}+1)/11`$, using $`p_{19} - 1 = 2 \cdot 3^4 \cdot 5 \cdot 7 \cdot 13 \cdot 19 \cdot 37 \cdot 52579 \cdot 333667`$) and exhausts all divisors $`k = 2^{v_2} 5^{v_5} k_0`$ ($`k_0 \mid 10^e + 1`$) within the exact rational inequalities of Theorem P3. Zero pairs $`(m_3, k)`$ survive (`< 0.1s`, zero floats). $`\blacksquare`$

---

## Corollary (Exact $`b`$-Elimination Discriminant Identity `(PP)`)

For any surviving odd-$`e \ge 21`$ base-10 proportional-prefix solution with $`U := (10^{e+1} + 1)10^{m_3 + s_3}`$, $`E := 10^e`$, $`M := 10^{m_3}`$, $`R := 10^{s_3}`$, $`u := 2^{v_2(k)} 5^{v_5(k)}`$, and $`k = u k_0`$ ($`k_0 t_0 = E + 1`$, $`\gcd(k_0 t_0, 10) = 1`$), eliminating $`a_3 = (t + 1)H - U a`$ in $`H^2 - a_3^2 = 2 k^2 a^2`$ yields

```math
t(t + 2) H^2 - 2(t + 1) U a H + (U^2 + 2 k^2) a^2 = 0.
```

Hence $`S^2 := U^2 - 2 t(t + 2) k^2 \in \mathbb{Z}_{>0}^2`$, independent of $`b`$. Setting $`y := S / M \in \mathbb{Z}[1/10]`$ gives the system **(PP)**:

```math
k_0 t_0 = E + 1, \qquad y^2 = R^2(10E + 1)^2 - 2(E + 1)^2 - 4\frac{u}{M}(E + 1)k_0,
```

with $`a_3 / a = ((t + 1)S + U) / (t(t + 2))`$ (the opposite sign yields $`U - (t+1)S < 0`$ since $`S = (1 - o(1))U`$ and $`t \ge 1`$). Verified identically in [verify_conditional_bounds.py](../verify/verify_conditional_bounds.py). $`\blacksquare`$
