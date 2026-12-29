# Explicit Effective Exponential Bound for One-Digit Prefixes ($`1 \le b_1, b_2 \le 9`$)

## 1. Setup

Consider any coprime base-10 solution $`(a_1, a_2, a_3, b_1, b_2, b_3)`$ with one-digit prefix denominators $`i := b_1 \in \{1..9\}`$, $`j := b_2 \in \{1..9\}`$, and tail denominator length $`m := e_3 = \mathrm{digits}_{10}(b_3) \ge 6`$. All cases with $`d_3 \ge e_3`$ (Branches A2, DD, and A1 $`g = 0`$) are empty, so every candidate lies in Branch A1 with $`d_3 \in \{1, 2, 3\}`$, $`g = m - d_3 \ge 3`$, and $`k := d_2 + d_3 - m - 1 \ge 1`$.

Write $`M = 10 i + j`$, $`T = 10^m`$, $`h = b_3 \in [10^{m-1}, 10^m)`$, $`B = M T + h = h s`$, $`s = t + 1`$, $`t = M T / h`$, $`z = a_3`$, $`R = 10^{d_3}`$, $`U = j R`$, $`F = B - U`$, $`P = 10^{m + 1 + k}`$, $`L = \mathrm{lcm}(i, j, h)`$, $`I_{\mathrm{ex}} = \gcd(s, \mathrm{odd}_{2,5}(L / \gcd(L, j h))) \in \{1, 3, 7, 9\}`$, and $`X = I_{\mathrm{ex}} R (j H - h a_2) > 0`$.

The $`2`$-adic and $`5`$-adic signs $`\sigma_2, \sigma_5 \in \{\pm 1\}`$ satisfy

```math
X = I_{\mathrm{ex}}(h - \sigma_5 F) z + 5^{e_5} u = I_{\mathrm{ex}}(h - \sigma_2 F) z + 2^{e_2} v \qquad (u, v \in \mathbb{Z}),
```

with $`e_p = \min(v_p(F) + \Lambda_p,\; v_p(h) + m + 1 + k)`$. Same-sign solutions ($`\sigma_2 = \sigma_5`$) require $`k \le 4`$. In the mixed-sign case ($`\sigma_2 = -\sigma_5`$), exact filtration leaves 492 stabilized $`(i, j, t, \sigma_5, d_3)`$ tuples for $`m \ge 14`$, and elementary bounds yield $`10^k < 2{,}090 \cdot 4^m`$ for all $`m \ge 6`$ (with $`10^k < 20{,}893 \cdot 4^m / u_{\mathrm{odd}}`$ for $`m \ge 121, k \ge 7`$).

---

## 2. Main Theorem (Explicit Improvement Below $`4^m`$)

**Theorem.** Every coprime base-10 solution with $`1 \le b_1, b_2 \le 9`$ and $`m = e_3 \ge 6`$ (both same-sign and mixed-sign) satisfies the explicit effective bound

```math
10^k < 10^9 \cdot (4 - 1.3 \times 10^{-4})^m = 10^9 \cdot (3.99987)^m.
```

Moreover:
- for all $`m \ge 400{,}000`$, $`10^k < 20{,}893 \cdot (3.99987)^m`$;
- for the minimal singleton pair $`(b_1, b_2) = (7, 5)`$, $`10^k < 3 \cdot (3.99987)^m`$ for all $`m \ge 6`$ (and $`< 0.20 \cdot (3.99987)^m`$ for $`m \ge 160{,}000`$).

---

## 3. Proof via Bugeaud–Laurent (1996, Théorème 4)

Same-sign solutions satisfy $`k \le 4`$, and mixed-sign solutions with $`k \le 6`$ satisfy $`10^k \le 10^6 < 10^9 \cdot (3.99987)^6`$. For mixed-sign solutions with $`k \ge 7`$ and $`6 \le m < m_0 := 400{,}000`$, the elementary bound $`10^k < 2{,}090 \cdot 4^m`$ gives

```math
10^k < 2{,}090 \left(\frac{4}{3.99987}\right)^{400{,}000} (3.99987)^m < 9.25 \times 10^8 \cdot (3.99987)^m < 10^9 \cdot (3.99987)^m.
```

Assume now $`m \ge m_0 = 400{,}000`$ and $`k \ge 7`$ on any of the 492 stabilized mixed-sign tuples. Exact enumeration across all 492 tuples verifies the uniform bounds:
- $`-9 \le \Delta_2 := v_2(h) - v_2(F) - m \le 1`$,
- $`-7 \le c_5 := e_5 - 2 m \le 3`$,
- $`e_2 - (1 + v_2(h)) \ge m - 15 \ge 3`$,
- $`A_{\mathrm{num}} := I_{\mathrm{ex}}\, \mathrm{odd}_2(j)\, 5^{d_3} z \le M_{\mathrm{num}} := 374{,}625 < 5^8`$ ($`\log M_{\mathrm{num}} = 12.83368\dots`$),
- $`u_{\mathrm{odd}} < 0.0021 \cdot 4^m < 4^m`$, and $`10^k < 20{,}893 \cdot 4^m / u_{\mathrm{odd}}`$.

### Step 1: 2-adic linear form in two logarithms
Eliminating $`X`$ between the 2-adic and 5-adic representations yields

```math
5^{e_5} u + 2 \sigma_5 I_{\mathrm{ex}} U z = 2 \sigma_5 I_{\mathrm{ex}} h s z + 2^{e_2} v.
```

Since $`e_2 > 1 + v_2(h) > 1 + v_2(F) = 1 + v_2(U)`$, the unique minimum 2-adic valuation forces $`v_2(u) = 1 + v_2(F)`$, so $`u = 2^{1 + v_2(F)} u_{\mathrm{odd}}`$ with $`u_{\mathrm{odd}} \in \mathbb{Z}_{>0}`$ odd. Dividing by $`2^{1 + v_2(F)} u_{\mathrm{odd}}`$ gives

```math
v_2(\Lambda) = v_2(5^{e_5} - \alpha_2) = v_2(h) - v_2(F) = m + \Delta_2 \ge m - 9,
```

where $`\alpha_1 := 5`$, $`\alpha_2 := -\sigma_5 A_{\mathrm{num}} / u_{\mathrm{odd}} \in \mathbb{Q}^\times`$, $`b_1 := e_5 \in [2m - 7, 2m + 3]`$, and $`b_2 := 1`$. Over $`K_v = \mathbb{Q}_2`$ ($`D = e = f = 1`$), both $`\alpha_1, \alpha_2 \in 1 + 4\mathbb{Z}_2`$ (since $`5 \equiv 1 \pmod 4`$ and $`\alpha_2 \equiv 5^{e_5} \equiv 1 \pmod 4`$), so the Bugeaud–Laurent parameter $`g`$ equals $`1`$.

### Step 2: Multiplicative independence
Suppose $`\alpha_1`$ and $`\alpha_2`$ are multiplicatively dependent, so $`\alpha_2 = \pm 5^q`$ for some $`q \in \mathbb{Z}`$. Since $`v_2(5^{e_5} - \alpha_2) \ge m - 9 \ge 2`$, we have $`\alpha_2 \equiv 5^{e_5} \equiv 1 \pmod 4`$, forcing $`\alpha_2 = 5^q`$. From $`5^q = A_{\mathrm{num}} / u_{\mathrm{odd}} < 5^8`$ and $`5^{-q} \le u_{\mathrm{odd}} < 4^m < 5^m`$, we obtain $`-m < q \le 7`$, hence $`0 < 2m - 14 \le e_5 - q \le 3m + 2`$. By Lifting the Exponent at $`p = 2`$,

```math
v_2(5^{e_5} - 5^q) = 2 + v_2(e_5 - q) \le 2 + \lfloor \log_2(3m + 2) \rfloor < m - 9
```

for every $`m \ge 18`$, a contradiction.

### Step 3: Applying Bugeaud–Laurent (1996, Théorème 4, p. 316)
Set $`\log A_1 := \log 5 > \log 2`$ and $`\log A_2 := \max(\log u_{\mathrm{odd}}, \log 374{,}625) \ge \max(h(\alpha_2), \log 2)`$, with height-weighted parameter

```math
b' := \frac{e_5}{\log A_2} + \frac{1}{\log 5}.
```

Applying Théorème 4 of Bugeaud–Laurent (1996) at $`p = 2`$, $`g = 1`$, $`D = 1`$ with parameter pair $`(\mu, \nu) = (15, 10)`$ ($`c(15, 10) = 18`$) gives unconditionally

```math
m - 9 \le v_2(\Lambda) \le \frac{36 \log 5}{(\log 2)^4} \cdot (\log A_2) \cdot \left(\max\!\left\{\log b' + \log\log 2 + 0.4,\; 15 \log 2,\; 10\right\}\right)^2,
```

where $`K_{18} := \frac{36 \log 5}{(\log 2)^4} = 251.000672\dots`$.

Set $`\theta_0 := 3.251 \times 10^{-5}`$ and suppose for contradiction that $`\theta := (\log A_2) / m \le \theta_0`$. Since $`m \ge m_0 = 400{,}000`$,

```math
b' \ge \frac{2 - 7/m_0}{\theta_0} + \frac{1}{\log 5} > 61{,}519 \implies \log b' + \log\log 2 + 0.4 > 11.06 > 15 \log 2 \approx 10.397 > 10.
```

On $`(0, \theta_0]`$, the map $`\theta \mapsto \theta \big(\log((2 + 3/m_0)/\theta + 1/\log 5) + \log\log 2 + 0.4\big)^2`$ is strictly increasing (its derivative is $`L(L - \frac{2c}{c + d\theta}) > L(L - 2) > 0`$ since $`L > 11`$). Evaluating at $`\theta = \theta_0`$ yields

```math
0.9999775 = 1 - \frac{9}{m_0} \le \frac{v_2(\Lambda)}{m} \le K_{18}\, \theta_0 \left(\log\!\left(\frac{2 + 3/m_0}{\theta_0} + \frac{1}{\log 5}\right) + \log\log 2 + 0.4\right)^2 = 0.99827475\dots,
```

a contradiction.

### Step 4: Conclusion
Therefore $`\log A_2 > \theta_0 m \ge 400{,}000\, \theta_0 = 13.004 > 12.8337 > \log 374{,}625`$, which forces $`\log u_{\mathrm{odd}} = \log A_2 > 3.251 \times 10^{-5} m`$, i.e., $`u_{\mathrm{odd}} > e^{3.251 \times 10^{-5} m}`$. Since $`4 e^{-3.251 \times 10^{-5}} = 3.99986996\dots < 3.99987`$, substituting into $`10^k < 20{,}893 \cdot 4^m / u_{\mathrm{odd}}`$ gives

```math
10^k < 20{,}893 \cdot (3.99987)^m \qquad (\forall\, m \ge 400{,}000),
```

and hence $`10^k < 10^9 \cdot (3.99987)^m`$ for all $`m \ge 6`$. For $`(7, 5)`$ specifically, $`\Delta_2 = -6`$, $`c_5 = 1`$, $`A_{\mathrm{num}} = 175`$, $`\log 175 = 5.1648 < 160{,}000\, \theta_0 = 5.2016`$, and $`0.01122 \cdot (4 / 3.99987)^{160{,}000} = 2.034 < 3`$, yielding $`10^k < 3 \cdot (3.99987)^m`$ for all $`m \ge 6`$. $`\blacksquare`$
