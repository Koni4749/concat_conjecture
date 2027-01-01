# Multi-Base Solution Atlas and Base-10 Obstructions

## 1. Overview of the 215-Solution Atlas

Extending the equation

```math
\left(\frac{a_1}{b_1}\right)^2 + \left(\frac{a_2}{b_2}\right)^2 + \left(\frac{a_3}{b_3}\right)^2 = \left(\frac{\mathrm{concat}_\beta(a_1, a_2, a_3)}{\mathrm{concat}_\beta(b_1, b_2, b_3)}\right)^2, \qquad \gcd(a_i, b_i) = 1
```

to arbitrary integer bases $`\beta \ge 2`$ clarifies which obstructions are universal and which are specific to $`\beta = 10`$.

The dataset [multibase_215_solutions.json](../data/multibase_215_solutions.json) (verified in exact rational arithmetic by [verify_multibase_215.py](../verify/verify_multibase_215.py)) contains **215 distinct coprime solutions** spanning **28 explicit bases** (68 seed families), plus 3 additional large-chain bases $`\{386, 475, 1151\}`$ (totaling **31 solved bases**):

| Base $`\beta`$ | Solutions | Base $`\beta`$ | Solutions | Base $`\beta`$ | Solutions | Base $`\beta`$ | Solutions |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 11 | 9 | 2 | 18 | 5 | 54 | 2 |
| 3 | 6 | 11 | 4 | 19 | 1 | 55 | 2 |
| 4 | 9 | 12 | 1 | 22 | 1 | 57 | 1 |
| 5 | 13 | 13 | 13 | 23 | 15 | 59 | 1 |
| 6 | 1 | 14 | 2 | 25 | 1 | 67 | 1 |
| 7 | 39 | 15 | 2 | 31 | 1 | 118 | 1 |
| 8 | 68 | 16 | 10 | 35 | 1 | 219 | 1 |

Key empirical invariants across all 215 solutions:
1. **Consecutive coverage $`2 \le \beta \le 16`$:** Every base in $`\{2, 3, \dots, 16\}`$ **except $`\beta = 10`$** admits coprime solutions. Among all bases $`\beta \le 20`$, only **$`\{10, 17, 20\}`$** remain unsolved.
2. **Global absence of Branch A2:** Zero solutions ($`0 / 215`$) occur in Branch A2 ($`s_3 = 1, s_2 = -1`$) in any base.

---

## 2. General-Base Algebraic Obstructions (Lean 4 Certified)

In [GeneralBaseLaws.lean](../lean/ConcatConjecture/GeneralBaseLaws.lean), eliminating the linear word constraint $`t_1 y_1 + t_2 y_2 + t_3 y_3 = B H`$ against the sphere $`y_1^2 + y_2^2 + y_3^2 = H^2`$ yields the universal conic reduction

```math
u^2 + v^2 = D s^2, \qquad D = t_1^2 + t_2^2 + t_3^2 - B^2, \qquad s = H + y_3 > 0,
```

which forces every prime $`p \equiv 3 \pmod 4`$ to divide $`D`$ to an even power, and in particular rules out $`D = 2^r q`$ with $`q \equiv 3 \pmod 4`$. Applying this to the symmetric A1 family $`b = m(1, 1, c_3)`$, $`e = (1, 1, e_3)`$, $`d = (1, 2, e_3)`$ with $`L_0 \mid B_0`$ proves:

1. **Odd base $`\beta \equiv 1 \pmod 4`$ with even $`c_3`$ (`thm2_odd_base_1mod4_block`):** $`D_{A1} = 2 q`$ with $`q \equiv 3 \pmod 4`$ — no solutions for any $`e_3 \ge 1`$.
2. **Even base $`4 \mid \beta`$ (`thm3_A1_even_base_4dvd_universal_closure`):** Whenever $`4 \mid \beta`$ and every prime factor $`p \equiv 3 \pmod 4`$ divides $`\beta + 1`$ to an even power, the symmetric A1 family with $`L_0 \mid B_0`$ is **empty for all $`e_3 \ge 1`$**.
3. **Infinite power-of-four family (`thm3_cor_pow4_infinite_family`):** Setting $`\beta = 4^r`$ ($`r \ge 1`$), we have $`\beta + 1 = (2^r)^2 + 1^2`$, whose odd prime divisors are all $`\equiv 1 \pmod 4`$. Hence the symmetric A1 family is closed across **every power-of-four base $`\beta = 4, 16, 64, 256, \dots`$**.
4. **DD lower-layer obstruction (`thm4_DD_lower_layer_closure`):** For even bases with $`v_2(c_3) \le v_2(\beta) e_3 - 3`$, the symmetric DD family has no solution.

---

## 3. Diagnostic Case Studies: Bases 15, 16, 17, 18, and 20

| Base | Factorization | Status & Family | Structural Lesson |
|---|---|---|---|
| **15** | $`3 \cdot 5`$ | **Solved (2)** — $`a = (1, 456, 2041)`$, $`b = k(1, 35, 300)`$, $`k \in \{1, 5\}`$ (A1) | Odd composite base avoids even 2-adic constraints. |
| **16** | $`2^4 = 4^2`$ | **Solved (10)** — $`a = (43, 640, 2197)`$, $`b = k(6, 7, 32)`$, $`k \in \{9,11,17,19,21,23,27,29,31,33\}`$ (A1) | Confirms `GeneralBaseLaws`: symmetric $`c_1 = c_2`$ is closed, so solutions escape via **asymmetric** $`(c_1, c_2) = (6, 7)`$. |
| **18** | $`2 \cdot 3^2`$ | **Solved (5)** — $`a = (134, 12, 86143)`$, $`b = k(5, 1, 180)`$, $`k \in \{5,7,11,13,17\}`$ (**DD, $`L \nmid B`$**, $`B/L = 14747/5`$) | Crucial control for $`\beta \equiv 2 \pmod 4`$: because $`5 \nmid 18`$ and $`18 - 1 = 17`$ has no $`p^2`$ ($`p \equiv 3 \pmod 4`$), the split prime $`5`$ breaks through via $`L \nmid B`$. |
| **17** | prime ($`17 \equiv 1 \bmod 16`$) | **0 solutions** across **$`5.27 \times 10^{11}`$ (`526.53B`)** lattice points (`983` slices) | Because $`17^m \equiv 1 \pmod{16}`$ for all $`m`$, $`\mathrm{diff} \equiv -2(c_1 c_2 + c_2 c_3 + c_3 c_1) \pmod{16}`$ is frozen across all shifts — blocking **39.5%** of all 2-adically valid triples globally (incl. 100% of symmetric $`c = (1, 1, \text{even})`$), while primality removes small-factor divisor pools. |
| **20** | $`2^2 \cdot 5`$ | **0 solutions** across **$`2.49 \times 10^{11}`$ (`249.49B`)** lattice points (`1,179` slices) | Combines $`4 \mid \beta`$ (blocking symmetric A1) with $`5 \mid \beta`$ (capturing the split prime $`5`$), leaving only sparse high-complexity channels. |

### 3.1 Large-Scale Exact-Integer Hunts for Bases 17 and 20 (`776.01B` Combined)

To test sparsity in the only two unsolved bases $`\le 20`$ besides $`\beta = 10`$, the prior local runs (`35.92B` for base 17; `35.01B` for base 20) were extended with zero overlap using the standalone, zero-dependency, zero-float C++20 2-genus conic hunter [tools/concat_hunt.cpp](../tools/concat_hunt.cpp) (full round-by-round log summary in [multibase_17_20_hunt.txt](../data/certificates/multibase_17_20_hunt.txt)):

| Base | Prior Local | Standalone VM Continuation | Grand Total (Zero Overlap) | Coverage Reached | Skipped Factorizations | Hits |
|---:|---:|---:|---:|---|---|---:|
| **17** | `35,918,305,070` (`327` slices) | **R0–R6 complete** (`656/656` slices): `490,607,857,325` | **`526,526,162,395` (`526.53B`)** | $`L \le 95{,}000`$; $`L \mid B`$ $`c_1, c_2 \le 106`$ (asym $`\le 164`$); non-$`L \mid B`$ $`\le 72`$ (deep $`e_3 \le 9`$); $`c_1/c_2 = 17`$ $`e_3 \le 12`$; `deepq` $`q \le 750`$ | `20 / 766,340` (`0.0026%`, high-$`e_3`$ Pollard-Rho budget) | **0** |
| **20** | `35,011,652,583` (`588` slices) | **R1–R4 complete** (`591/591` slices): `214,476,977,959` | **`249,488,630,542` (`249.49B`)** | $`L \le 135{,}000`$; $`L \mid B`$ $`c_1, c_2 \le 90`$; $`e_3 \le 12`$; non-$`L \mid B`$ $`\le 36`$ (deep $`e_3 \le 11`$); `deepq` $`q \le 800`$ | `350 / 1,167,758` (`0.0300%`, **100%** inside $`e_3 \in \{9..12\}`$; **`0` skips** elsewhere) | **0** |
| **Total** | `70,929,957,653` | `705,084,835,284` | **`776,014,792,937` (`776.01B`)** | Bounded 2-genus conic boxes (`0` duplicates, `0` slice jumps) | Disclosed above (`0` floats) | **0** |

---

## 4. Five Simultaneous Obstructions Unique to Base 10 ($`2 \le \beta \le 49`$)

Base $`\beta = 10`$ is the **unique integer base in $`2 \le \beta \le 49`$** satisfying all five structural constraints simultaneously:

| Obstruction | Condition on $`\beta`$ | Contrast with Solved Bases |
|---|---|---|
| **(A) Even dyadic laws** | $`2 \mid \beta`$ | Absent in all 16 solved odd bases. |
| **(B) Composite two-prime pincer** | $`\omega(\beta) \ge 2`$ | Absent in prime-power bases (e.g., $`\beta = 8 = 2^3`$ with 68 solutions). |
| **(C) $`v_2 = v_p = 1`$ mod-3 conflict** | $`\beta \equiv 2 \pmod 4`$ and odd $`p \mid \beta`$ | Fails for $`\beta = 8`$ ($`v_2 = 3`$), $`\beta = 12`$ ($`v_2 = 2`$), and $`\beta = 20`$ ($`v_2 = 2`$). |
| **(D) Internal capture of the split prime $`5`$** | $`5 \mid \beta`$ and $`\beta < 25^{v_5(\beta)}`$ | Even composite solved bases ($`\{6, 12, 14, 18, 22, 54, 118\}`$) use only inert odd primes ($`\{3, 7, 11, 59\}`$); in base 18, free $`p = 5`$ produces the $`L \nmid B`$ DD family. |
| **(E) Squared inert-prime mod-$`(\beta-1)`$ obstruction** | $`\exists\, p \equiv 3 \pmod 4,\; p^2 \mid (\beta - 1)`$ | Absent in every $`\beta \in \{2..18\} \setminus \{10\}`$ and in $`\beta = 20`$ ($`19`$ is squarefree); $`10 - 1 = 3^2`$ is the smallest occurrence. |
