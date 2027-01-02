# Branch A2 $`b_1 = 1, m_3 = 4`$ Tier D: Mod-27 3-Adic Theorem, Barriers, and Complete Closure

> **2027-01-02 update — 100% CLOSED (`0` solutions):** Using **Theorem A2-15** + `ExactAllP` (`flags=2`, audited across `154,332` valid killed states with `0` false kills), all `1,185 / 1,185` Tier D pairs completed on 8 CPU cores in **`24,979.89s` (`6.94h`, zero floats)**, reducing actual work from the `14.16T` baseline estimate to **`3,197,152,521,929` (`3.20T`) effective tuples** (`4.43×` vs. baseline estimate, `10.70×` vs. raw `34.22T`). The sole raw survivor `(b₃=8381, c₂=8381, a₁=4, q=674714627, a₃=11739, r ≡ 22 mod 60)` — which bypassed the engine's `ord_q(10) ≤ 100,000` dlog cap (`ord_q(10) = 337,357,313`) and period-`10080` chain (`5² ∣ ord`) — is unconditionally eliminated across **all `600/600` residue classes** of $`r = m_2 + 4 \pmod{600}`$ by 10 primes dividing $`10^{600} - 1`$ (`{7, 11, 31, 37, 61, 101, 151, 211, 601, 4201}`). Combined with Part 1 + Tiers A–C and $`b_1 = 2`$, **100% of Base-10 Branch A2 for $`m_3 \le 4`$ ($`\forall m_2 \ge 2 \to \infty`$) is closed with `0` solutions** (`m₃ = 4`: `7,291 / 7,291` pairs, **`3.27T` tuples**, [a2_b1_1_m3_4_tierD_complete.txt](../data/certificates/a2_b1_1_m3_4_tierD_complete.txt)).

*Original pre-execution analysis (2026-12-28):* Branch A2 at $`m_3 = 4`$ had been closed for all $`4 \mid b_3`$ (and for all $`c_{2,\mathrm{odd}} = 1`$, covering `5,791 / 6,976` pairs = `83.01%` at $`b_1 = 1`$ plus 100% of $`b_1 = 2`$). The sole remaining open slice was **Tier D** (`1,185` pairs = `16.99%`, `~14.16T` baseline-estimated effective tuples), all with $`4 \nmid b_3`$ ($`a = v_2(b_3) \in \{0, 1\}`$) and a large shared prime $`p \equiv 1 \pmod 4 \mid \gcd(b_2, b_3)`$. Within Tier D, **62.4%** (`8.83T` tuples) lay in $`a = 0,\; b_3 \equiv 2 \pmod 3`$, where `3 ∤ q₀`, `NormMod9`, and `P(1) mod 9` all gave **0% kill**.

This document summarizes the unconditional **Theorem A2-15** (verified across all `648` residue triples and `381,753` mod-81 lifts with zero false kills in [verify_proportional_prefix_p5_p9.py](../verify/verify_proportional_prefix_p5_p9.py), Suite 5) and proves the local/multiplicative barriers explaining why a $`100\times`$ local elimination is impossible while `~15×–20×` combined algorithmic acceleration is immediately available.

---

## 1. Setup

On Tier D ($`b_1 = 1, m_3 = 4, m_2 \ge 12, a \in \{0, 1\}`$), we have $`f = v_2(b_2) = 0`$, $`F = v_5(b_2) = 0`$, $`J = v_5(b_3) \in \{0, 1\}`$, $`b_2 = c_2 b_2^*`$, $`b_3 = 2^a 5^J c_2 D_3`$ ($`\gcd(c_2, 30) = 1`$, so $`3 \nmid c_2`$), $`a_1 \in \{4, 8\}`$ ($`a = 0`$) or $`\{2, 4, 6, 8\}`$ ($`a = 1`$), $`E := 10^{m_2+4}`$, $`b_2^* q = E + b_3`$, $`U := 10^4 c_2`$, $`S_0 := 10^5 c_2`$, $`T := q + U`$, $`D := S_0^2 - T^2`$, $`K_{13} := a_1^2 b_3^2 + a_3^2`$, and the discriminant square condition

```math
P(E) := \underbrace{q^2 b_3^2 (a_1 E + a_3)^2}_{A} + \underbrace{(S_0^2 - T^2)(a_1^2 b_3^2 + a_3^2)(E + b_3)^2}_{B} = (q Z_2)^2 \in \mathbb{Z}_{>0}^2.
```

Write $`r := m_2 \bmod 3 \in \{0, 1, 2\}`$ and $`r' := (r + 1) \bmod 3`$, so $`E \equiv 1 + 9 r' \pmod{27}`$.

---

## 2. Theorem A2-15 (Mod-27 3-Adic Elimination Theorem for $`b_3 \equiv 2 \pmod 3`$)

Across all `648` triples $`(b_3 \bmod 27, c_2 \bmod 27, a_1)`$ with $`b_3 \equiv 2 \pmod 3`$, $`3 \nmid c_2`$, $`a_1 \in \{2, 4, 6, 8\}`$, and all `729` pairs $`(q \bmod 27, a_3 \bmod 27)`$ × `3` classes $`r = m_2 \bmod 3`$ (`2,187` states):

| Sub-Regime ($`b_3 \equiv 2 \pmod 3`$) | $`a_1`$ | $`9 \mid q`$ Kill | Post-$`9 \nmid q`$ Full Kill | Total Full Kill | Pinned Pairs ($`m_2 \bmod 3`$) | Total Stage-1 Bit Cut | Post-$`9 \nmid q`$ Bit Cut |
|---|---|---:|---:|---:|---:|---:|---:|
| $`b_3 \equiv 2, 5 \pmod 9`$ | $`\{2, 4, 8\}`$ | `81/729` (11.11%) | **`117/648` (`13/72` = 18.06%)** | **`198/729` (`22/81` = 27.16%)** | `33/729` (4.53%) | **`657/2187` (`73/243` = 30.04%)** | **`414/1944` (`23/108` = 21.30%)** |
| $`b_3 \equiv 2, 5 \pmod 9`$ | $`\{6\}`$ | `81/729` (11.11%) | **`33/648` (`11/216` = 5.09%)** | **`114/729` (`38/243` = 15.64%)** | `0/729` (0.00%) | `342/2187` (15.64%) | `99/1944` (5.09%) |
| $`b_3 \equiv 8 \pmod 9`$ ($`v_3 \le 5`$) | $`\{2, 4, 8\}`$ | — | `0%` | `0%` | **`75/729` (10.29%)** | **`120/2187` (5.49%)** | `120/2187` (5.49%) |
| $`b_3 \equiv 8 \pmod 9`$ ($`v_3 \le 5`$) | $`\{6\}`$ | — | `0%` | `0%` | `27/729` (3.70%) | `54/2187` (2.47%) | `54/2187` (2.47%) |
| $`b_3 \equiv 8 \pmod 9`$ ($`v_3 \le 8`$) | $`\{2, 4, 8\}`$ | — | `0%` | `0%` | **`78/729` (10.70%)** | **`126/2187` (5.76%)** | `126/2187` (5.76%) |
| $`b_3 \equiv 8 \pmod 9`$ ($`v_3 \le 8`$) | $`\{6\}`$ | — | `0%` | `0%` | `34/729` (4.66%) | `68/2187` (3.11%) | `68/2187` (3.11%) |

**Key mod-27 cancellation identity ($`b_3 \equiv 2, 5 \pmod 9`$, $`a_1 \in \{2, 4, 8\}`$).** Put $`1 + b_3 = 3w`$ ($`3 \nmid w`$). When $`q \equiv 2 c_2 \pmod 3`$ and $`a_1 + a_3 = 3u`$ ($`3 \nmid u`$), both $`A/9 \equiv 1`$ and $`B/9 \equiv 2 \pmod 3`$ cancel, leaving

```math
\frac{P(E)}{9} \equiv \underbrace{\big(q^2 b_3^2 u^2 + D K_{13} w^2\big)}_{C_0 \equiv 0 \pmod 3} + 3 r'(w - u a_1) \pmod 9.
```

- When **$`u a_1 \equiv w \pmod 3`$**, the $`r'`$-term ($`m_2 \bmod 3`$) **cancels identically**, making $`P(E)/9 \pmod 9`$ independent of $`m_2`$ and yielding **$`v_3(P(E)) = 3`$ (odd)** on two of every three lifts of $`a_3 \bmod 9`$ to $`\bmod 27`$ (**`+18/729 = +2/81` full kills** across all $`m_2`$).
- When $`u a_1 \equiv -w \pmod 3`$, varying $`r' \in \{0, 1, 2\}`$ hits $`\{0, 3, 6\} \pmod 9`$ once each, **uniquely pinning $`m_2 \bmod 3`$** (`27/729` pairs).

For $`a_1 = 6`$, $`6E \equiv 6 \pmod{27}`$ is independent of $`m_2 \bmod 3`$; `3 ∥ q, a₃ ≡ 3 mod 9` gives $`v_3(P(E)) = 5`$ (odd, `18/729`), and `3 ∤ q, a₃ ≡ 21 mod 27` adds `15/729`. For $`b_3 \equiv 8 \pmod 9`$, the unique class $`r^*`$ with $`27 \mid (E + b_3)`$ always admits 3-adic square lifts (0% full kill), while the two classes $`r \neq r^*`$ ($`v_3(E+b_3) = 2`$) yield the $`m_2 \bmod 3`$ pinnings above (still fully determined by mod 27 even through $`v_3 \le 8`$).

---

## 3. Local, Algebraic, and Multiplicative Barriers (B-T1 to B-T4)

1. **B-T1 ($`2`$-adic Hensel barrier):** For $`a = 0, a_1 \in \{4, 8\}`$ (with $`q c_2 \equiv 3 \pmod 4`$) and $`a = 1, a_1 \in \{4, 8\}`$ (with $`c_2(q/2) \equiv 7, 3 \pmod 8`$), $`P(0)/2^{v_2(P(0))} \equiv 1 \pmod 8`$ and $`v_2(P(E) - P(0)) \ge v_2(P(0)) + 10`$, so $`P(E)`$ is identically a $`2`$-adic square (**0% additional kill**).
2. **B-T2 ($`5`$-adic Hensel barrier, all $`J \in \{0, 1\}`$):** Since $`v_5(b_3) = v_5(q) = J \in \{0, 1\}`$, $`v_5(P(0)) = 6J`$ and $`P(0)/5^{6J} \equiv (2(q/5^J) a_1 (b_3/5^J)^2)^2 \pmod 5`$ with $`v_5(P(E) - P(0)) \ge 16 > 6J + 1`$, forcing $`P(E) \in 5^{6J}(\mathbb{Z}_5^\times)^2`$ identically (**0% kill**; verified on all `1,024` mod-5 tuples at $`J = 1`$).
3. **B-T3 ($`\mathbb{Z}[i]`$ and conic-bundle barrier):** For shared $`p \equiv 1 \pmod 4 \mid c_2`$, $`p \nmid (y_1^2 + y_2^2)`$ (blocking Gaussian descent), and the discriminant $`\mathrm{Disc}_E(P)/4 = -q^2 b_3^2 (S_0^2 - T^2) K_{13} (a_1 b_3 - a_3)^2`$ defines a smooth conic locally solvable at $`\mathbb{R}, \mathbb{Q}_2, \mathbb{Q}_5`$, and every $`p \mid c_2`$ (where $`K_{13} \equiv a_3^2`$, $`S_0^2 - T^2 \equiv -q^2`$, so $`P(E) \equiv -(q a_3 E)^2 \pmod p`$ is a nonzero square since $`-1 \in \square_p`$).
4. **B-T4 (8-bucket `ExactAllP` benchmark & prime-$`q_0`$ floor):** Sampled across `2,500` spaced $`q`$-values per bucket, full CRT-compatible multiplicative prime-power filtering (`ExactAllP`) vs. the 22-prime `QF_PRIMES` baseline in `cover_sieve_b11_m34.c` achieves:

| Bucket | Representative $`(b_3, c_2, D_3, a_1)`$ | `QF22` Pass | `ExactAllP` Pass | $`q`$-Cut | Prime-$`q_0`$ Floor | Stage-1 120-Bit Shrink |
|---|---|---:|---:|---:|---:|---:|
| `a=0, b₃ ≡ 1 (mod 3)` | `(9973, 9973, 1, 4)` | `656` | `178` | **`3.69×`** | **`51.7%`** | `102.4 → 29.1` (**`3.52×`**) |
| `a=0, b₃ ≡ 2,5 (mod 9)` | `(9941, 9941, 1, 4)` | `1,581` | `365` | **`4.33×`** | **`43.0%`** | `98.0 → 30.2` (**`3.25×`**) |
| `a=0, b₃ ≡ 8 (mod 9)` | `(9857, 9857, 1, 4)` | `1,751` | `428` | **`4.09×`** | **`34.3%`** | `93.0 → 28.8` (**`3.23×`**) |
| `a=0, b₃ ≡ 0 (mod 3)` | `(9939, 3313, 3, 4)` | `1,403` | `443` | **`3.17×`** | **`61.6%`** | `105.5 → 46.0` (**`2.30×`**) |
| `a=1, b₃ ≡ 1 (mod 3)` | `(9986, 4993, 1, 2)` | `1,442` | `389` | **`3.71×`** | **`45.0%`** | `103.6 → 30.3` (**`3.43×`**) |
| `a=1, b₃ ≡ 2,5 (mod 9)` | `(9946, 4973, 1, 2)` | `689` | `177` | **`3.89×`** | **`51.4%`** | `97.6 → 29.0` (**`3.37×`**) |
| `a=1, b₃ ≡ 8 (mod 9)` | `(9938, 4969, 1, 2)` | `1,466` | `400` | **`3.67×`** | **`48.0%`** | `104.5 → 30.1` (**`3.47×`**) |
| `a=1, b₃ ≡ 0 (mod 3)` | `(9942, 1657, 3, 2)` | `1,548` | `383` | **`4.04×`** | **`61.1%`** | `97.7 → 24.3` (**`4.02×`**) |

Because **`34.3%–61.6%`** of `ExactAllP` survivors are single large prime $`q_0`$'s with zero pairwise CRT collisions, no purely local or multiplicative $`q_0`$-divisor filter can achieve a $`100\times`$ elimination. However, combining **Theorem A2-15 + `ExactAllP`** provides an actionable **`~15×–20×`** total work reduction, placing complete closure of Branch A2 $`m_3 = 4`$ within **`~1–2` GPU-hours**.

---

## References

- H. Minkowski (1890), *J. Reine Angew. Math.* **106**, 5–26; K. Hensel (1908), *Theorie der algebraischen Zahlen*; H. Hasse (1923), *J. Reine Angew. Math.* **152**, 129–148.
- C. Hooley (1967), *J. Reine Angew. Math.* **225**, 209–220; M. R. Murty (1988), *Math. Intelligencer* **10**(4), 59–67.
- J.-L. Colliot-Thélène and J.-J. Sansuc (1980), *Journées de Géométrie Algébrique d'Angers 1979*, 223–237.
