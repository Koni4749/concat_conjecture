import ConcatConjecture.ProportionalPrefix
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Proportional Prefix (`a₁ = a₂, b₁ = b₂`): Lemma P0, Theorem P5 (Case A Closure) & Theorem P6 (Case B Locks + Φ₅ Towers)

Formalizes the unconditional results from `docs/PROPORTIONAL_PREFIX.md`:
1. **Lemma P0** (`proportional_prefix_lemma_P0`):
   - Exact `(PP)` `b`-elimination identity:
     `S² = M² (R² (10E + 1)² - 2(E + 1)²) - 4k(E + 1)M` with `S > 0`.
   - Uniqueness of the `+S` root:
     `t(t + 2)H = ((t + 1)U + S)a`, `t(t + 2)a₃ = (U + (t + 1)S)a`.
   - Reduced coprime odd factorization:
     `gcd(H, a₃) = gcd(a, a₃) = g`, `H̃, ã₃` odd, `gcd(H̃, ã₃) = 1`, `gcd(H̃ + ã₃, H̃ - ã₃) = 2`,
     `(H̃ + ã₃)(H̃ - ã₃) = 2 k² ã²`, `(t + 1) H̃ = U ã + ã₃`.
   - 1-line Mod-9 lock: `S² ≡ k + 5 (mod 9)`, `k % 9 ∈ {2, 4, 5, 8}`, `¬ 3 ∣ k`.
2. **Lemma P5.1** (`pp_jacobi_lock`):
   Universal Jacobi lock `J(-10 | k₀) = 1` and `J(2 | k₀) * J(k₀ | 5) = -1` for odd `e ≥ 3`,
   `k₀ ∣ 10^e + 1`, `k₀ % 4 = 3`.
3. **Lemma P5.2** (`pp_5adic_valuation_and_unit_lock`):
   Exact 5-adic valuation `v₅(S²) = m₃ + v₅` (`Even (m₃ + v₅)` / `Even (m₃ - v₅)`) and
   5-adic unit lock `J(k₀ | 5) = (-1)^(m₃ + v₂)`.
4. **Theorem P5** (`proportional_prefix_caseA_false`, `proportional_prefix_caseB_forced`):
   100% zero-computation closure of Case A (`v₂(k) ≤ m₃ / 3`) for ALL odd `e ≥ 3 → ∞`.
   Every remaining Base-10 proportional-prefix solution lies in Case B (`v₂(k) = m₃ - 1`).
-/

namespace ConcatConjecture

/-! ### Helper arithmetic lemmas -/

private lemma pp5_pow_dvd_pow_iff_dvd {d a : ℕ} (h : d ^ 2 ∣ 2 * a ^ 2) : d ∣ a := by
  by_cases ha : a = 0
  · subst ha; exact dvd_zero d
  · by_cases hd : d = 0
    · subst hd; simp at h; omega
    · rw [← Nat.factorization_le_iff_dvd hd ha]
      intro p
      have hne : 2 * a ^ 2 ≠ 0 := by positivity
      have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd) hne).mpr h p
      rw [Nat.factorization_pow, Nat.factorization_mul (by decide) (pow_ne_zero 2 ha),
        Nat.factorization_pow] at hle
      simp only [Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hle
      have h2 : (2 : ℕ).factorization p ≤ 1 := by
        rw [Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply]
        split_ifs <;> omega
      omega

private lemma pp5_pow10_mod9 (n : ℕ) : 10 ^ n % 9 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma pp5_pow10_mod5 {n : ℕ} (hn : 1 ≤ n) : 10 ^ n % 5 = 0 := by
  have hd : 5 ∣ 10 ^ n := dvd_trans (by decide : 5 ∣ 10 ^ 1) (pow_dvd_pow 10 hn)
  exact Nat.mod_eq_zero_of_dvd hd

private lemma pp5_pow10_mod8 {n : ℕ} (hn : 3 ≤ n) : 10 ^ n % 8 = 0 := by
  have hd : 8 ∣ 10 ^ n := dvd_trans (by decide : 8 ∣ 10 ^ 3) (pow_dvd_pow 10 hn)
  exact Nat.mod_eq_zero_of_dvd hd

private lemma pp5_pow5_even_mod8 {n : ℕ} (hn : Even n) : 5 ^ n % 8 = 1 := by
  rcases hn with ⟨r, rfl⟩
  rw [show r + r = 2 * r by omega, pow_mul]
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    norm_num

private lemma pp5_pow5_mod4 (n : ℕ) : 5 ^ n % 4 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma pp5_fact_ten_pow (p n : ℕ) (hp : p = 2 ∨ p = 5) : (10 ^ n).factorization p = n := by
  rw [show (10 : ℕ) = 2 * 5 by decide, mul_pow,
    Nat.factorization_mul (by positivity) (by positivity)]
  rcases hp with rfl | rfl
  · simp [Nat.prime_two.factorization_pow,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 5)]
  · simp [(by decide : Nat.Prime 5).factorization_pow,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2)]

private lemma pp5_fact_sub_of_lt {p x y : ℕ} (hp : p.Prime) (hx : x ≠ 0) (hy : y ≠ 0)
    (hlt : y.factorization p < x.factorization p) (hyle : y ≤ x) :
    (x - y).factorization p = y.factorization p := by
  have hxy : x - y ≠ 0 := by
    intro h0
    have heq : x = y := by omega
    rw [heq] at hlt; omega
  set k := y.factorization p
  have hpk_y : p ^ k ∣ y := Nat.ordProj_dvd y p
  have hpk1_x : p ^ (k + 1) ∣ x := (hp.pow_dvd_iff_le_factorization hx).mpr (by omega)
  have hpk_x : p ^ k ∣ x := dvd_trans (pow_dvd_pow p (Nat.le_succ k)) hpk1_x
  have hpk_sub : p ^ k ∣ x - y := Nat.dvd_sub hpk_x hpk_y
  have hge : k ≤ (x - y).factorization p := (hp.pow_dvd_iff_le_factorization hxy).mp hpk_sub
  have hnot : ¬ p ^ (k + 1) ∣ x - y := by
    intro hd
    have hy_eq : y = x - (x - y) := by omega
    have hdy : p ^ (k + 1) ∣ y := hy_eq ▸ Nat.dvd_sub hpk1_x hd
    have := (hp.pow_dvd_iff_le_factorization hy).mp hdy
    omega
  have hlt' : (x - y).factorization p < k + 1 := by
    by_contra hge'
    push Not at hge'
    exact hnot ((hp.pow_dvd_iff_le_factorization hxy).mpr hge')
  omega

private lemma pp5_word_and_sphere {a a₃ b b₃ : ℕ} (h : IsSolution a a a₃ b b b₃) :
    let e := numDigits b
    let m₃ := numDigits b₃
    let n₃ := numDigits a₃
    let s₃ := n₃ - m₃
    let k := b₃ / b
    let H := sphereH a a a₃ b b b₃
    let E := 10 ^ e
    let M := 10 ^ m₃
    let R := 10 ^ s₃
    let t := (E + 1) * M / k
    let U := (10 * E + 1) * M * R
    b * k = b₃ ∧
    k * t = (E + 1) * M ∧
    (t + 1) * H = U * a + a₃ ∧
    2 * k ^ 2 * a ^ 2 + a₃ ^ 2 = H ^ 2 := by
  intro e m₃ n₃ s₃ k H E M R t U
  obtain ⟨hb_dvd, hk_dvd, _⟩ := proportional_prefix_b_dvd_b3 h
  obtain ⟨hd_eq, hm₃_le⟩ := proportional_prefix_d_eq_e_add_one_and_s3_nonneg h
  have hb₃_eq : b * k = b₃ := Nat.mul_div_cancel' hb_dvd
  have hkt_eq : k * t = (E + 1) * M := Nat.mul_div_cancel' hk_dvd
  have hL_eq : qLcm b b b₃ = b₃ := by
    unfold qLcm; rw [Nat.lcm_eq_right hb_dvd, Nat.lcm_eq_right hb_dvd]
  have hy1 : sphereY₁ a b b b₃ = k * a := by
    unfold sphereY₁; rw [hL_eq, ← hb₃_eq, Nat.mul_div_cancel_left k h.b₁_pos]
  have hy2 : sphereY₂ a b b b₃ = k * a := by
    unfold sphereY₂; rw [hL_eq, ← hb₃_eq, Nat.mul_div_cancel_left k h.b₁_pos]
  have hy3 : sphereY₃ a₃ b b b₃ = a₃ := by
    unfold sphereY₃; rw [hL_eq, Nat.div_self h.b₃_pos, one_mul]
  have hsph : 2 * k ^ 2 * a ^ 2 + a₃ ^ 2 = H ^ 2 := by
    have hs := h.sphere_eq
    rw [hy1, hy2, hy3] at hs
    nlinarith
  have hB_eq : concat3 b b b₃ = (t + 1) * b₃ := by
    rw [concat3_eq, pow_add]
    have h1 : b * (E * M) + b * M + b₃ = b * ((E + 1) * M) + b₃ := by ring
    change b * (E * M) + b * M + b₃ = (t + 1) * b₃
    rw [h1, ← hkt_eq, ← hb₃_eq]; ring
  have hA_eq : concat3 a a a₃ = U * a + a₃ := by
    rw [concat3_eq, hd_eq, pow_add, pow_succ]
    have hn3 : 10 ^ n₃ = M * R := by
      dsimp [M, R]; rw [← pow_add]; congr 1; omega
    change a * (E * 10 * 10 ^ n₃) + a * 10 ^ n₃ + a₃ = U * a + a₃
    rw [hn3]; dsimp [U]; ring
  have hword : (t + 1) * H = U * a + a₃ := by
    have hw := h.word_eq
    rw [hL_eq, hA_eq, hB_eq] at hw
    have hw' : b₃ * (U * a + a₃) = b₃ * ((t + 1) * H) := by linarith
    exact (mul_left_cancel₀ (Nat.ne_of_gt h.b₃_pos) hw').symm
  exact ⟨hb₃_eq, hkt_eq, hword, hsph⟩

/-! ### 0. Lemma P0 (Unconditional `(PP)` Identity, `+S` Root Uniqueness, Coprime Reduction & Mod-9 Lock) -/

/-- **Lemma P0**: For every Base-10 coprime proportional-prefix solution `IsSolution a a a₃ b b b₃`,
writing `E = 10^e, M = 10^m₃, R = 10^s₃, k = b₃/b, t = (E+1)M/k, U = (10E+1)MR, H = sphereH`,
and `g = gcd(a, a₃)`:
1. There exists `S > 0` with `S² = U² - 2 t(t+2) k² = M²(R²(10E+1)² - 2(E+1)²) - 4k(E+1)M`;
2. `t(t+2) H = ((t+1)U + S) a` and `t(t+2) a₃ = (U + (t+1)S) a` (unique `+S` root);
3. `gcd(H, a₃) = g`, `H̃ := H/g` and `ã₃ := a₃/g` are coprime and odd,
   `gcd(H̃ + ã₃, H̃ - ã₃) = 2`, `(H̃ + ã₃)(H̃ - ã₃) = 2 k² (a/g)²`, `(t+1) H̃ = U (a/g) + ã₃`;
4. `S² % 9 = (k + 5) % 9`, `k % 9 ∈ {2, 4, 5, 8}`, and `¬ 3 ∣ k`. -/
theorem proportional_prefix_lemma_P0 {a a₃ b b₃ : ℕ} (h : IsSolution a a a₃ b b b₃) :
    let e := numDigits b
    let m₃ := numDigits b₃
    let n₃ := numDigits a₃
    let s₃ := n₃ - m₃
    let k := b₃ / b
    let H := sphereH a a a₃ b b b₃
    let E := 10 ^ e
    let M := 10 ^ m₃
    let R := 10 ^ s₃
    let t := (E + 1) * M / k
    let U := (10 * E + 1) * M * R
    let g := Nat.gcd a a₃
    (∃ S : ℕ, 0 < S ∧
      (S : ℤ) ^ 2 = (U : ℤ) ^ 2 - 2 * t * (t + 2) * k ^ 2 ∧
      (S : ℤ) ^ 2 = (M : ℤ) ^ 2 * ((R : ℤ) ^ 2 * (10 * E + 1) ^ 2 - 2 * (E + 1) ^ 2) -
        4 * k * (E + 1) * M ∧
      t * (t + 2) * H = ((t + 1) * U + S) * a ∧
      t * (t + 2) * a₃ = (U + (t + 1) * S) * a ∧
      S ^ 2 % 9 = (k + 5) % 9) ∧
    (Nat.gcd H a₃ = g ∧
      Nat.Coprime (H / g) (a₃ / g) ∧
      Odd (H / g) ∧ Odd (a₃ / g) ∧
      Nat.gcd (H / g + a₃ / g) (H / g - a₃ / g) = 2 ∧
      (H / g + a₃ / g) * (H / g - a₃ / g) = 2 * k ^ 2 * (a / g) ^ 2 ∧
      (t + 1) * (H / g) = U * (a / g) + a₃ / g) ∧
    ((k % 9 = 2 ∨ k % 9 = 4 ∨ k % 9 = 5 ∨ k % 9 = 8) ∧ ¬ 3 ∣ k) := by
  intro e m₃ n₃ s₃ k H E M R t U g
  obtain ⟨hb_dvd, hk_dvd, hcop_kH⟩ := proportional_prefix_b_dvd_b3 h
  obtain ⟨he_ge2, hm₃_ge, _, _, hk_lo, hk_hi, _, _, _, _, _, _⟩ :=
    proportional_prefix_padic_and_odd_k_mod4 h
  obtain ⟨he_ge3, _⟩ := proportional_prefix_odd_e_ge_three h
  obtain ⟨hb₃_eq, hkt_eq, hword, hsph⟩ := pp5_word_and_sphere h
  change e + 3 ≤ m₃ at hm₃_ge
  change 3 ≤ e at he_ge3
  change 97 * k < 100 * 10 ^ (m₃ - 1 - e) at hk_hi
  change k * t = (E + 1) * M at hkt_eq
  change (t + 1) * H = U * a + a₃ at hword
  change 2 * k ^ 2 * a ^ 2 + a₃ ^ 2 = H ^ 2 at hsph
  have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd h.b₃_pos hb_dvd) h.b₁_pos
  have ht_pos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := Nat.eq_zero_of_not_pos h0
    rw [ht0, mul_zero] at hkt_eq
    have hEM : 0 < (E + 1) * M := by positivity
    omega
  -- Key upper bound: k < M (from 97 * k < 100 * 10^(m₃ - 1 - e) and e ≥ 3)
  have hk_lt_M : k < M := by
    have hpow : 100 * 10 ^ (m₃ - 1 - e) ≤ M := by
      dsimp [M]
      have h1 : 100 * 10 ^ (m₃ - 1 - e) = 10 ^ (2 + (m₃ - 1 - e)) := by
        rw [pow_add]; norm_num
      rw [h1]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  -- Hence 2 * (t + 1)^2 * k^2 < U^2
  have h2tk_lt_U : 2 * (t + 1) ^ 2 * k ^ 2 < U ^ 2 := by
    have htk_lt : (t + 1) * k < (E + 2) * M := by
      have htk_eq : (t + 1) * k = (E + 1) * M + k := by
        calc (t + 1) * k = k * t + k := by ring
          _ = (E + 1) * M + k := by rw [hkt_eq]
      have hEM : (E + 1) * M + M = (E + 2) * M := by ring
      omega
    have hR_ge1 : 1 ≤ R := Nat.one_le_pow _ _ (by decide)
    have hE_ge1 : 1 ≤ E := Nat.one_le_pow _ _ (by decide)
    have h1 : 2 * (t + 1) ^ 2 * k ^ 2 < 2 * (E + 2) ^ 2 * M ^ 2 := by
      have hsq : ((t + 1) * k) ^ 2 < ((E + 2) * M) ^ 2 := Nat.pow_lt_pow_left htk_lt (by decide)
      nlinarith only [hsq]
    have h2 : 2 * (E + 2) ^ 2 * M ^ 2 < (10 * E + 1) ^ 2 * M ^ 2 := by
      have hlt : 2 * (E + 2) ^ 2 < (10 * E + 1) ^ 2 := by nlinarith only [hE_ge1]
      exact Nat.mul_lt_mul_of_pos_right hlt (by positivity)
    have h3 : (10 * E + 1) ^ 2 * M ^ 2 ≤ U ^ 2 := by
      dsimp [U]
      have hR2 : 1 ≤ R ^ 2 := Nat.one_le_pow _ _ hR_ge1
      have hle := Nat.mul_le_mul_left ((10 * E + 1) ^ 2 * M ^ 2) hR2
      nlinarith only [hle]
    omega
  -- Part 1 & 2: Complete the square on `t(t+2)H - (t+1)Ua`
  set L : ℤ := (t * (t + 2) : ℤ) * H - ((t + 1) * U : ℤ) * a
  have hquad_Z :
      ((t : ℤ) * (t + 2)) * (H : ℤ) ^ 2 - 2 * ((t : ℤ) + 1) * U * a * H +
        ((U : ℤ) ^ 2 + 2 * k ^ 2) * (a : ℤ) ^ 2 = 0 := by
    have hwZ : ((t : ℤ) + 1) * H = (U : ℤ) * a + a₃ := by exact_mod_cast hword
    have hsZ : 2 * (k : ℤ) ^ 2 * (a : ℤ) ^ 2 + (a₃ : ℤ) ^ 2 = (H : ℤ) ^ 2 := by exact_mod_cast hsph
    have ha3Z : (a₃ : ℤ) = ((t : ℤ) + 1) * H - (U : ℤ) * a := by linarith only [hwZ]
    rw [ha3Z] at hsZ
    nlinarith only [hsZ]
  have hLsq : L ^ 2 = ((U : ℤ) ^ 2 - 2 * t * (t + 2) * k ^ 2) * (a : ℤ) ^ 2 := by
    have hmul := congrArg (fun x : ℤ => ((t : ℤ) * (t + 2)) * x) hquad_Z
    dsimp [L]
    linarith only [hmul]
  have hdisc_pos : (0 : ℤ) < (U : ℤ) ^ 2 - 2 * t * (t + 2) * k ^ 2 := by
    have h1 : 2 * t * (t + 2) * k ^ 2 < 2 * (t + 1) ^ 2 * k ^ 2 := by
      have hlt : t * (t + 2) < (t + 1) ^ 2 := by nlinarith only []
      have hk2 : 0 < 2 * k ^ 2 := by positivity
      nlinarith only [hlt, hk2]
    have hlt2 : 2 * t * (t + 2) * k ^ 2 < U ^ 2 := lt_trans h1 h2tk_lt_U
    have hlt2Z : 2 * (t : ℤ) * (t + 2) * k ^ 2 < (U : ℤ) ^ 2 := by exact_mod_cast hlt2
    linarith only [hlt2Z]
  have ha_dvd_L : a ∣ L.natAbs := by
    have hsq_dvd : a ^ 2 ∣ L.natAbs ^ 2 := by
      have h1 : (a : ℤ) ^ 2 ∣ L ^ 2 := ⟨(U : ℤ) ^ 2 - 2 * t * (t + 2) * k ^ 2, by rw [hLsq]; ring⟩
      have h2 : ((a ^ 2 : ℕ) : ℤ) ∣ ((L.natAbs ^ 2 : ℕ) : ℤ) := by
        simpa [sq_abs] using h1
      exact Int.ofNat_dvd.mp h2
    exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hsq_dvd
  set S : ℕ := L.natAbs / a
  have haS : a * S = L.natAbs := Nat.mul_div_cancel' ha_dvd_L
  have hSsq : (S : ℤ) ^ 2 = (U : ℤ) ^ 2 - 2 * t * (t + 2) * k ^ 2 := by
    have h1 : (a : ℤ) ^ 2 * (S : ℤ) ^ 2 = L ^ 2 := by
      have hnat : (a * S) ^ 2 = L.natAbs ^ 2 := congrArg (· ^ 2) haS
      have hint : ((a * S : ℕ) : ℤ) ^ 2 = (L.natAbs : ℤ) ^ 2 := by exact_mod_cast hnat
      rw [Int.natAbs_sq] at hint
      rw [Nat.cast_mul, mul_pow] at hint
      exact hint
    rw [hLsq] at h1
    have ha2_ne : (a : ℤ) ^ 2 ≠ 0 := by
      have := h.a₁_pos; positivity
    exact mul_left_cancel₀ ha2_ne (by linarith only [h1])
  have hS_pos : 0 < S := by
    by_contra h0
    have hS0 : S = 0 := Nat.eq_zero_of_not_pos h0
    rw [hS0] at hSsq; norm_num at hSsq; linarith only [hSsq, hdisc_pos]
  have hPP_Z : (S : ℤ) ^ 2 =
      (M : ℤ) ^ 2 * ((R : ℤ) ^ 2 * (10 * E + 1) ^ 2 - 2 * (E + 1) ^ 2) -
        4 * k * (E + 1) * M := by
    have hktZ : (k : ℤ) * t = ((E : ℤ) + 1) * M := by exact_mod_cast hkt_eq
    have hUZ : (U : ℤ) = (10 * (E : ℤ) + 1) * M * R := by push_cast [U]; rfl
    have h2tk : 2 * (t : ℤ) * (t + 2) * k ^ 2 =
        2 * ((E : ℤ) + 1) ^ 2 * M ^ 2 + 4 * k * (E + 1) * M := by
      calc 2 * (t : ℤ) * (t + 2) * k ^ 2
          = 2 * ((k : ℤ) * t) ^ 2 + 4 * k * ((k : ℤ) * t) := by ring
        _ = 2 * (((E : ℤ) + 1) * M) ^ 2 + 4 * k * (((E : ℤ) + 1) * M) := by rw [hktZ]
        _ = 2 * ((E : ℤ) + 1) ^ 2 * M ^ 2 + 4 * k * (E + 1) * M := by ring
    rw [hSsq, hUZ, h2tk]; ring
  -- Uniqueness of `+S` root: rule out `L < 0`
  have hL_nonneg : 0 ≤ L := by
    by_contra hneg
    push Not at hneg
    have hL_eq : L = -((S : ℤ) * a) := by
      have habs : (L.natAbs : ℤ) = -L := by omega
      have h1 : ((a * S : ℕ) : ℤ) = -L := by rw [haS]; exact habs
      push_cast at h1; linarith only [h1]
    have ha3_eq : ((t : ℤ) * (t + 2)) * a₃ = ((U : ℤ) - ((t : ℤ) + 1) * S) * a := by
      have hwZ : ((t : ℤ) + 1) * H = (U : ℤ) * a + a₃ := by exact_mod_cast hword
      have h1 := congrArg (fun x : ℤ => ((t : ℤ) * (t + 2)) * x) hwZ
      have h2 := congrArg (fun x : ℤ => ((t : ℤ) + 1) * x) hL_eq
      dsimp [L] at h2
      linarith only [h1, h2]
    have hUS : ((t : ℤ) + 1) * S < U := by
      have hlhs : (0 : ℤ) < ((t : ℤ) * (t + 2)) * a₃ := by
        have := h.a₃_pos; positivity
      have ha_posZ : (0 : ℤ) < a := by exact_mod_cast h.a₁_pos
      nlinarith only [ha3_eq, hlhs, ha_posZ]
    have hUS_sq : (((t : ℤ) + 1) * S) ^ 2 < (U : ℤ) ^ 2 := by
      have hpos : (0 : ℤ) ≤ ((t : ℤ) + 1) * S := by positivity
      nlinarith only [hUS, hpos]
    have hcontra : (U : ℤ) ^ 2 < 2 * ((t : ℤ) + 1) ^ 2 * k ^ 2 := by
      have h1 : ((t : ℤ) + 1) ^ 2 * ((U : ℤ) ^ 2 - 2 * t * (t + 2) * k ^ 2) < (U : ℤ) ^ 2 := by
        rw [← hSsq]; nlinarith only [hUS_sq]
      have h2 : (t : ℤ) * (t + 2) * (U : ℤ) ^ 2 <
          (t : ℤ) * (t + 2) * (2 * ((t : ℤ) + 1) ^ 2 * k ^ 2) := by linarith only [h1]
      have ht2_pos : (0 : ℤ) < (t : ℤ) * (t + 2) := by positivity
      nlinarith only [h2, ht2_pos]
    have h2tkZ : 2 * ((t : ℤ) + 1) ^ 2 * k ^ 2 < (U : ℤ) ^ 2 := by exact_mod_cast h2tk_lt_U
    linarith only [hcontra, h2tkZ]
  have hL_eq_pos : L = (S : ℤ) * a := by
    have habs : (L.natAbs : ℤ) = L := by omega
    have h1 : ((a * S : ℕ) : ℤ) = L := by rw [haS]; exact habs
    push_cast at h1; linarith only [h1]
  have hH_root : t * (t + 2) * H = ((t + 1) * U + S) * a := by
    have hZ : ((t * (t + 2) * H : ℕ) : ℤ) = ((((t + 1) * U + S) * a : ℕ) : ℤ) := by
      push_cast; dsimp [L] at hL_eq_pos; linarith only [hL_eq_pos]
    exact_mod_cast hZ
  have ha3_root : t * (t + 2) * a₃ = (U + (t + 1) * S) * a := by
    have hwZ : ((t : ℤ) + 1) * H = (U : ℤ) * a + a₃ := by exact_mod_cast hword
    have h1 := congrArg (fun x : ℤ => ((t : ℤ) * (t + 2)) * x) hwZ
    have h2 := congrArg (fun x : ℤ => ((t : ℤ) + 1) * x) hL_eq_pos
    dsimp [L] at h2
    have hZ : ((t * (t + 2) * a₃ : ℕ) : ℤ) = (((U + (t + 1) * S) * a : ℕ) : ℤ) := by
      push_cast; linarith only [h1, h2]
    exact_mod_cast hZ
  -- Part 4: Mod-9 lock
  have hSsq_mod9 : S ^ 2 % 9 = (k + 5) % 9 := by
    have hnat : S ^ 2 + 4 * k * (E + 1) * M + 2 * (E + 1) ^ 2 * M ^ 2 =
        M ^ 2 * R ^ 2 * (10 * E + 1) ^ 2 := by
      zify; linarith only [hPP_Z]
    have hE9 : E ≡ 1 [MOD 9] := pp5_pow10_mod9 e
    have hM9 : M ≡ 1 [MOD 9] := pp5_pow10_mod9 m₃
    have hR9 : R ≡ 1 [MOD 9] := pp5_pow10_mod9 s₃
    have hterm1 : 4 * k * (E + 1) * M ≡ 4 * k * (1 + 1) * 1 [MOD 9] :=
      ((Nat.ModEq.rfl.mul (hE9.add_right 1)).mul hM9)
    have hterm2 : 2 * (E + 1) ^ 2 * M ^ 2 ≡ 2 * (1 + 1) ^ 2 * 1 ^ 2 [MOD 9] :=
      ((Nat.ModEq.rfl.mul ((hE9.add_right 1).pow 2)).mul (hM9.pow 2))
    have hrhs : M ^ 2 * R ^ 2 * (10 * E + 1) ^ 2 ≡ 1 ^ 2 * 1 ^ 2 * (10 * 1 + 1) ^ 2 [MOD 9] :=
      (((hM9.pow 2).mul (hR9.pow 2)).mul (((Nat.ModEq.rfl.mul hE9).add_right 1).pow 2))
    have hlhs : S ^ 2 + 4 * k * (E + 1) * M + 2 * (E + 1) ^ 2 * M ^ 2 ≡
        S ^ 2 + 8 * k + 8 [MOD 9] := by
      have hcomb := ((Nat.ModEq.refl (S ^ 2)).add hterm1).add hterm2
      simpa [mul_assoc, mul_comm, mul_left_comm] using hcomb
    have hmod : S ^ 2 + 8 * k + 8 ≡ 121 [MOD 9] := hlhs.symm.trans (hnat ▸ hrhs)
    change (S ^ 2 + 8 * k + 8) % 9 = 121 % 9 at hmod
    omega
  have hk_mod9 : (k % 9 = 2 ∨ k % 9 = 4 ∨ k % 9 = 5 ∨ k % 9 = 8) ∧ ¬ 3 ∣ k := by
    have hsq9 : S ^ 2 % 9 = 0 ∨ S ^ 2 % 9 = 1 ∨ S ^ 2 % 9 = 4 ∨ S ^ 2 % 9 = 7 := by
      have : S % 9 < 9 := Nat.mod_lt S (by decide)
      have hmod : S ^ 2 % 9 = (S % 9) ^ 2 % 9 := by rw [Nat.pow_mod]
      rw [hmod]
      interval_cases (S % 9) <;> decide
    have hk9 : k % 9 = 2 ∨ k % 9 = 4 ∨ k % 9 = 5 ∨ k % 9 = 8 := by omega
    refine ⟨hk9, ?_⟩
    intro h3
    rcases h3 with ⟨r, hr⟩
    rw [hr] at hk9; omega
  -- Part 3: Reduced coprime odd factorization
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left a₃ h.a₁_pos
  have hgcd_Ha3 : Nat.gcd H a₃ = g := by
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right H a₃)
      set d := Nat.gcd H a₃
      have hd_H : d ∣ H := Nat.gcd_dvd_left H a₃
      have hd_a3 : d ∣ a₃ := Nat.gcd_dvd_right H a₃
      have hcop_kd : Nat.Coprime k d := hcop_kH.coprime_dvd_right hd_H
      have hd2_2k2a2 : d ^ 2 ∣ 2 * k ^ 2 * a ^ 2 := by
        have h1 : d ^ 2 ∣ H ^ 2 := pow_dvd_pow_of_dvd hd_H 2
        have h2 : d ^ 2 ∣ a₃ ^ 2 := pow_dvd_pow_of_dvd hd_a3 2
        have hsub : H ^ 2 - a₃ ^ 2 = 2 * k ^ 2 * a ^ 2 := by omega
        exact hsub ▸ Nat.dvd_sub h1 h2
      have hd2_2a2 : d ^ 2 ∣ 2 * a ^ 2 := by
        have hre : 2 * k ^ 2 * a ^ 2 = k ^ 2 * (2 * a ^ 2) := by ring
        rw [hre] at hd2_2k2a2
        exact (hcop_kd.symm.pow 2 2).dvd_of_dvd_mul_left hd2_2k2a2
      exact pp5_pow_dvd_pow_iff_dvd hd2_2a2
    · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right a a₃)
      have hg_a : g ∣ a := Nat.gcd_dvd_left a a₃
      have hg_a3 : g ∣ a₃ := Nat.gcd_dvd_right a a₃
      have hg2_H2 : g ^ 2 ∣ H ^ 2 := by
        rw [← hsph]
        exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hg_a 2) _)
          (pow_dvd_pow_of_dvd hg_a3 2)
      exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hg2_H2
  have hg_H : g ∣ H := hgcd_Ha3 ▸ Nat.gcd_dvd_left H a₃
  have hg_a3 : g ∣ a₃ := Nat.gcd_dvd_right a a₃
  have hg_a : g ∣ a := Nat.gcd_dvd_left a a₃
  have hcop_red : Nat.Coprime (H / g) (a₃ / g) := by
    rw [← hgcd_Ha3]
    exact Nat.coprime_div_gcd_div_gcd (hgcd_Ha3 ▸ hg_pos)
  have hsph_red : (H / g) ^ 2 = 2 * k ^ 2 * (a / g) ^ 2 + (a₃ / g) ^ 2 := by
    have h1 : g ^ 2 * (H / g) ^ 2 = g ^ 2 * (2 * k ^ 2 * (a / g) ^ 2 + (a₃ / g) ^ 2) := by
      have hH : g * (H / g) = H := Nat.mul_div_cancel' hg_H
      have ha : g * (a / g) = a := Nat.mul_div_cancel' hg_a
      have ha3 : g * (a₃ / g) = a₃ := Nat.mul_div_cancel' hg_a3
      calc g ^ 2 * (H / g) ^ 2 = (g * (H / g)) ^ 2 := by ring
        _ = H ^ 2 := by rw [hH]
        _ = 2 * k ^ 2 * (g * (a / g)) ^ 2 + (g * (a₃ / g)) ^ 2 := by rw [ha, ha3, hsph]
        _ = g ^ 2 * (2 * k ^ 2 * (a / g) ^ 2 + (a₃ / g) ^ 2) := by ring
    exact mul_left_cancel₀ (by positivity) h1
  have hH_gt_a3 : a₃ / g < H / g := by
    have ha_red_pos : 0 < a / g := Nat.div_pos (Nat.le_of_dvd h.a₁_pos hg_a) hg_pos
    have hpos : 0 < 2 * k ^ 2 * (a / g) ^ 2 := by positivity
    have hlt : (a₃ / g) ^ 2 < (H / g) ^ 2 := by linarith only [hsph_red, hpos]
    by_contra hle
    push Not at hle
    have := Nat.pow_le_pow_left hle 2
    omega
  have hfac_red : (H / g + a₃ / g) * (H / g - a₃ / g) = 2 * k ^ 2 * (a / g) ^ 2 := by
    set x := H / g
    set y := a₃ / g
    set z := a / g
    have hle : y ≤ x := le_of_lt hH_gt_a3
    have hZ : ((x + y : ℕ) : ℤ) * ((x - y : ℕ) : ℤ) = (2 * k ^ 2 * z ^ 2 : ℕ) := by
      have hsub : ((x - y : ℕ) : ℤ) = (x : ℤ) - (y : ℤ) := Int.ofNat_sub hle
      have hsphZ : (x : ℤ) ^ 2 = 2 * (k : ℤ) ^ 2 * (z : ℤ) ^ 2 + (y : ℤ) ^ 2 := by
        exact_mod_cast hsph_red
      rw [hsub]; push_cast; linear_combination hsphZ
    exact_mod_cast hZ
  have hword_red : (t + 1) * (H / g) = U * (a / g) + a₃ / g := by
    have h1 : g * ((t + 1) * (H / g)) = g * (U * (a / g) + a₃ / g) := by
      have hH : g * (H / g) = H := Nat.mul_div_cancel' hg_H
      have ha : g * (a / g) = a := Nat.mul_div_cancel' hg_a
      have ha3 : g * (a₃ / g) = a₃ := Nat.mul_div_cancel' hg_a3
      calc g * ((t + 1) * (H / g)) = (t + 1) * (g * (H / g)) := by ring
        _ = (t + 1) * H := by rw [hH]
        _ = U * (g * (a / g)) + g * (a₃ / g) := by rw [ha, ha3, hword]
        _ = g * (U * (a / g) + a₃ / g) := by ring
    exact mul_left_cancel₀ (Nat.ne_of_gt hg_pos) h1
  have hodd_red : Odd (H / g) ∧ Odd (a₃ / g) := by
    have hpar : (H / g) % 2 = (a₃ / g) % 2 := by
      have h2 : (H / g) ^ 2 % 2 = (a₃ / g) ^ 2 % 2 := by
        rw [hsph_red, show 2 * k ^ 2 * (a / g) ^ 2 + (a₃ / g) ^ 2 =
          (a₃ / g) ^ 2 + 2 * (k ^ 2 * (a / g) ^ 2) by ring, Nat.add_mul_mod_self_left]
      rw [Nat.pow_mod (H / g), Nat.pow_mod (a₃ / g)] at h2
      rcases Nat.mod_two_eq_zero_or_one (H / g) with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one (a₃ / g) with h3 | h3 <;>
      · rw [h1, h3] at h2; omega
    by_cases hH0 : (H / g) % 2 = 0
    · exfalso
      have h2H : 2 ∣ H / g := Nat.dvd_of_mod_eq_zero hH0
      have h2a3 : 2 ∣ a₃ / g := Nat.dvd_of_mod_eq_zero (by omega)
      have h2g : 2 ∣ Nat.gcd (H / g) (a₃ / g) := Nat.dvd_gcd h2H h2a3
      rw [hcop_red.gcd_eq_one] at h2g; omega
    · exact ⟨Nat.odd_iff.mpr (by omega), Nat.odd_iff.mpr (by omega)⟩
  have hgcd_sum_diff : Nat.gcd (H / g + a₃ / g) (H / g - a₃ / g) = 2 := by
    have h2_sum : 2 ∣ H / g + a₃ / g := by
      have h1 := Nat.odd_iff.mp hodd_red.1
      have h2 := Nat.odd_iff.mp hodd_red.2
      omega
    have h2_diff : 2 ∣ H / g - a₃ / g := by
      have h1 := Nat.odd_iff.mp hodd_red.1
      have h2 := Nat.odd_iff.mp hodd_red.2
      omega
    apply Nat.dvd_antisymm
    · set d' := Nat.gcd (H / g + a₃ / g) (H / g - a₃ / g)
      have hd1 : d' ∣ H / g + a₃ / g := Nat.gcd_dvd_left _ _
      have hd2 : d' ∣ H / g - a₃ / g := Nat.gcd_dvd_right _ _
      have hd2H : d' ∣ 2 * (H / g) := by
        have heq : (H / g + a₃ / g) + (H / g - a₃ / g) = 2 * (H / g) := by omega
        exact heq ▸ dvd_add hd1 hd2
      have hd2a3 : d' ∣ 2 * (a₃ / g) := by
        have heq : (H / g + a₃ / g) - (H / g - a₃ / g) = 2 * (a₃ / g) := by omega
        exact heq ▸ Nat.dvd_sub hd1 hd2
      have hdg : d' ∣ Nat.gcd (2 * (H / g)) (2 * (a₃ / g)) := Nat.dvd_gcd hd2H hd2a3
      rw [Nat.gcd_mul_left, hcop_red.gcd_eq_one, mul_one] at hdg
      exact hdg
    · exact Nat.dvd_gcd h2_sum h2_diff
  exact ⟨⟨S, hS_pos, hSsq, hPP_Z, hH_root, ha3_root, hSsq_mod9⟩,
    ⟨hgcd_Ha3, hcop_red, hodd_red.1, hodd_red.2, hgcd_sum_diff, hfac_red, hword_red⟩,
    hk_mod9⟩

/-! ### 1. Lemma P5.1 (Universal Jacobi Lock) -/

private lemma pp5_legendre_neg10_eq_one {e p : ℕ} (he_odd : Odd e) (hp : p.Prime)
    (hpdvd : p ∣ 10 ^ e + 1) :
    jacobiSym (-10 : ℤ) p = 1 := by
  have hp_ne2 : p ≠ 2 := by
    intro h2; subst h2
    have hodd10 : (10 ^ e + 1) % 2 = 1 := by
      rcases he_odd with ⟨r, rfl⟩
      rw [Nat.add_mod, pow_succ, Nat.mul_mod]; norm_num
    rcases hpdvd with ⟨q, hq⟩; omega
  have hp_ne5 : p ≠ 5 := by
    intro h5; subst h5
    have he1 : 1 ≤ e := by rcases he_odd with ⟨r, rfl⟩; omega
    have h0 := pp5_pow10_mod5 he1
    rcases hpdvd with ⟨q, hq⟩; omega
  have : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  rcases he_odd with ⟨r, hr⟩
  have h10e_mod : (10 ^ e : ZMod p) = -1 := by
    have h0 : ((10 ^ e + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hpdvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hsq : ((-10 : ℤ) : ZMod p) = ((10 : ZMod p) ^ (r + 1)) ^ 2 := by
    have hpow : (10 : ZMod p) ^ (2 * r + 1) = -1 := by
      rw [← hr]; exact_mod_cast h10e_mod
    calc ((-10 : ℤ) : ZMod p) = (-1 : ZMod p) * 10 := by push_cast; ring
      _ = (10 : ZMod p) ^ (2 * r + 1) * 10 := by rw [hpow]
      _ = (10 : ZMod p) ^ (2 * (r + 1)) := by
          rw [← pow_succ, show 2 * r + 1 + 1 = 2 * (r + 1) by omega]
      _ = ((10 : ZMod p) ^ (r + 1)) ^ 2 := by rw [mul_comm, pow_mul]
  have hne0 : ((-10 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have h10 : ((10 : ℕ) : ZMod p) = 0 := by
      have : (-((10 : ℕ) : ZMod p)) = 0 := by simpa using h0
      exact neg_eq_zero.mp this
    have hp10 : p ∣ 10 := (ZMod.natCast_eq_zero_iff 10 p).mp h10
    have hle : p ≤ 10 := Nat.le_of_dvd (by decide) hp10
    have hge2 := hp.two_le
    interval_cases p <;> first
      | exact hp_ne2 rfl
      | exact hp_ne5 rfl
      | exact absurd hp (by decide)
      | exact absurd hp10 (by decide)
  rw [legendreSym.eq_one_iff p hne0]
  exact ⟨(10 : ZMod p) ^ (r + 1), by rw [hsq, sq]⟩

/-- **Lemma P5.1 (Universal Jacobi Lock)**:
For every odd `e ≥ 3` and every divisor `k₀ ∣ (10^e + 1)` with `k₀ % 4 = 3`,
`J(-10 | k₀) = 1` and `J(2 | k₀) * J(k₀ | 5) = -1`. -/
theorem pp_jacobi_lock {e k₀ : ℕ} (he_odd : Odd e)
    (hk0_dvd : k₀ ∣ 10 ^ e + 1) (hk0_mod4 : k₀ % 4 = 3) :
    jacobiSym (-10 : ℤ) k₀ = 1 ∧ jacobiSym 2 k₀ * jacobiSym (k₀ : ℤ) 5 = -1 := by
  have hj1 : jacobiSym (-10 : ℤ) k₀ = 1 := by
    have hgen : ∀ n : ℕ, 0 < n → n ∣ 10 ^ e + 1 → jacobiSym (-10 : ℤ) n = 1 := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro hn hd
        by_cases h1 : n = 1
        · subst h1; simp
        · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
          rcases hpn with ⟨m, rfl⟩
          have hm_pos : 0 < m := by
            by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; rw [h0, mul_zero] at hn; omega
          have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
          have : NeZero p := ⟨hp.ne_zero⟩
          have hm_lt : m < p * m := lt_mul_of_one_lt_left hm_pos hp.one_lt
          have hpd : p ∣ 10 ^ e + 1 := dvd_trans (dvd_mul_right p m) hd
          have hmd : m ∣ 10 ^ e + 1 := dvd_trans (dvd_mul_left m p) hd
          rw [jacobiSym.mul_right, pp5_legendre_neg10_eq_one he_odd hp hpd,
            ih m hm_lt hm_pos hmd, mul_one]
    exact hgen k₀ (by omega) hk0_dvd
  have hodd : Odd k₀ := Nat.odd_iff.mpr (by omega)
  have hmul : jacobiSym (-10 : ℤ) k₀ =
      jacobiSym (-1 : ℤ) k₀ * jacobiSym 2 k₀ * jacobiSym 5 k₀ := by
    rw [show (-10 : ℤ) = (-1) * 2 * 5 by norm_num, jacobiSym.mul_left, jacobiSym.mul_left]
  have hneg1 : jacobiSym (-1 : ℤ) k₀ = -1 := by
    rw [jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_mod_four, hk0_mod4]; decide
  have hrec : jacobiSym 5 k₀ = jacobiSym (k₀ : ℤ) 5 := by
    have h := jacobiSym.quadratic_reciprocity_one_mod_four (a := 5) (b := k₀) (by decide : 5 % 4 = 1) hodd
    simpa using h
  rw [hmul, hneg1, hrec] at hj1
  exact ⟨by rw [hmul, hneg1, hrec]; exact hj1, by linarith⟩

/-! ### 2. Lemma P5.2 (Universal 5-Adic Valuation & Unit Lock of `(PP)`) -/

/-- **Lemma P5.2 (Universal 5-Adic Valuation & Unit Lock)**:
For every Base-10 proportional-prefix solution `IsSolution a a a₃ b b b₃`, writing
`k = 2^v₂ * 5^v₅ * k₀` with `k₀ = k / (2^v₂ * 5^v₅)`, we have:
1. `k = 2^v₂ * 5^v₅ * k₀`, `Nat.Coprime k₀ 10`, `k₀ ∣ 10^e + 1`, `k₀ % 4 = 3`;
2. `Even (m₃ + v₅)` and `Even (m₃ - v₅)`;
3. `jacobiSym (k₀ : ℤ) 5 = (-1) ^ (m₃ + v₂)`. -/
theorem pp_5adic_valuation_and_unit_lock {a a₃ b b₃ : ℕ} (h : IsSolution a a a₃ b b b₃) :
    let e := numDigits b
    let m₃ := numDigits b₃
    let k := b₃ / b
    let v₂ := k.factorization 2
    let v₅ := k.factorization 5
    let k₀ := k / (2 ^ v₂ * 5 ^ v₅)
    k = 2 ^ v₂ * 5 ^ v₅ * k₀ ∧
    Nat.Coprime k₀ 10 ∧
    k₀ ∣ 10 ^ e + 1 ∧
    k₀ % 4 = 3 ∧
    Even (m₃ + v₅) ∧
    Even (m₃ - v₅) ∧
    jacobiSym (k₀ : ℤ) 5 = (-1) ^ (m₃ + v₂) := by
  intro e m₃ k v₂ v₅ k₀
  obtain ⟨hb_dvd, hk_dvd, _⟩ := proportional_prefix_b_dvd_b3 h
  obtain ⟨he_ge2, hm₃_ge, _, _, _, _, ⟨_, hv5_le, _⟩, _, _, _, _, hodd_k_mod4⟩ :=
    proportional_prefix_padic_and_odd_k_mod4 h
  obtain ⟨he_ge3, _⟩ := proportional_prefix_odd_e_ge_three h
  obtain ⟨⟨S, hS_pos, _, hPP_Z, _, _, _⟩, _, _⟩ := proportional_prefix_lemma_P0 h
  change e + 3 ≤ m₃ at hm₃_ge
  change 3 * v₅ ≤ m₃ at hv5_le
  change 3 ≤ e at he_ge3
  change k ∣ (10 ^ e + 1) * 10 ^ m₃ at hk_dvd
  change (k / 2 ^ v₂) % 4 = 3 at hodd_k_mod4
  have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd h.b₃_pos hb_dvd) h.b₁_pos
  have hk_ne : k ≠ 0 := Nat.ne_of_gt hk_pos
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp5 : Nat.Prime 5 := by decide
  have h25_dvd : 2 ^ v₂ * 5 ^ v₅ ∣ k :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow v₂ v₅ (by decide))
      (Nat.ordProj_dvd k 2) (Nat.ordProj_dvd k 5)
  have hk_eq : k = 2 ^ v₂ * 5 ^ v₅ * k₀ := (Nat.mul_div_cancel' h25_dvd).symm
  have hk0_pos : 0 < k₀ := Nat.div_pos (Nat.le_of_dvd hk_pos h25_dvd) (by positivity)
  have hk0_ne : k₀ ≠ 0 := Nat.ne_of_gt hk0_pos
  have hk0_not2 : ¬ 2 ∣ k₀ := by
    intro h2
    rcases h2 with ⟨r, hr⟩
    have hpow : 2 ^ (v₂ + 1) ∣ k := ⟨5 ^ v₅ * r, by rw [hk_eq, hr, pow_succ]; ring⟩
    have := (hp2.pow_dvd_iff_le_factorization hk_ne).mp hpow
    omega
  have hk0_not5 : ¬ 5 ∣ k₀ := by
    intro h5
    rcases h5 with ⟨r, hr⟩
    have hpow : 5 ^ (v₅ + 1) ∣ k := ⟨2 ^ v₂ * r, by rw [hk_eq, hr, pow_succ]; ring⟩
    have := (hp5.pow_dvd_iff_le_factorization hk_ne).mp hpow
    omega
  have hk0_cop10 : Nat.Coprime k₀ 10 := by
    have hc2 : Nat.Coprime k₀ 2 := (hp2.coprime_iff_not_dvd.mpr hk0_not2).symm
    have hc5 : Nat.Coprime k₀ 5 := (hp5.coprime_iff_not_dvd.mpr hk0_not5).symm
    exact hc2.mul_right hc5
  have hk0_dvd : k₀ ∣ 10 ^ e + 1 := by
    have hd : k₀ ∣ (10 ^ e + 1) * 10 ^ m₃ := dvd_trans ⟨2 ^ v₂ * 5 ^ v₅, by rw [hk_eq]; ring⟩ hk_dvd
    exact (hk0_cop10.pow_right m₃).dvd_of_dvd_mul_right hd
  have hk0_mod4 : k₀ % 4 = 3 := by
    have hodd_eq : k / 2 ^ v₂ = 5 ^ v₅ * k₀ := by
      have h1 : 2 ^ v₂ * (k / 2 ^ v₂) = 2 ^ v₂ * (5 ^ v₅ * k₀) := by
        rw [Nat.mul_div_cancel' (Nat.ordProj_dvd k 2), hk_eq]; ring
      exact mul_left_cancel₀ (by positivity) h1
    rw [hodd_eq, Nat.mul_mod, pp5_pow5_mod4 v₅, one_mul, Nat.mod_mod] at hodd_k_mod4
    exact hodd_k_mod4
  -- Now 5-adic valuation of S² = T₁ - T₂
  set n₃ := numDigits a₃
  set s₃ := n₃ - m₃
  set E := 10 ^ e
  set M := 10 ^ m₃
  set R := 10 ^ s₃
  have hbracket_gt : 2 * (E + 1) ^ 2 < R ^ 2 * (10 * E + 1) ^ 2 := by
    have hR1 : 1 ≤ R := Nat.one_le_pow _ _ (by decide)
    have hE1 : 1 ≤ E := Nat.one_le_pow _ _ (by decide)
    have h1 : 2 * (E + 1) ^ 2 < (10 * E + 1) ^ 2 := by nlinarith only [hE1]
    have hR2 : 1 ≤ R ^ 2 := Nat.one_le_pow _ _ hR1
    have h2 : (10 * E + 1) ^ 2 ≤ R ^ 2 * (10 * E + 1) ^ 2 :=
      le_mul_of_one_le_left (by positivity) hR2
    omega
  set B₁ := R ^ 2 * (10 * E + 1) ^ 2 - 2 * (E + 1) ^ 2
  set T₁ := M ^ 2 * B₁
  set T₂ := 4 * k * (E + 1) * M
  have hS_nat : S ^ 2 + T₂ = T₁ := by
    have hZ : ((S ^ 2 + T₂ : ℕ) : ℤ) = (T₁ : ℤ) := by
      dsimp [T₁, T₂, B₁]
      push_cast [Nat.cast_sub (le_of_lt hbracket_gt)]
      linarith only [hPP_Z]
    exact_mod_cast hZ
  have h5_not_B1 : ¬ 5 ∣ B₁ := by
    have hE5 : E % 5 = 0 := pp5_pow10_mod5 (by omega)
    by_cases hs : s₃ = 0
    · have hR1 : R = 1 := by dsimp [R]; rw [hs]; rfl
      have hmod : (R ^ 2 * (10 * E + 1) ^ 2) % 5 = 1 := by
        rw [hR1]; simp [Nat.mul_mod, Nat.pow_mod, Nat.add_mod, hE5]
      have hmod2 : (2 * (E + 1) ^ 2) % 5 = 2 := by
        simp [Nat.mul_mod, Nat.pow_mod, Nat.add_mod, hE5]
      have hB5 : B₁ % 5 = 4 := by
        have hadd : B₁ + 2 * (E + 1) ^ 2 = R ^ 2 * (10 * E + 1) ^ 2 := Nat.sub_add_cancel (le_of_lt hbracket_gt)
        have h := congrArg (· % 5) hadd
        rw [Nat.add_mod, hmod2, hmod] at h; omega
      omega
    · have hR5 : R % 5 = 0 := pp5_pow10_mod5 (by omega)
      have hmod : (R ^ 2 * (10 * E + 1) ^ 2) % 5 = 0 := by
        simp [Nat.mul_mod, Nat.pow_mod, hR5]
      have hmod2 : (2 * (E + 1) ^ 2) % 5 = 2 := by
        simp [Nat.mul_mod, Nat.pow_mod, Nat.add_mod, hE5]
      have hB5 : B₁ % 5 = 3 := by
        have hadd : B₁ + 2 * (E + 1) ^ 2 = R ^ 2 * (10 * E + 1) ^ 2 := Nat.sub_add_cancel (le_of_lt hbracket_gt)
        have h := congrArg (· % 5) hadd
        rw [Nat.add_mod, hmod2, hmod] at h; omega
      omega
  have hB1_ne : B₁ ≠ 0 := by omega
  have hv5_T1 : T₁.factorization 5 = 2 * m₃ := by
    dsimp [T₁]
    rw [Nat.factorization_mul (by positivity) hB1_ne, Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      pp5_fact_ten_pow 5 m₃ (Or.inr rfl), Nat.factorization_eq_zero_of_not_dvd h5_not_B1, add_zero]
  have h5_not_E1 : ¬ 5 ∣ E + 1 := by
    have hE5 : E % 5 = 0 := pp5_pow10_mod5 (by omega)
    omega
  have hv5_T2 : T₂.factorization 5 = m₃ + v₅ := by
    dsimp [T₂]
    have hre : 4 * k * (E + 1) * M = (4 * (E + 1)) * (k * M) := by ring
    rw [hre, Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul hk_ne (by positivity)]
    simp only [Finsupp.coe_add, Pi.add_apply]
    have h4E : (4 * (E + 1)).factorization 5 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      rcases hp5.dvd_mul.mp hd with h4 | hE
      · omega
      · exact h5_not_E1 hE
    rw [h4E, zero_add, pp5_fact_ten_pow 5 m₃ (Or.inr rfl)]
    omega
  have hv5_S2 : (S ^ 2).factorization 5 = m₃ + v₅ := by
    have hsub : S ^ 2 = T₁ - T₂ := by omega
    rw [hsub, pp5_fact_sub_of_lt hp5 (by positivity) (by positivity) (by omega) (by omega), hv5_T2]
  have hev_add : Even (m₃ + v₅) := by
    rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hv5_S2
    exact ⟨S.factorization 5, by omega⟩
  have hev_sub : Even (m₃ - v₅) := by
    rcases hev_add with ⟨r, hr⟩
    exact ⟨r - v₅, by omega⟩
  -- 5-adic unit lock: divide S² + T₂ = T₁ by 5^(m₃ + v₅)
  have hT1_div5 : 5 ∣ T₁ / 5 ^ (m₃ + v₅) := by
    have h1 : 5 ^ (m₃ + v₅ + 1) ∣ T₁ := (hp5.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega)
    rcases h1 with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have h2 : 5 ^ (m₃ + v₅) * (5 * q) = T₁ := by rw [hq, pow_succ]; ring
    rw [← h2, Nat.mul_div_cancel_left _ (by positivity)]
  have hT2_div : T₂ / 5 ^ (m₃ + v₅) = 4 * 2 ^ (m₃ + v₂) * k₀ * (E + 1) := by
    have h1 : 5 ^ (m₃ + v₅) * (4 * 2 ^ (m₃ + v₂) * k₀ * (E + 1)) = T₂ := by
      dsimp [T₂, M]
      rw [hk_eq, show (10 : ℕ) = 2 * 5 by decide, mul_pow, pow_add, pow_add]; ring
    rw [← h1, Nat.mul_div_cancel_left _ (by positivity)]
  set qS := S / 5 ^ ((m₃ + v₅) / 2)
  have hS_div : S ^ 2 / 5 ^ (m₃ + v₅) = qS ^ 2 := by
    have hdS : 5 ^ ((m₃ + v₅) / 2) ∣ S := by
      have h2v : 2 * S.factorization 5 = m₃ + v₅ := by
        rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hv5_S2; exact hv5_S2
      exact (hp5.pow_dvd_iff_le_factorization (Nat.ne_of_gt hS_pos)).mpr (by omega)
    have h1 : 5 ^ (m₃ + v₅) * qS ^ 2 = S ^ 2 := by
      have hS_eq : 5 ^ ((m₃ + v₅) / 2) * qS = S := Nat.mul_div_cancel' hdS
      rcases hev_add with ⟨r, hr⟩
      have hr2 : (m₃ + v₅) / 2 = r := by omega
      calc 5 ^ (m₃ + v₅) * qS ^ 2 = (5 ^ r) ^ 2 * qS ^ 2 := by rw [hr, pow_add]; ring
        _ = (5 ^ ((m₃ + v₅) / 2) * qS) ^ 2 := by rw [hr2]; ring
        _ = S ^ 2 := by rw [hS_eq]
    rw [← h1, Nat.mul_div_cancel_left _ (by positivity)]
  have hdiv_eq : qS ^ 2 + 4 * 2 ^ (m₃ + v₂) * k₀ * (E + 1) = T₁ / 5 ^ (m₃ + v₅) := by
    have h5p_S2 : 5 ^ (m₃ + v₅) ∣ S ^ 2 := (hp5.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega)
    have h5p_T2 : 5 ^ (m₃ + v₅) ∣ T₂ := (hp5.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega)
    have h5p_T1 : 5 ^ (m₃ + v₅) ∣ T₁ := (hp5.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega)
    have h1 : 5 ^ (m₃ + v₅) * (qS ^ 2 + 4 * 2 ^ (m₃ + v₂) * k₀ * (E + 1)) =
        5 ^ (m₃ + v₅) * (T₁ / 5 ^ (m₃ + v₅)) := by
      rw [mul_add, ← hS_div, ← hT2_div, Nat.mul_div_cancel' h5p_S2, Nat.mul_div_cancel' h5p_T2,
        Nat.mul_div_cancel' h5p_T1, hS_nat]
    exact mul_left_cancel₀ (by positivity) h1
  have hmod5 : qS ^ 2 % 5 = (2 ^ (m₃ + v₂) * k₀) % 5 := by
    have hE5 : E % 5 = 0 := pp5_pow10_mod5 (by omega)
    have h0 : (T₁ / 5 ^ (m₃ + v₅)) % 5 = 0 := Nat.mod_eq_zero_of_dvd hT1_div5
    have hre : 4 * 2 ^ (m₃ + v₂) * k₀ * (E + 1) = 4 * (2 ^ (m₃ + v₂) * k₀) * (E + 1) := by ring
    rw [hre] at hdiv_eq
    have h1 := congrArg (· % 5) hdiv_eq
    rw [h0, Nat.add_mod, Nat.mul_mod (4 * (2 ^ (m₃ + v₂) * k₀)), Nat.add_mod E 1, hE5,
      Nat.mul_mod 4] at h1
    simp only [Nat.mod_mod, zero_add] at h1
    omega
  -- Compute jacobiSym k₀ 5 from qS² ≡ 2^(m₃ + v₂) * k₀ (mod 5)
  have hqS_mod5 : qS ^ 2 % 5 = 1 ∨ qS ^ 2 % 5 = 4 := by
    have hne0 : qS ^ 2 % 5 ≠ 0 := by
      rw [hmod5]
      intro h0
      have hd5 : 5 ∣ 2 ^ (m₃ + v₂) * k₀ := Nat.dvd_of_mod_eq_zero h0
      rcases hp5.dvd_mul.mp hd5 with h2 | hk5
      · have := hp5.dvd_of_dvd_pow h2; omega
      · exact hk0_not5 hk5
    have : qS % 5 < 5 := Nat.mod_lt qS (by decide)
    have hsq : qS ^ 2 % 5 = (qS % 5) ^ 2 % 5 := by rw [Nat.pow_mod]
    rw [hsq] at hne0 ⊢
    interval_cases (qS % 5) <;> omega
  have h2pow5 : ∀ n : ℕ, (Even n → 2 ^ n % 5 = 1 ∨ 2 ^ n % 5 = 4) ∧
      (Odd n → 2 ^ n % 5 = 2 ∨ 2 ^ n % 5 = 3) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => Or.inl rfl, fun h => by exfalso; rcases h with ⟨r, hr⟩; omega⟩
    | succ n ih =>
      constructor
      · intro hev
        have hodd : Odd n := by rcases hev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
        rcases ih.2 hodd with h2 | h3
        · right; rw [pow_succ, Nat.mul_mod, h2]
        · left; rw [pow_succ, Nat.mul_mod, h3]
      · intro hodd
        have hev : Even n := by rcases hodd with ⟨r, hr⟩; exact ⟨r, by omega⟩
        rcases ih.1 hev with h1 | h4
        · left; rw [pow_succ, Nat.mul_mod, h1]
        · right; rw [pow_succ, Nat.mul_mod, h4]
  have hjac5 : jacobiSym (k₀ : ℤ) 5 = (-1) ^ (m₃ + v₂) := by
    have hk0_lt5 : k₀ % 5 < 5 := Nat.mod_lt k₀ (by decide)
    have hk0_ne0 : k₀ % 5 ≠ 0 := fun h0 => hk0_not5 (Nat.dvd_of_mod_eq_zero h0)
    have hjac_mod : jacobiSym (k₀ : ℤ) 5 = jacobiSym ((k₀ % 5 : ℕ) : ℤ) 5 := by
      rw [jacobiSym.mod_left]; norm_cast
    rw [hjac_mod]
    rcases Nat.even_or_odd (m₃ + v₂) with hev | hodd
    · have hsign : ((-1 : ℤ) ^ (m₃ + v₂)) = 1 := Even.neg_one_pow hev
      rw [hsign]
      have h2m := (h2pow5 (m₃ + v₂)).1 hev
      have hk14 : k₀ % 5 = 1 ∨ k₀ % 5 = 4 := by
        rw [Nat.mul_mod] at hmod5
        rcases h2m with h2 | h2 <;> rcases hqS_mod5 with hq | hq <;>
          · rw [h2, hq] at hmod5; omega
      rcases hk14 with h1 | h4
      · rw [h1]; simp
      · rw [h4, show ((4 : ℕ) : ℤ) = 2 * 2 by norm_num, jacobiSym.mul_left,
          jacobiSym.at_two (by decide : Odd 5)]; decide
    · have hsign : ((-1 : ℤ) ^ (m₃ + v₂)) = -1 := Odd.neg_one_pow hodd
      rw [hsign]
      have h2m := (h2pow5 (m₃ + v₂)).2 hodd
      have hk23 : k₀ % 5 = 2 ∨ k₀ % 5 = 3 := by
        rw [Nat.mul_mod] at hmod5
        rcases h2m with h2 | h2 <;> rcases hqS_mod5 with hq | hq <;>
          · rw [h2, hq] at hmod5; omega
      rcases hk23 with h2 | h3
      · rw [h2, show ((2 : ℕ) : ℤ) = 2 by rfl, jacobiSym.at_two (by decide : Odd 5)]; decide
      · rw [h3]
        have h35 : ((3 : ℕ) : ℤ) % ((5 : ℕ) : ℤ) = (-2 : ℤ) % ((5 : ℕ) : ℤ) := by norm_num
        rw [jacobiSym.mod_left ((3 : ℕ) : ℤ) 5, h35, ← jacobiSym.mod_left (-2 : ℤ) 5,
          show (-2 : ℤ) = (-1) * 2 by norm_num, jacobiSym.mul_left,
          jacobiSym.at_neg_one (by decide : Odd 5),
          jacobiSym.at_two (by decide : Odd 5)]; decide
  exact ⟨hk_eq, hk0_cop10, hk0_dvd, hk0_mod4, hev_add, hev_sub, hjac5⟩

/-! ### 3. Theorem P5 — 100% Zero-Computation Closure of Case A (ALL Odd `e ≥ 3 → ∞`) -/

/-- **Theorem P5 (100% Zero-Computation Closure of Case A)**:
No Base-10 coprime proportional-prefix solution `IsSolution a a a₃ b b b₃` lies in Case A
(`v₂(k) ≤ m₃ / 3`). -/
theorem proportional_prefix_caseA_false {a a₃ b b₃ : ℕ} (h : IsSolution a a a₃ b b b₃)
    (hcaseA : (b₃ / b).factorization 2 ≤ numDigits b₃ / 3) : False := by
  set e := numDigits b
  set m₃ := numDigits b₃
  set n₃ := numDigits a₃
  set s₃ := n₃ - m₃
  set k := b₃ / b
  set v₂ := k.factorization 2
  set v₅ := k.factorization 5
  set k₀ := k / (2 ^ v₂ * 5 ^ v₅)
  obtain ⟨hb_dvd, _, _⟩ := proportional_prefix_b_dvd_b3 h
  obtain ⟨_, hm₃_ge, _, _, hk_lo, hk_hi, _, h2_trich, _, _, _, _⟩ :=
    proportional_prefix_padic_and_odd_k_mod4 h
  obtain ⟨he_ge3, he_odd⟩ := proportional_prefix_odd_e_ge_three h
  obtain ⟨⟨S, hS_pos, _, hPP_Z, _, _, _⟩, _, _⟩ := proportional_prefix_lemma_P0 h
  obtain ⟨hk_eq, _, hk0_dvd, hk0_mod4, hev_m3v5, _, hjac5⟩ := pp_5adic_valuation_and_unit_lock h
  change e + 3 ≤ m₃ at hm₃_ge
  change 3 ≤ e at he_ge3
  change Odd e at he_odd
  change 10 ^ (m₃ - 1 - e) < k at hk_lo
  change 97 * k < 100 * 10 ^ (m₃ - 1 - e) at hk_hi
  change (v₂ = 0 ∧ Odd b ∧ Even m₃) ∨ (1 ≤ v₂ ∧ v₂ ≤ m₃ / 3 ∧ m₃ = 3 * v₂ + 2 * a.factorization 2) ∨
    (v₂ = m₃ - 1 ∧ m₃ + s₃ ≤ ((10 ^ e + 1) * 10 ^ m₃ / k + 2).factorization 2) at h2_trich
  change k = 2 ^ v₂ * 5 ^ v₅ * k₀ at hk_eq
  change k₀ ∣ 10 ^ e + 1 at hk0_dvd
  change k₀ % 4 = 3 at hk0_mod4
  change Even (m₃ + v₅) at hev_m3v5
  change jacobiSym (k₀ : ℤ) 5 = (-1) ^ (m₃ + v₂) at hjac5
  have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd h.b₃_pos hb_dvd) h.b₁_pos
  have hp2 : Nat.Prime 2 := Nat.prime_two
  -- Step 1: In Case A, `Even (m₃ + v₂)`, so `J(k₀ | 5) = +1`
  have hev_m3v2 : Even (m₃ + v₂) := by
    rcases h2_trich with ⟨hv0, _, hevm3⟩ | ⟨_, _, hm3_eq⟩ | ⟨hv_eq, _⟩
    · rw [hv0, add_zero]; exact hevm3
    · exact ⟨2 * v₂ + a.factorization 2, by omega⟩
    · omega
  have hjac5_pos : jacobiSym (k₀ : ℤ) 5 = 1 := by
    rw [hjac5]; exact Even.neg_one_pow hev_m3v2
  -- Step 2: 2-adic valuation gap Δ₂ ≥ 3 (after eliminating the sole boundary case (e,m₃,v₂,s₃)=(3,6,2,0))
  set E := 10 ^ e
  set M := 10 ^ m₃
  set R := 10 ^ s₃
  have hbracket_gt : 2 * (E + 1) ^ 2 < R ^ 2 * (10 * E + 1) ^ 2 := by
    have hR1 : 1 ≤ R := Nat.one_le_pow _ _ (by decide)
    have hE1 : 1 ≤ E := Nat.one_le_pow _ _ (by decide)
    have h1 : 2 * (E + 1) ^ 2 < (10 * E + 1) ^ 2 := by nlinarith only [hE1]
    have hR2 : 1 ≤ R ^ 2 := Nat.one_le_pow _ _ hR1
    have h2 : (10 * E + 1) ^ 2 ≤ R ^ 2 * (10 * E + 1) ^ 2 :=
      le_mul_of_one_le_left (by positivity) hR2
    omega
  set B₁ := R ^ 2 * (10 * E + 1) ^ 2 - 2 * (E + 1) ^ 2
  set T₁ := M ^ 2 * B₁
  set T₂ := 4 * k * (E + 1) * M
  have hS_nat : S ^ 2 + T₂ = T₁ := by
    have hZ : ((S ^ 2 + T₂ : ℕ) : ℤ) = (T₁ : ℤ) := by
      dsimp [T₁, T₂, B₁]
      push_cast [Nat.cast_sub (le_of_lt hbracket_gt)]
      linarith only [hPP_Z]
    exact_mod_cast hZ
  have hT1_ne : T₁ ≠ 0 := by
    have hB1_pos : 0 < B₁ := by omega
    positivity
  -- Sole boundary case (e, m₃, v₂, s₃) = (3, 6, 2, 0) ruled out by 100 < k < 104 and 4 ∣ k
  have hgap_ge3 : m₃ + v₂ + 5 ≤ T₁.factorization 2 := by
    have hB1_ne : B₁ ≠ 0 := by omega
    have hv2_M2 : (M ^ 2).factorization 2 = 2 * m₃ := by
      rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        pp5_fact_ten_pow 2 m₃ (Or.inl rfl)]
    have hv2_T1 : T₁.factorization 2 = 2 * m₃ + B₁.factorization 2 := by
      dsimp [T₁]
      rw [Nat.factorization_mul (by positivity) hB1_ne, Finsupp.coe_add, Pi.add_apply, hv2_M2]
    by_cases hm3_ge7 : 7 ≤ m₃
    · omega
    · have hm3_eq6 : m₃ = 6 := by omega
      have he_eq3 : e = 3 := by omega
      by_cases hv2_le1 : v₂ ≤ 1
      · omega
      · have hv2_eq2 : v₂ = 2 := by omega
        by_cases hs3_0 : s₃ = 0
        · -- Eliminate (e=3, m₃=6, v₂=2, s₃=0): 100 < k ∧ 97 * k < 10000 ⇒ k ∈ {101, 102, 103}, ¬ 4 ∣ k
          exfalso
          have hlo : 100 < k := by
            have := hk_lo
            rw [show m₃ - 1 - e = 2 by omega] at this
            norm_num at this; exact this
          have hhi : 97 * k < 10000 := by
            have := hk_hi
            rw [show m₃ - 1 - e = 2 by omega] at this
            norm_num at this; exact this
          have h4_dvd : 4 ∣ k := by
            have := Nat.ordProj_dvd k 2
            rw [show k.factorization 2 = 2 from hv2_eq2] at this
            norm_num at this; exact this
          omega
        · -- s₃ ≥ 1 ⇒ 2 ∣ R ⇒ 2 ∣ B₁ ⇒ B₁.factorization 2 ≥ 1
          have h2_R : 2 ∣ R := dvd_trans (by decide : 2 ∣ 10 ^ 1) (pow_dvd_pow 10 (by omega))
          have h2_B1 : 2 ∣ B₁ := by
            have hadd : B₁ + 2 * (E + 1) ^ 2 = R ^ 2 * (10 * E + 1) ^ 2 :=
              Nat.sub_add_cancel (le_of_lt hbracket_gt)
            have h2_lhs : 2 ∣ R ^ 2 * (10 * E + 1) ^ 2 :=
              dvd_mul_of_dvd_left (dvd_trans h2_R (dvd_pow_self R (by decide))) _
            have h2_sub : 2 ∣ 2 * (E + 1) ^ 2 := dvd_mul_right 2 _
            exact (Nat.dvd_add_left h2_sub).mp (hadd ▸ h2_lhs)
          have hB1_v2 : 1 ≤ B₁.factorization 2 :=
            (hp2.dvd_iff_one_le_factorization hB1_ne).mp h2_B1
          omega
  -- Step 3: 2-adic mod-8 lock gives k₀ % 8 = 7, hence J(2 | k₀) = +1
  have h2_not_E1 : ¬ 2 ∣ E + 1 := by
    have hE8 : E % 8 = 0 := pp5_pow10_mod8 he_ge3
    omega
  have hv2_T2 : T₂.factorization 2 = m₃ + v₂ + 2 := by
    dsimp [T₂]
    have hre : 4 * k * (E + 1) * M = (E + 1) * (4 * (k * M)) := by ring
    rw [hre, Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by decide) (by positivity),
      Nat.factorization_mul (Nat.ne_of_gt hk_pos) (by positivity)]
    simp only [Finsupp.coe_add, Pi.add_apply]
    have hE1_0 : (E + 1).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2_not_E1
    have h4_2 : (4 : ℕ).factorization 2 = 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, hp2.factorization_pow]; simp
    rw [hE1_0, h4_2, pp5_fact_ten_pow 2 m₃ (Or.inl rfl)]
    omega
  have hv2_S2 : (S ^ 2).factorization 2 = m₃ + v₂ + 2 := by
    have hsub : S ^ 2 = T₁ - T₂ := by omega
    rw [hsub, pp5_fact_sub_of_lt hp2 hT1_ne (by positivity) (by omega) (by omega), hv2_T2]
  have hT1_div8 : 8 ∣ T₁ / 2 ^ (m₃ + v₂ + 2) := by
    have h1 : 2 ^ (m₃ + v₂ + 2 + 3) ∣ T₁ :=
      (hp2.pow_dvd_iff_le_factorization hT1_ne).mpr (by omega)
    rcases h1 with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have h2 : 2 ^ (m₃ + v₂ + 2) * (8 * q) = T₁ := by
      rw [hq, pow_add]; norm_num; ring
    rw [← h2, Nat.mul_div_cancel_left _ (by positivity)]
  have hT2_div : T₂ / 2 ^ (m₃ + v₂ + 2) = 5 ^ (m₃ + v₅) * k₀ * (E + 1) := by
    have h1 : 2 ^ (m₃ + v₂ + 2) * (5 ^ (m₃ + v₅) * k₀ * (E + 1)) = T₂ := by
      dsimp [T₂, M]
      rw [hk_eq, show (10 : ℕ) = 2 * 5 by decide, mul_pow, pow_add, pow_add, pow_add]
      norm_num; ring
    rw [← h1, Nat.mul_div_cancel_left _ (by positivity)]
  set qS := S / 2 ^ ((m₃ + v₂ + 2) / 2)
  have hS_div : S ^ 2 / 2 ^ (m₃ + v₂ + 2) = qS ^ 2 := by
    have h2v : 2 * S.factorization 2 = m₃ + v₂ + 2 := by
      rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hv2_S2; exact hv2_S2
    have hdS : 2 ^ ((m₃ + v₂ + 2) / 2) ∣ S :=
      (hp2.pow_dvd_iff_le_factorization (Nat.ne_of_gt hS_pos)).mpr (by omega)
    have hS_eq : 2 ^ ((m₃ + v₂ + 2) / 2) * qS = S := Nat.mul_div_cancel' hdS
    rcases hev_m3v2 with ⟨r, hr⟩
    have h1 : 2 ^ (m₃ + v₂ + 2) * qS ^ 2 = S ^ 2 := by
      have hr2 : (m₃ + v₂ + 2) / 2 = r + 1 := by omega
      calc 2 ^ (m₃ + v₂ + 2) * qS ^ 2
          = (2 ^ (r + 1)) ^ 2 * qS ^ 2 := by
            rw [show m₃ + v₂ + 2 = (r + 1) + (r + 1) by omega, pow_add]; ring
        _ = (2 ^ ((m₃ + v₂ + 2) / 2) * qS) ^ 2 := by rw [hr2]; ring
        _ = S ^ 2 := by rw [hS_eq]
    rw [← h1, Nat.mul_div_cancel_left _ (by positivity)]
  have hdiv_eq : qS ^ 2 + 5 ^ (m₃ + v₅) * k₀ * (E + 1) = T₁ / 2 ^ (m₃ + v₂ + 2) := by
    have h2p_S2 : 2 ^ (m₃ + v₂ + 2) ∣ S ^ 2 := (hp2.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega)
    have h2p_T2 : 2 ^ (m₃ + v₂ + 2) ∣ T₂ := (hp2.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega)
    have h2p_T1 : 2 ^ (m₃ + v₂ + 2) ∣ T₁ := (hp2.pow_dvd_iff_le_factorization hT1_ne).mpr (by omega)
    have h1 : 2 ^ (m₃ + v₂ + 2) * (qS ^ 2 + 5 ^ (m₃ + v₅) * k₀ * (E + 1)) =
        2 ^ (m₃ + v₂ + 2) * (T₁ / 2 ^ (m₃ + v₂ + 2)) := by
      rw [mul_add, ← hS_div, ← hT2_div, Nat.mul_div_cancel' h2p_S2, Nat.mul_div_cancel' h2p_T2,
        Nat.mul_div_cancel' h2p_T1, hS_nat]
    exact mul_left_cancel₀ (by positivity) h1
  have hk0_mod8 : k₀ % 8 = 7 := by
    have h0 : (T₁ / 2 ^ (m₃ + v₂ + 2)) % 8 = 0 := Nat.mod_eq_zero_of_dvd hT1_div8
    have h58 : 5 ^ (m₃ + v₅) % 8 = 1 := pp5_pow5_even_mod8 hev_m3v5
    have hE8 : E % 8 = 0 := pp5_pow10_mod8 he_ge3
    have h1 := congrArg (· % 8) hdiv_eq
    rw [h0, Nat.add_mod, Nat.mul_mod (5 ^ (m₃ + v₅) * k₀), Nat.add_mod E 1, hE8,
      Nat.mul_mod (5 ^ (m₃ + v₅)), h58] at h1
    simp only [Nat.mod_mod, one_mul, zero_add] at h1
    have hqS_odd : qS % 2 = 1 := by
      have hk0_odd : k₀ % 2 = 1 := by omega
      have hq2 : qS ^ 2 % 2 = 1 := by omega
      rcases Nat.mod_two_eq_zero_or_one qS with hq0 | hq1
      · rw [Nat.pow_mod, hq0] at hq2; norm_num at hq2
      · exact hq1
    have hqS_sq8 : qS ^ 2 % 8 = 1 := by
      have hlt8 : qS % 8 < 8 := Nat.mod_lt qS (by decide)
      have hodd8 : (qS % 8) % 2 = 1 := by omega
      rw [Nat.pow_mod]
      interval_cases (qS % 8) <;> omega
    omega
  have hjac2_pos : jacobiSym 2 k₀ = 1 := by
    rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega))]
    rw [ZMod.χ₈_nat_mod_eight, hk0_mod8]; decide
  -- Step 4: Contradiction with Lemma P5.1
  have ⟨_, hprod_neg1⟩ := pp_jacobi_lock he_odd hk0_dvd hk0_mod4
  rw [hjac2_pos, hjac5_pos] at hprod_neg1
  norm_num at hprod_neg1

/-- **Corollary of Theorem P5 (`proportional_prefix_caseB_forced`)**:
Every Base-10 coprime proportional-prefix solution lies in **Case B**:
`v₂(k) = m₃ - 1` and `m₃ + s₃ ≤ v₂((10^e + 1) * 10^m₃ / k + 2)`. -/
theorem proportional_prefix_caseB_forced {a a₃ b b₃ : ℕ} (h : IsSolution a a a₃ b b b₃) :
    let e := numDigits b
    let m₃ := numDigits b₃
    let s₃ := numDigits a₃ - m₃
    let k := b₃ / b
    k.factorization 2 = m₃ - 1 ∧
    m₃ + s₃ ≤ ((10 ^ e + 1) * 10 ^ m₃ / k + 2).factorization 2 := by
  have ⟨_, _, _, _, _, _, _, h2_trich, _, _, _, _⟩ := proportional_prefix_padic_and_odd_k_mod4 h
  rcases h2_trich with ⟨hv0, _, _⟩ | ⟨_, hle, _⟩ | hcaseB
  · exact absurd (by omega) (proportional_prefix_caseA_false h)
  · exact absurd hle (proportional_prefix_caseA_false h)
  · exact hcaseB

/-! ### 4. Theorem P6 (Part I): Exact Structural Locks & Square-Splitting in Case B -/

/-- Sharp Archimedean upper bound on `k = b₃ / b` for all `e ≥ 3` (`250/247` for `e = 3`,
`5000/4949` for `e ≥ 5`). -/
private lemma pp6_sharp_k_upper {a a₃ b b₃ : ℕ} (h : IsSolution a a a₃ b b b₃) :
    let e := numDigits b
    let m₃ := numDigits b₃
    let k := b₃ / b
    247 * k < 250 * 10 ^ (m₃ - 1 - e) ∧
    (5 ≤ e → 4949 * k < 5000 * 10 ^ (m₃ - 1 - e)) := by
  set e := numDigits b
  set m₃ := numDigits b₃
  set n₃ := numDigits a₃
  set s₃ := n₃ - m₃
  set k := b₃ / b
  have ⟨hb_dvd, _, _⟩ := proportional_prefix_b_dvd_b3 h
  have ⟨hd_eq, hs3_le⟩ := proportional_prefix_d_eq_e_add_one_and_s3_nonneg h
  have ⟨_, hm₃_ge, _, hb_gt97, _, _, _, _, _, _, _, _⟩ := proportional_prefix_padic_and_odd_k_mod4 h
  have ⟨he_ge3, _⟩ := proportional_prefix_odd_e_ge_three h
  have hb₃_eq : b * k = b₃ := Nat.mul_div_cancel' hb_dvd
  have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd h.b₃_pos hb_dvd) h.b₁_pos
  set A := concat3 a a a₃
  set B := concat3 b b b₃
  have hA_eq : A = a * (10 ^ (e + 1) + 1) * 10 ^ n₃ + a₃ := by
    dsimp [A]; rw [concat3_eq, hd_eq]; ring
  have hB_eq : B = b * (10 ^ e + 1) * 10 ^ m₃ + b₃ := by
    dsimp [B]; rw [concat3_eq]; ring
  set x : ℚ := (a : ℚ) / (b : ℚ)
  set X : ℚ := (a₃ : ℚ) / (b₃ : ℚ)
  set Y : ℚ := (A : ℚ) / (B : ℚ)
  have hx_pos : 0 < x := div_pos (by exact_mod_cast h.a₁_pos) (by exact_mod_cast h.b₁_pos)
  have hX_pos : 0 < X := div_pos (by exact_mod_cast h.a₃_pos) (by exact_mod_cast h.b₃_pos)
  have hYsq : (Y / x) ^ 2 = 2 + (X / x) ^ 2 := by
    have h1 : Y ^ 2 = 2 * x ^ 2 + X ^ 2 := by have := h.eq_rat; linarith only [this]
    field_simp; linarith only [h1]
  have hpow_n3 : (10 : ℚ) ^ n₃ = (10 : ℚ) ^ m₃ * (10 : ℚ) ^ s₃ := by
    rw [← pow_add]; congr 1; omega
  have h10s_ge1 : (1 : ℚ) ≤ (10 : ℚ) ^ s₃ := by
    exact_mod_cast Nat.one_le_pow s₃ 10 (by decide)
  have ha_lo : (10 : ℚ) ^ e ≤ a := by
    have := ten_pow_numDigits_sub_one_le h.a₁_pos; rw [hd_eq] at this; exact_mod_cast this
  have ha₃_hi : (a₃ : ℚ) < (10 : ℚ) ^ n₃ := by exact_mod_cast lt_ten_pow_numDigits a₃
  have hb₃_lt : (b₃ : ℚ) < (10 : ℚ) ^ m₃ := by exact_mod_cast lt_ten_pow_numDigits b₃
  have hB_q_pos : (0 : ℚ) < B := by exact_mod_cast h.concat_b_pos
  have ha_q_pos : (0 : ℚ) < a := by exact_mod_cast h.a₁_pos
  have hb_q_pos : (0 : ℚ) < b := by exact_mod_cast h.b₁_pos
  have hk_q_pos : (0 : ℚ) < k := by exact_mod_cast hk_pos
  have h10m_pos : (0 : ℚ) < (10 : ℚ) ^ m₃ := by positivity
  have h10s_pos : (0 : ℚ) < (10 : ℚ) ^ s₃ := by positivity
  have hYx_eq : Y / x = (A : ℚ) * (b : ℚ) / ((B : ℚ) * (a : ℚ)) := by dsimp [Y, x]; field_simp
  have hXx_eq : X / x = (a₃ : ℚ) / ((k : ℚ) * (a : ℚ)) := by
    dsimp [X, x]; rw [← hb₃_eq]; push_cast
    have hb_ne : (b : ℚ) ≠ 0 := ne_of_gt hb_q_pos
    field_simp
  have hA_gt : (a : ℚ) * ((10 : ℚ) ^ (e + 1) + 1) * (10 : ℚ) ^ n₃ < (A : ℚ) := by
    have hA_q : (A : ℚ) = (a : ℚ) * ((10 : ℚ) ^ (e + 1) + 1) * (10 : ℚ) ^ n₃ + (a₃ : ℚ) := by
      exact_mod_cast hA_eq
    have ha₃_q : (0 : ℚ) < a₃ := by exact_mod_cast h.a₃_pos
    linarith only [hA_q, ha₃_q]
  have hB_q : (B : ℚ) = (b : ℚ) * ((10 : ℚ) ^ e + 1) * (10 : ℚ) ^ m₃ + (b₃ : ℚ) := by
    exact_mod_cast hB_eq
  have hb_gt97_q : (97 : ℚ) * (10 : ℚ) ^ e < 100 * (b : ℚ) := by exact_mod_cast hb_gt97
  -- Helper: from `c * 10^s₃ < X / x`, deduce `c * 10 * k < 100 * 10^(m₃ - 1 - e)`
  have hfrom_Xx : ∀ (p q : ℕ), 0 < q → ((p : ℚ) / q) * (10 : ℚ) ^ s₃ < X / x →
      p * k < q * 10 * 10 ^ (m₃ - 1 - e) := by
    intro p q hq_pos hXx
    have hraw : p * k * 10 ^ (e + 1) < q * 10 * 10 ^ m₃ := by
      have hq : (p : ℚ) * (k : ℚ) * (10 : ℚ) ^ (e + 1) < (q : ℚ) * 10 * (10 : ℚ) ^ m₃ := by
        rw [hXx_eq, lt_div_iff₀ (mul_pos hk_q_pos ha_q_pos)] at hXx
        have hq_q : (0 : ℚ) < q := by exact_mod_cast hq_pos
        have h1 : ((p : ℚ) / q) * (10 : ℚ) ^ s₃ * ((k : ℚ) * (10 : ℚ) ^ e) <
            (10 : ℚ) ^ m₃ * (10 : ℚ) ^ s₃ := by
          have hka : (k : ℚ) * (10 : ℚ) ^ e ≤ (k : ℚ) * (a : ℚ) := by
            exact mul_le_mul_of_nonneg_left ha_lo (le_of_lt hk_q_pos)
          have hcoef : (0 : ℚ) ≤ ((p : ℚ) / q) * (10 : ℚ) ^ s₃ := by positivity
          have hmul := mul_le_mul_of_nonneg_left hka hcoef
          have h3 : (a₃ : ℚ) < (10 : ℚ) ^ m₃ * (10 : ℚ) ^ s₃ := by rw [← hpow_n3]; exact ha₃_hi
          linarith only [hmul, hXx, h3]
        have h2 : ((p : ℚ) / q) * ((k : ℚ) * (10 : ℚ) ^ e) < (10 : ℚ) ^ m₃ := by
          nlinarith only [h1, h10s_pos]
        have h3 : (p : ℚ) * ((k : ℚ) * (10 : ℚ) ^ e) < (q : ℚ) * (10 : ℚ) ^ m₃ := by
          have := mul_lt_mul_of_pos_right h2 hq_q
          field_simp at this
          linarith only [this]
        rw [pow_succ]; linarith only [h3]
      exact_mod_cast hq
    have hpow : 10 ^ (m₃ - 1 - e) * 10 ^ (e + 1) = 10 ^ m₃ := by
      rw [← pow_add]; congr 1; omega
    have hmul : (p * k) * 10 ^ (e + 1) < (q * 10 * 10 ^ (m₃ - 1 - e)) * 10 ^ (e + 1) := by
      calc (p * k) * 10 ^ (e + 1) = p * k * 10 ^ (e + 1) := by ring
        _ < q * 10 * 10 ^ m₃ := hraw
        _ = (q * 10 * 10 ^ (m₃ - 1 - e)) * 10 ^ (e + 1) := by rw [← hpow]; ring
    exact lt_of_mul_lt_mul_right hmul (Nat.zero_le _)
  constructor
  · -- e ≥ 3: b > 970, Y/x > 9.99 * 10^s₃, X/x > (247/25) * 10^s₃
    have h10e_ge : (1000 : ℚ) ≤ (10 : ℚ) ^ e := by
      exact_mod_cast (show 10 ^ 3 ≤ 10 ^ e from Nat.pow_le_pow_right (by decide) he_ge3)
    have hb_ge970 : (970 : ℚ) < b := by linarith only [hb_gt97_q, h10e_ge]
    have hB_lt : (B : ℚ) < (b : ℚ) * ((10 : ℚ) ^ e + 1 + 1 / 970) * (10 : ℚ) ^ m₃ := by
      have h1 : (1 : ℚ) < (b : ℚ) / 970 := by linarith only [hb_ge970]
      have h2 : (b₃ : ℚ) < ((b : ℚ) / 970) * (10 : ℚ) ^ m₃ := by
        nlinarith only [hb₃_lt, h1, h10m_pos]
      nlinarith only [hB_q, h2]
    have hYx : ((999 : ℚ) / 100) * (10 : ℚ) ^ s₃ < Y / x := by
      have hratio : ((999 : ℚ) / 100) * ((10 : ℚ) ^ e + 1 + 1 / 970) < (10 : ℚ) ^ (e + 1) + 1 := by
        rw [pow_succ]; linarith only [h10e_ge]
      rw [hYx_eq, lt_div_iff₀ (mul_pos hB_q_pos ha_q_pos)]
      calc ((999 : ℚ) / 100) * (10 : ℚ) ^ s₃ * ((B : ℚ) * (a : ℚ))
          < ((999 : ℚ) / 100) * (10 : ℚ) ^ s₃ *
              (((b : ℚ) * ((10 : ℚ) ^ e + 1 + 1 / 970) * (10 : ℚ) ^ m₃) * (a : ℚ)) := by gcongr
        _ < ((a : ℚ) * ((10 : ℚ) ^ (e + 1) + 1) * (10 : ℚ) ^ n₃) * (b : ℚ) := by
            rw [hpow_n3]
            have hpos : (0 : ℚ) < (a : ℚ) * (b : ℚ) * (10 : ℚ) ^ m₃ * (10 : ℚ) ^ s₃ := by positivity
            nlinarith only [hratio, hpos]
        _ < (A : ℚ) * (b : ℚ) := by gcongr
    have hXx : ((247 : ℚ) / 25) * (10 : ℚ) ^ s₃ < X / x := by
      have h1 : (((999 : ℚ) / 100) * (10 : ℚ) ^ s₃) ^ 2 < (Y / x) ^ 2 := by
        nlinarith only [hYx, h10s_pos]
      have h2 : (((247 : ℚ) / 25) * (10 : ℚ) ^ s₃) ^ 2 < (X / x) ^ 2 := by
        have hsq : (1 : ℚ) ≤ ((10 : ℚ) ^ s₃) ^ 2 := by nlinarith only [h10s_ge1]
        nlinarith only [h1, hYsq, hsq]
      nlinarith only [h2, div_pos hX_pos hx_pos, h10s_pos]
    simpa using hfrom_Xx 247 25 (by decide) hXx
  · -- e ≥ 5: b > 97000, Y/x > 9.9999 * 10^s₃, X/x > (4949/500) * 10^s₃
    intro he5
    have h10e_ge : (100000 : ℚ) ≤ (10 : ℚ) ^ e := by
      exact_mod_cast (show 10 ^ 5 ≤ 10 ^ e from Nat.pow_le_pow_right (by decide) he5)
    have hb_ge97k : (97000 : ℚ) < b := by linarith only [hb_gt97_q, h10e_ge]
    have hB_lt : (B : ℚ) < (b : ℚ) * ((10 : ℚ) ^ e + 1 + 1 / 97000) * (10 : ℚ) ^ m₃ := by
      have h1 : (1 : ℚ) < (b : ℚ) / 97000 := by linarith only [hb_ge97k]
      have h2 : (b₃ : ℚ) < ((b : ℚ) / 97000) * (10 : ℚ) ^ m₃ := by
        nlinarith only [hb₃_lt, h1, h10m_pos]
      nlinarith only [hB_q, h2]
    have hYx : ((99999 : ℚ) / 10000) * (10 : ℚ) ^ s₃ < Y / x := by
      have hratio : ((99999 : ℚ) / 10000) * ((10 : ℚ) ^ e + 1 + 1 / 97000) < (10 : ℚ) ^ (e + 1) + 1 := by
        rw [pow_succ]; linarith only [h10e_ge]
      rw [hYx_eq, lt_div_iff₀ (mul_pos hB_q_pos ha_q_pos)]
      calc ((99999 : ℚ) / 10000) * (10 : ℚ) ^ s₃ * ((B : ℚ) * (a : ℚ))
          < ((99999 : ℚ) / 10000) * (10 : ℚ) ^ s₃ *
              (((b : ℚ) * ((10 : ℚ) ^ e + 1 + 1 / 97000) * (10 : ℚ) ^ m₃) * (a : ℚ)) := by gcongr
        _ < ((a : ℚ) * ((10 : ℚ) ^ (e + 1) + 1) * (10 : ℚ) ^ n₃) * (b : ℚ) := by
            rw [hpow_n3]
            have hpos : (0 : ℚ) < (a : ℚ) * (b : ℚ) * (10 : ℚ) ^ m₃ * (10 : ℚ) ^ s₃ := by positivity
            nlinarith only [hratio, hpos]
        _ < (A : ℚ) * (b : ℚ) := by gcongr
    have hXx : ((4949 : ℚ) / 500) * (10 : ℚ) ^ s₃ < X / x := by
      have h1 : (((99999 : ℚ) / 10000) * (10 : ℚ) ^ s₃) ^ 2 < (Y / x) ^ 2 := by
        nlinarith only [hYx, h10s_pos]
      have h2 : (((4949 : ℚ) / 500) * (10 : ℚ) ^ s₃) ^ 2 < (X / x) ^ 2 := by
        have hsq : (1 : ℚ) ≤ ((10 : ℚ) ^ s₃) ^ 2 := by nlinarith only [h10s_ge1]
        nlinarith only [h1, hYsq, hsq]
      nlinarith only [h2, div_pos hX_pos hx_pos, h10s_pos]
    simpa using hfrom_Xx 4949 500 (by decide) hXx

/-- **Theorem P6 (Part I, Items 1–4 — Exact Structural Locks in Case B)**:
Every Base-10 coprime proportional-prefix solution `IsSolution a a a₃ b b b₃` satisfies:
1. **Mod-40 & Parity Locks**: `N := m₃ - v₅` even (`4 ≤ N`), `J(k₀ | 5) = -1`, `k₀ ≡ t₀ ≡ 7 (mod 8)`,
   `{k₀ % 40, t₀ % 40} = {7, 23}` (hence `7 ≤ k₀, t₀`).
2. **Exact `5`-adic & `2`-adic Valuations of `ã = a / gcd(a, a₃)`**:
   `v₅(ã) = (m₃ - 3 v₅) / 2` (exact), `v₂(ã) = v₂(a)` (exact), and `3 v₅ < m₃ → ¬ 5 ∣ b`.
3. **Exact Archimedean Window**:
   `5^(N - 1) < E * k₀ < C_e * 5^(N - 1)` (`C_3 = 250/247`, `C_e = 5000/4949` for `e ≥ 5`),
   and `(5 / C_e) * E(E + 1) < 5^N * t₀ < 5 * E(E + 1)`.
4. **Exact `2`-Adic Locks**:
   With `M₂ := m₃ + s₃ - 1 + v₂(a)` and `q_B := (5^N * t₀ + 1) / 2^M₂`:
   `v₂(5^N * t₀ + 1) = M₂ ≥ m₃ - 1 ≥ N - 1`, `Odd q_B`, and `v₂(5^N + k₀) = e` (exact!). -/
private lemma pp5_v2_pow10 (n : ℕ) : (10 ^ n).factorization 2 = n := by
  rw [show (10 : ℕ) = 2 * 5 by rfl, mul_pow,
    Nat.factorization_mul (by positivity) (by positivity),
    Finsupp.add_apply, (by decide : Nat.Prime 2).factorization_pow,
    (by decide : Nat.Prime 5).factorization_pow,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide), add_zero]

private lemma pp5_v5_pow10 (n : ℕ) : (10 ^ n).factorization 5 = n := by
  rw [show (10 : ℕ) = 2 * 5 by rfl, mul_pow,
    Nat.factorization_mul (by positivity) (by positivity),
    Finsupp.add_apply, (by decide : Nat.Prime 2).factorization_pow,
    (by decide : Nat.Prime 5).factorization_pow,
    Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_same, zero_add]

private lemma pp5_val_add_of_lt {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (hlt : a.factorization p < b.factorization p) : (a + b).factorization p = a.factorization p := by
  have hab : a + b ≠ 0 := by omega
  set v := a.factorization p
  have hpa : p ^ v ∣ a := Nat.ordProj_dvd a p
  have hpb : p ^ (v + 1) ∣ b := (hp.pow_dvd_iff_le_factorization hb).mpr (by omega)
  have hpb' : p ^ v ∣ b := dvd_trans (pow_dvd_pow p (Nat.le_succ v)) hpb
  have hle : v ≤ (a + b).factorization p :=
    (hp.pow_dvd_iff_le_factorization hab).mp (dvd_add hpa hpb')
  have hlt' : (a + b).factorization p < v + 1 := by
    by_contra hge; push Not at hge
    have hpab : p ^ (v + 1) ∣ a + b := (hp.pow_dvd_iff_le_factorization hab).mpr hge
    have hpa1 : p ^ (v + 1) ∣ a := (Nat.dvd_add_left hpb).mp hpab
    have := (hp.pow_dvd_iff_le_factorization ha).mp hpa1
    omega
  omega

private lemma pp6_arith_v2_lt (xm xs xe xa : ℕ) (h1 : xe + 3 ≤ xm) (h2 : 3 ≤ xe) (h3 : 2 * xs < xe) :
    xm + xs + xa < 2 * xm - 2 + 2 * xa := by omega

private lemma pp6_arith_h2exp (xm xs xv xe : ℕ) (h1 : xe + 3 ≤ xm) (h2 : 3 ≤ xe) (h3 : 2 * xs < xe) :
    (xm + xs - 1 + xv + 1) + (xm - xs - 2 + xv) = 2 + 2 * (xm - 2 + xv) := by omega

private lemma pp6_arith_h5exp (xm xv xs xr : ℕ) (h1 : 3 * xv ≤ xm) (h2 : xm - xv = xr + xr) :
    (xm - xv) + ((xm - xv) / 2 + xs) = xm + xs + (xm - 3 * xv) / 2 := by omega

private lemma pp6_arith_h2exp_U (xm xs xv xe : ℕ) (h1 : xe + 3 ≤ xm) (h2 : 3 ≤ xe) :
    xm + xs - 1 + xv + 1 = xm + xs + xv := by omega

private lemma pp6_arith_e_lt_M2 (xe xm xs xa : ℕ) (h1 : xe + 3 ≤ xm) :
    xe < xm + xs - 1 + xa := by omega

private lemma pp6_arith_m3_le_M2 (xm xs xa : ℕ) :
    xm - 1 ≤ xm + xs - 1 + xa := by omega

private lemma pp6_arith_N_le_M2 (xm xv xs xa : ℕ) :
    xm - xv - 1 ≤ xm + xs - 1 + xa := by omega

private lemma pp6_arith_hexp3 (xm xs xv xe : ℕ) (h1 : xe + 3 ≤ xm) (h2 : 3 ≤ xe) (h3 : 2 * xs < xe) :
    3 ≤ xm - xs - 2 + xv := by omega

set_option maxHeartbeats 600000 in
theorem proportional_prefix_caseB_locks {a a₃ b b₃ : ℕ} (h : IsSolution a a a₃ b b b₃) :
    let e := numDigits b
    let m₃ := numDigits b₃
    let n₃ := numDigits a₃
    let s₃ := n₃ - m₃
    let k := b₃ / b
    let v₅ := k.factorization 5
    let k₀ := k / (2 ^ (m₃ - 1) * 5 ^ v₅)
    let E := 10 ^ e
    let t₀ := (E + 1) / k₀
    let N := m₃ - v₅
    let g := Nat.gcd a a₃
    let a_red := a / g
    let M₂ := m₃ + s₃ - 1 + a.factorization 2
    let q_B := (5 ^ N * t₀ + 1) / 2 ^ M₂
    -- (1) Mod-40 & Parity Locks
    (k = 2 ^ (m₃ - 1) * 5 ^ v₅ * k₀ ∧ k₀ * t₀ = E + 1 ∧ Even N ∧ 4 ≤ N ∧
      jacobiSym (k₀ : ℤ) 5 = -1 ∧ k₀ % 8 = 7 ∧ t₀ % 8 = 7 ∧
      ((k₀ % 40 = 7 ∧ t₀ % 40 = 23) ∨ (k₀ % 40 = 23 ∧ t₀ % 40 = 7)) ∧
      7 ≤ k₀ ∧ 7 ≤ t₀) ∧
    -- (2) Exact 5-adic & 2-adic Valuations of ã
    (a_red.factorization 5 = (m₃ - 3 * v₅) / 2 ∧ 2 * a_red.factorization 5 = m₃ - 3 * v₅ ∧
      a_red.factorization 2 = a.factorization 2 ∧ (3 * v₅ < m₃ → ¬ 5 ∣ b)) ∧
    -- (3) Exact Archimedean Window
    (5 ^ (N - 1) < E * k₀ ∧ 247 * (E * k₀) < 250 * 5 ^ (N - 1) ∧
      (5 ≤ e → 4949 * (E * k₀) < 5000 * 5 ^ (N - 1)) ∧
      247 * (5 * E * (E + 1)) < 250 * (5 ^ N * t₀) ∧
      (5 ≤ e → 4949 * (5 * E * (E + 1)) < 5000 * (5 ^ N * t₀)) ∧
      5 ^ N * t₀ < 5 * E * (E + 1)) ∧
    -- (4) Exact 2-Adic Locks
    ((5 ^ N * t₀ + 1).factorization 2 = M₂ ∧ m₃ - 1 ≤ M₂ ∧ N - 1 ≤ M₂ ∧
      Odd q_B ∧ 2 ^ M₂ * q_B = 5 ^ N * t₀ + 1 ∧ (5 ^ N + k₀).factorization 2 = e) := by
  set e := numDigits b
  set m₃ := numDigits b₃
  set n₃ := numDigits a₃
  set s₃ := n₃ - m₃
  set k := b₃ / b
  set v₅ := k.factorization 5
  set k₀ := k / (2 ^ (m₃ - 1) * 5 ^ v₅)
  set E := 10 ^ e
  set M := 10 ^ m₃
  set R := 10 ^ s₃
  set t := (E + 1) * M / k
  set U := (10 * E + 1) * M * R
  set t₀ := (E + 1) / k₀
  set N := m₃ - v₅
  set g := Nat.gcd a a₃
  set H := sphereH a a a₃ b b b₃
  set H_red := H / g
  set a_red := a / g
  set a3_red := a₃ / g
  set M₂ := m₃ + s₃ - 1 + a.factorization 2
  set q_B := (5 ^ N * t₀ + 1) / 2 ^ M₂
  have ⟨hb_dvd, hk_dvd, _⟩ := proportional_prefix_b_dvd_b3 h
  have ⟨_, hm₃_ge, hs3_lt, _, hk_lo, _, ⟨_, hv5_le, _⟩, _, _, _, _, _⟩ :=
    proportional_prefix_padic_and_odd_k_mod4 h
  have ⟨he_ge3, he_odd⟩ := proportional_prefix_odd_e_ge_three h
  have ⟨hv2_caseB, _⟩ := proportional_prefix_caseB_forced h
  change e + 3 ≤ m₃ at hm₃_ge
  change 3 * v₅ ≤ m₃ at hv5_le
  change 3 ≤ e at he_ge3
  change k.factorization 2 = m₃ - 1 at hv2_caseB
  have ⟨hk_eq_raw, hk0_cop10_raw, hk0_dvd_raw, hk0_mod4_raw, _, hev_N, hjac5_raw⟩ :=
    pp_5adic_valuation_and_unit_lock h
  change k = 2 ^ k.factorization 2 * 5 ^ v₅ * (k / (2 ^ k.factorization 2 * 5 ^ v₅)) at hk_eq_raw
  change Nat.Coprime (k / (2 ^ k.factorization 2 * 5 ^ v₅)) 10 at hk0_cop10_raw
  change k / (2 ^ k.factorization 2 * 5 ^ v₅) ∣ E + 1 at hk0_dvd_raw
  change k / (2 ^ k.factorization 2 * 5 ^ v₅) % 4 = 3 at hk0_mod4_raw
  change Even N at hev_N
  change jacobiSym ((k / (2 ^ k.factorization 2 * 5 ^ v₅) : ℕ) : ℤ) 5 =
    (-1 : ℤ) ^ (m₃ + k.factorization 2) at hjac5_raw
  have hk0_eq : k / (2 ^ k.factorization 2 * 5 ^ v₅) = k₀ := by rw [hv2_caseB]
  have hk_eq : k = 2 ^ (m₃ - 1) * 5 ^ v₅ * k₀ := by simpa [hv2_caseB, hk0_eq] using hk_eq_raw
  have hk0_cop10 : Nat.Coprime k₀ 10 := by simpa [hk0_eq] using hk0_cop10_raw
  have hk0_dvd : k₀ ∣ E + 1 := by simpa [hk0_eq] using hk0_dvd_raw
  have hk0_mod4 : k₀ % 4 = 3 := by simpa [hk0_eq] using hk0_mod4_raw
  have hjac5 : jacobiSym (k₀ : ℤ) 5 = -1 := by
    rw [hv2_caseB] at hjac5_raw
    change jacobiSym (k₀ : ℤ) 5 = (-1 : ℤ) ^ (m₃ + (m₃ - 1)) at hjac5_raw
    rw [hjac5_raw]
    exact Odd.neg_one_pow ⟨m₃ - 1, by omega⟩
  have hk0_t0 : k₀ * t₀ = E + 1 := Nat.mul_div_cancel' hk0_dvd
  have hN_ge4 : 4 ≤ N := by omega
  have hk0_odd : Odd k₀ := Nat.odd_iff.mpr (by omega)
  -- (1) Mod-40 & Parity Locks
  have hk0_mod8 : k₀ % 8 = 7 := by
    have ⟨_, hprod⟩ := pp_jacobi_lock he_odd hk0_dvd hk0_mod4
    rw [hjac5] at hprod
    have hjac2 : jacobiSym 2 k₀ = 1 := by omega
    rw [jacobiSym.at_two hk0_odd, ZMod.χ₈_nat_mod_eight] at hjac2
    have hlt8 : k₀ % 8 < 8 := Nat.mod_lt k₀ (by decide)
    interval_cases h8 : k₀ % 8 <;> first | omega | (norm_num [ZMod.χ₈] at hjac2)
  have hk0_mod5 : k₀ % 5 = 2 ∨ k₀ % 5 = 3 := by
    have hnot5 : ¬ 5 ∣ k₀ := by
      intro h5
      have : 5 ∣ Nat.gcd k₀ 10 := Nat.dvd_gcd h5 (by decide)
      rw [hk0_cop10.gcd_eq_one] at this; omega
    have hlt5 : k₀ % 5 < 5 := Nat.mod_lt k₀ (by decide)
    have hne0 : k₀ % 5 ≠ 0 := by omega
    have hjac_mod : jacobiSym (k₀ : ℤ) 5 = jacobiSym ((k₀ % 5 : ℕ) : ℤ) 5 := by
      rw [jacobiSym.mod_left (k₀ : ℤ) 5]; norm_cast
    rw [hjac_mod] at hjac5
    interval_cases h5 : k₀ % 5
    · omega
    · simp at hjac5
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rw [show ((4 : ℕ) : ℤ) = 2 * 2 by norm_num, jacobiSym.mul_left,
        jacobiSym.at_two (by decide : Odd 5)] at hjac5; norm_num at hjac5
  have hE_mod40 : E % 40 = 0 := by
    have hpow : E = 10 ^ 3 * 10 ^ (e - 3) := by
      change 10 ^ e = 10 ^ 3 * 10 ^ (e - 3); rw [← pow_add]; congr 1; omega
    rw [hpow, show 10 ^ 3 = 40 * 25 by decide]; omega
  have hmod40 : (k₀ % 40 = 7 ∧ t₀ % 40 = 23) ∨ (k₀ % 40 = 23 ∧ t₀ % 40 = 7) := by
    have hprod40 : (k₀ % 40 * (t₀ % 40)) % 40 = 1 := by
      rw [← Nat.mul_mod, hk0_t0]; omega
    have hk40 : k₀ % 40 = 7 ∨ k₀ % 40 = 23 := by omega
    rcases hk40 with h7 | h23
    · left; refine ⟨h7, ?_⟩
      rw [h7] at hprod40; omega
    · right; refine ⟨h23, ?_⟩
      rw [h23] at hprod40; omega
  have ht0_mod8 : t₀ % 8 = 7 := by rcases hmod40 with ⟨_, h23⟩ | ⟨_, h7⟩ <;> omega
  have hk0_ge7 : 7 ≤ k₀ := by
    have := Nat.mod_le k₀ 40; rcases hmod40 with ⟨h7, _⟩ | ⟨h23, _⟩ <;> omega
  have ht0_ge7 : 7 ≤ t₀ := by
    have := Nat.mod_le t₀ 40; rcases hmod40 with ⟨_, h23⟩ | ⟨_, h7⟩ <;> omega
  have ht0_odd : Odd t₀ := Nat.odd_iff.mpr (by omega)
  have ht0_not5 : ¬ 5 ∣ t₀ := by
    intro h5; rcases h5 with ⟨r, hr⟩; rcases hmod40 with ⟨_, h23⟩ | ⟨_, h7⟩ <;> omega
  -- Express t = 2 * 5^N * t₀
  have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd h.b₃_pos hb_dvd) h.b₁_pos
  have ht_eq : t = 2 * 5 ^ N * t₀ := by
    have hkt : k * t = (E + 1) * M := Nat.mul_div_cancel' hk_dvd
    have h1 : k * t = k * (2 * 5 ^ N * t₀) := by
      rw [hkt, hk_eq, ← hk0_t0]
      have hM : M = 2 ^ m₃ * 5 ^ m₃ := by dsimp [M]; rw [show (10 : ℕ) = 2 * 5 by decide, mul_pow]
      have h2m : 2 ^ m₃ = 2 ^ (m₃ - 1) * 2 := by rw [← pow_succ]; congr 1; omega
      have h5m : 5 ^ m₃ = 5 ^ v₅ * 5 ^ N := by rw [← pow_add]; congr 1; omega
      rw [hM, h2m, h5m]; ring
    exact mul_left_cancel₀ (Nat.ne_of_gt hk_pos) h1
  -- (2) Exact 5-adic & 2-adic Valuations of ã
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left a₃ h.a₁_pos
  have hg_a : g ∣ a := Nat.gcd_dvd_left a a₃
  have hg_a3 : g ∣ a₃ := Nat.gcd_dvd_right a a₃
  have ha_red_pos : 0 < a_red := Nat.div_pos (Nat.le_of_dvd h.a₁_pos hg_a) hg_pos
  have hv2_ared : a_red.factorization 2 = a.factorization 2 := by
    have h2_dvd_k : 2 ∣ k := by
      rw [hk_eq]
      have h2p : 2 ∣ 2 ^ (m₃ - 1) := dvd_pow_self 2 (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2p _) _
    have h2_dvd_b3 : 2 ∣ b₃ := dvd_trans h2_dvd_k (Nat.div_dvd_of_dvd hb_dvd)
    have h2_not_a3 : ¬ 2 ∣ a₃ := by
      intro h2a3
      have : 2 ∣ Nat.gcd a₃ b₃ := Nat.dvd_gcd h2a3 h2_dvd_b3
      rw [h.2.2.2.2.2.2.2.2.1.gcd_eq_one] at this; omega
    have h2_not_g : ¬ 2 ∣ g := fun h2g => h2_not_a3 (dvd_trans h2g hg_a3)
    have hg_v2 : g.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2_not_g
    have hmul : g * a_red = a := Nat.mul_div_cancel' hg_a
    have hfac := congrArg (fun n => n.factorization 2) hmul
    rw [Nat.factorization_mul (Nat.ne_of_gt hg_pos) (Nat.ne_of_gt ha_red_pos),
      Finsupp.add_apply, hg_v2, zero_add] at hfac
    exact hfac
  obtain ⟨_, ⟨_, hcop_red, hodd_Hred, hodd_a3red, _, hfac_red, hword_red⟩, _⟩ :=
    proportional_prefix_lemma_P0 h
  change Nat.Coprime H_red a3_red at hcop_red
  change Odd H_red at hodd_Hred
  change Odd a3_red at hodd_a3red
  change (H_red + a3_red) * (H_red - a3_red) = 2 * k ^ 2 * a_red ^ 2 at hfac_red
  change (t + 1) * H_red = U * a_red + a3_red at hword_red
  have hH_gt_a3 : a3_red < H_red := by
    by_contra hle; push Not at hle
    have h0 : H_red - a3_red = 0 := Nat.sub_eq_zero_of_le hle
    rw [h0, mul_zero] at hfac_red
    have hpos : 0 < 2 * k ^ 2 * a_red ^ 2 := by positivity
    omega
  have hHred_pos : 0 < H_red := Nat.zero_lt_of_lt hH_gt_a3
  have hdiff_pos : 0 < H_red - a3_red := Nat.sub_pos_of_lt hH_gt_a3
  have hsum_pos : 0 < H_red + a3_red := Nat.add_pos_left hHred_pos a3_red
  have hword_alt : t * H_red + (H_red - a3_red) = U * a_red := by
    rw [add_mul, one_mul] at hword_red; omega
  have hp5 : Nat.Prime 5 := by decide
  have hp2 : Nat.Prime 2 := by decide
  have h5_not_Hred : ¬ 5 ∣ H_red := by
    intro h5H
    have h5t : 5 ∣ t := by
      rw [ht_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) 2) _
    have h5U : 5 ∣ U := by
      dsimp [U, M]
      have h5M : 5 ∣ 10 ^ m₃ := dvd_trans (by decide : 5 ∣ 10) (dvd_pow_self 10 (by omega))
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h5M _) _
    have h5diff : 5 ∣ H_red - a3_red := by
      have hsub : H_red - a3_red = U * a_red - t * H_red := by omega
      rw [hsub]
      exact Nat.dvd_sub (dvd_mul_of_dvd_left h5U _) (dvd_mul_of_dvd_left h5t _)
    have h5a3 : 5 ∣ a3_red := by
      have hsub : a3_red = H_red - (H_red - a3_red) := (Nat.sub_sub_self (le_of_lt hH_gt_a3)).symm
      rw [hsub]; exact Nat.dvd_sub h5H h5diff
    have : 5 ∣ Nat.gcd H_red a3_red := Nat.dvd_gcd h5H h5a3
    rw [hcop_red.gcd_eq_one] at this; omega
  have hv5_tH : (t * H_red).factorization 5 = N := by
    rw [ht_eq, Nat.factorization_mul (by positivity) (Nat.ne_of_gt hHred_pos),
      Nat.factorization_mul (by positivity) (by omega),
      Nat.factorization_mul (by decide) (by positivity)]
    simp only [Finsupp.add_apply, hp5.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2),
      Nat.factorization_eq_zero_of_not_dvd ht0_not5,
      Nat.factorization_eq_zero_of_not_dvd h5_not_Hred]
    omega
  have hv5_sum : (H_red + a3_red).factorization 5 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h5s
    have h5t : 5 ∣ t := by
      rw [ht_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) 2) _
    have h5U : 5 ∣ U := by
      dsimp [U, M]
      have h5M : 5 ∣ 10 ^ m₃ := dvd_trans (by decide : 5 ∣ 10) (dvd_pow_self 10 (by omega))
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h5M _) _
    have h5diff : 5 ∣ H_red - a3_red := by
      have hsub : H_red - a3_red = U * a_red - t * H_red := by omega
      rw [hsub]; exact Nat.dvd_sub (dvd_mul_of_dvd_left h5U _) (dvd_mul_of_dvd_left h5t _)
    have h5_2H : 5 ∣ 2 * H_red := by
      have : 2 * H_red = (H_red + a3_red) + (H_red - a3_red) := by omega
      rw [this]; exact dvd_add h5s h5diff
    exact h5_not_Hred ((hp5.dvd_mul.mp h5_2H).resolve_left (by decide))
  have hv5_diff : (H_red - a3_red).factorization 5 = 2 * v₅ + 2 * a_red.factorization 5 := by
    have hfac5 := congrArg (fun n => n.factorization 5) hfac_red
    rw [Nat.factorization_mul (Nat.ne_of_gt hsum_pos) (Nat.ne_of_gt hdiff_pos),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by decide) (by positivity),
      Nat.factorization_pow, Nat.factorization_pow] at hfac5
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hv5_sum, zero_add,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2)] at hfac5
    exact hfac5
  have h5_not_10E1 : ¬ 5 ∣ 10 * E + 1 := by omega
  have hv5_Ua : (U * a_red).factorization 5 = m₃ + s₃ + a_red.factorization 5 := by
    dsimp [U, M, R]
    rw [Nat.factorization_mul (by positivity) (Nat.ne_of_gt ha_red_pos),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)]
    simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd h5_not_10E1, zero_add,
      pp5_v5_pow10]
  have htH_ne : t * H_red ≠ 0 := by rw [ht_eq]; positivity
  have hv5_ared_exact : 2 * a_red.factorization 5 = m₃ - 3 * v₅ := by
    by_contra hne
    have hlt_or_gt : N < 2 * v₅ + 2 * a_red.factorization 5 ∨
        2 * v₅ + 2 * a_red.factorization 5 < N := by omega
    rcases hlt_or_gt with hlt | hgt
    · have hmin : (U * a_red).factorization 5 = N := by
        rw [← hword_alt]
        exact pp5_val_add_of_lt hp5 htH_ne (Nat.ne_of_gt hdiff_pos) (by omega) |>.trans hv5_tH
      rw [hv5_Ua] at hmin
      have hN : N = m₃ - v₅ := rfl
      generalize m₃ = xm, v₅ = xv, s₃ = xs, a_red.factorization 5 = xa at hmin hv5_le hlt hN ⊢; omega
    · have hmin : (U * a_red).factorization 5 = 2 * v₅ + 2 * a_red.factorization 5 := by
        rw [← hword_alt, add_comm]
        exact (pp5_val_add_of_lt hp5 (Nat.ne_of_gt hdiff_pos) htH_ne (by omega)).trans hv5_diff
      rw [hv5_Ua] at hmin
      have hN : N = m₃ - v₅ := rfl
      generalize m₃ = xm, v₅ = xv, s₃ = xs, a_red.factorization 5 = xa at hmin hv5_le hgt hN ⊢; omega
  have hv5_ared : a_red.factorization 5 = (m₃ - 3 * v₅) / 2 := by omega
  have h5_not_b : 3 * v₅ < m₃ → ¬ 5 ∣ b := by
    intro hlt h5b
    have hv5_pos : 1 ≤ a_red.factorization 5 := by omega
    have h5_ared : 5 ∣ a_red := hp5.dvd_iff_one_le_factorization (Nat.ne_of_gt ha_red_pos) |>.mpr hv5_pos
    have h5_a : 5 ∣ a := dvd_trans h5_ared (Nat.div_dvd_of_dvd hg_a)
    have : 5 ∣ Nat.gcd a b := Nat.dvd_gcd h5_a h5b
    rw [h.2.2.2.2.2.2.1.gcd_eq_one] at this; omega
  -- (3) Exact Archimedean Window
  have ⟨hk_247, hk_4949⟩ := pp6_sharp_k_upper h
  change 247 * k < 250 * 10 ^ (m₃ - 1 - e) at hk_247
  change 5 ≤ e → 4949 * k < 5000 * 10 ^ (m₃ - 1 - e) at hk_4949
  have h10_pow : 10 ^ (m₃ - 1 - e) * E = 10 ^ (m₃ - 1) := by
    have hexp : m₃ - 1 - e + e = m₃ - 1 :=
      Nat.sub_add_cancel (Nat.le_sub_one_of_lt (by linarith only [hm₃_ge]))
    change 10 ^ (m₃ - 1 - e) * 10 ^ e = 10 ^ (m₃ - 1)
    rw [← pow_add, hexp]
  have h5_pow : 5 ^ (m₃ - 1) = 5 ^ v₅ * 5 ^ (N - 1) := by
    have hexp : v₅ + (N - 1) = m₃ - 1 := by
      change v₅ + (m₃ - v₅ - 1) = m₃ - 1
      generalize m₃ = xm, v₅ = xv at hv5_le hm₃_ge he_ge3 ⊢; omega
    rw [← pow_add, hexp]
  have h5N_eq : 5 ^ N = 5 * 5 ^ (N - 1) := by
    have hexp : N - 1 + 1 = N := Nat.sub_add_cancel (by linarith only [hN_ge4])
    rw [← pow_succ', hexp]
  have hpow_10E : 10 ^ (m₃ - 1 - e) * E = 2 ^ (m₃ - 1) * 5 ^ v₅ * 5 ^ (N - 1) := by
    calc 10 ^ (m₃ - 1 - e) * E = 10 ^ (m₃ - 1) := h10_pow
      _ = (2 * 5) ^ (m₃ - 1) := rfl
      _ = 2 ^ (m₃ - 1) * 5 ^ (m₃ - 1) := mul_pow 2 5 (m₃ - 1)
      _ = 2 ^ (m₃ - 1) * (5 ^ v₅ * 5 ^ (N - 1)) := by rw [h5_pow]
      _ = 2 ^ (m₃ - 1) * 5 ^ v₅ * 5 ^ (N - 1) := by ring
  have hEk0_lo : 5 ^ (N - 1) < E * k₀ := by
    have h1 : 10 ^ (m₃ - 1 - e) * E < k * E := Nat.mul_lt_mul_of_pos_right hk_lo (by positivity)
    have hpowR : k * E = 2 ^ (m₃ - 1) * 5 ^ v₅ * (E * k₀) := by rw [hk_eq]; ring
    rw [hpow_10E, hpowR] at h1
    exact lt_of_mul_lt_mul_left h1 (Nat.zero_le _)
  have hEk0_247 : 247 * (E * k₀) < 250 * 5 ^ (N - 1) := by
    have h1 : 247 * k * E < 250 * 10 ^ (m₃ - 1 - e) * E := by
      have := Nat.mul_lt_mul_of_pos_right hk_247 (by positivity : 0 < E)
      linarith only [this]
    have hpowL : 247 * k * E = 2 ^ (m₃ - 1) * 5 ^ v₅ * (247 * (E * k₀)) := by rw [hk_eq]; ring
    have hpowR : 250 * 10 ^ (m₃ - 1 - e) * E = 2 ^ (m₃ - 1) * 5 ^ v₅ * (250 * 5 ^ (N - 1)) := by
      calc 250 * 10 ^ (m₃ - 1 - e) * E = 250 * (10 ^ (m₃ - 1 - e) * E) := by ring
        _ = 250 * (2 ^ (m₃ - 1) * 5 ^ v₅ * 5 ^ (N - 1)) := by rw [hpow_10E]
        _ = 2 ^ (m₃ - 1) * 5 ^ v₅ * (250 * 5 ^ (N - 1)) := by ring
    rw [hpowL, hpowR] at h1
    exact lt_of_mul_lt_mul_left h1 (Nat.zero_le _)
  have hEk0_4949 : 5 ≤ e → 4949 * (E * k₀) < 5000 * 5 ^ (N - 1) := by
    intro he5
    have h1 : 4949 * k * E < 5000 * 10 ^ (m₃ - 1 - e) * E := by
      have := Nat.mul_lt_mul_of_pos_right (hk_4949 he5) (by positivity : 0 < E)
      linarith only [this]
    have hpowL : 4949 * k * E = 2 ^ (m₃ - 1) * 5 ^ v₅ * (4949 * (E * k₀)) := by rw [hk_eq]; ring
    have hpowR : 5000 * 10 ^ (m₃ - 1 - e) * E = 2 ^ (m₃ - 1) * 5 ^ v₅ * (5000 * 5 ^ (N - 1)) := by
      calc 5000 * 10 ^ (m₃ - 1 - e) * E = 5000 * (10 ^ (m₃ - 1 - e) * E) := by ring
        _ = 5000 * (2 ^ (m₃ - 1) * 5 ^ v₅ * 5 ^ (N - 1)) := by rw [hpow_10E]
        _ = 2 ^ (m₃ - 1) * 5 ^ v₅ * (5000 * 5 ^ (N - 1)) := by ring
    rw [hpowL, hpowR] at h1
    exact lt_of_mul_lt_mul_left h1 (Nat.zero_le _)
  have h5Nt0_247 : 247 * (5 * E * (E + 1)) < 250 * (5 ^ N * t₀) := by
    have h1 := Nat.mul_lt_mul_of_pos_right hEk0_247 (by omega : 0 < 5 * t₀)
    calc 247 * (5 * E * (E + 1)) = 247 * (5 * E * (k₀ * t₀)) := by rw [hk0_t0]
      _ = 247 * (E * k₀) * (5 * t₀) := by ring
      _ < 250 * 5 ^ (N - 1) * (5 * t₀) := h1
      _ = 250 * (5 ^ N * t₀) := by rw [h5N_eq]; ring
  have h5Nt0_4949 : 5 ≤ e → 4949 * (5 * E * (E + 1)) < 5000 * (5 ^ N * t₀) := by
    intro he5
    have h1 := Nat.mul_lt_mul_of_pos_right (hEk0_4949 he5) (by omega : 0 < 5 * t₀)
    calc 4949 * (5 * E * (E + 1)) = 4949 * (5 * E * (k₀ * t₀)) := by rw [hk0_t0]
      _ = 4949 * (E * k₀) * (5 * t₀) := by ring
      _ < 5000 * 5 ^ (N - 1) * (5 * t₀) := h1
      _ = 5000 * (5 ^ N * t₀) := by rw [h5N_eq]; ring
  have h5Nt0_hi : 5 ^ N * t₀ < 5 * E * (E + 1) := by
    have h1 := Nat.mul_lt_mul_of_pos_right hEk0_lo (by omega : 0 < 5 * t₀)
    calc 5 ^ N * t₀ = 5 ^ (N - 1) * (5 * t₀) := by rw [h5N_eq]; ring
      _ < E * k₀ * (5 * t₀) := h1
      _ = 5 * E * (k₀ * t₀) := by ring
      _ = 5 * E * (E + 1) := by rw [hk0_t0]
  -- (4) Exact 2-Adic Locks
  have h2_not_Hred : ¬ 2 ∣ H_red := by rcases hodd_Hred with ⟨r, hr⟩; omega
  have h2_not_t0 : ¬ 2 ∣ t₀ := by rcases ht0_odd with ⟨r, hr⟩; omega
  have h2_not_5N : ¬ 2 ∣ 5 ^ N := fun h2 => by have := hp2.dvd_of_dvd_pow h2; omega
  have hv2_tH : (t * H_red).factorization 2 = 1 := by
    rw [ht_eq, Nat.factorization_mul (by positivity) (Nat.ne_of_gt hHred_pos),
      Nat.factorization_mul (by positivity) (by omega),
      Nat.factorization_mul (by decide) (by positivity)]
    simp only [Finsupp.add_apply, hp2.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd h2_not_5N,
      Nat.factorization_eq_zero_of_not_dvd h2_not_t0,
      Nat.factorization_eq_zero_of_not_dvd h2_not_Hred]
  have h2_not_10E1 : ¬ 2 ∣ 10 * E + 1 := by omega
  have hv2_Ua : (U * a_red).factorization 2 = m₃ + s₃ + a.factorization 2 := by
    dsimp [U, M, R]
    rw [Nat.factorization_mul (by positivity) (Nat.ne_of_gt ha_red_pos),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)]
    simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd h2_not_10E1, zero_add,
      pp5_v2_pow10, hv2_ared]
  have htH_ne : t * H_red ≠ 0 := by rw [ht_eq]; positivity
  have hv2_diff : (H_red - a3_red).factorization 2 = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmin : (U * a_red).factorization 2 = (H_red - a3_red).factorization 2 := by
        rw [← hword_alt, add_comm]
        exact pp5_val_add_of_lt hp2 (Nat.ne_of_gt hdiff_pos) htH_ne (by omega)
      omega
    · have hmin : (U * a_red).factorization 2 = 1 := by
        rw [← hword_alt]
        exact (pp5_val_add_of_lt hp2 htH_ne (Nat.ne_of_gt hdiff_pos) (by omega)).trans hv2_tH
      omega
  have hv2_sum : (H_red + a3_red).factorization 2 = 2 * m₃ - 2 + 2 * a.factorization 2 := by
    have hfac2 := congrArg (fun n => n.factorization 2) hfac_red
    rw [Nat.factorization_mul (Nat.ne_of_gt hsum_pos) (Nat.ne_of_gt hdiff_pos),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by decide) (by positivity),
      Nat.factorization_pow, Nat.factorization_pow] at hfac2
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hv2_diff, hp2.factorization_self,
      hv2_caseB, hv2_ared] at hfac2
    have h2m : 2 * (m₃ - 1) = 2 * m₃ - 2 := Nat.mul_sub_left_distrib 2 m₃ 1
    linarith only [hfac2, h2m]
  have hword_t2 : (t + 2) * H_red = U * a_red + (H_red + a3_red) := by
    rw [show (t + 2) * H_red = (t + 1) * H_red + H_red by ring, hword_red]; ring
  have hUa_ne : U * a_red ≠ 0 := by dsimp [U, M, R]; positivity
  have hv2_t2 : (t + 2).factorization 2 = m₃ + s₃ + a.factorization 2 := by
    have hlt2 : (U * a_red).factorization 2 < (H_red + a3_red).factorization 2 := by
      rw [hv2_Ua, hv2_sum]
      exact pp6_arith_v2_lt m₃ s₃ e (a.factorization 2) hm₃_ge he_ge3 hs3_lt
    have h1 : ((t + 2) * H_red).factorization 2 = m₃ + s₃ + a.factorization 2 := by
      rw [hword_t2]
      exact (pp5_val_add_of_lt hp2 hUa_ne (Nat.ne_of_gt hsum_pos) hlt2).trans hv2_Ua
    rw [Nat.factorization_mul (by omega) (Nat.ne_of_gt hHred_pos), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h2_not_Hred, add_zero] at h1
    exact h1
  have hv2_5Nt0 : (5 ^ N * t₀ + 1).factorization 2 = M₂ := by
    have ht2_eq : t + 2 = 2 * (5 ^ N * t₀ + 1) := by rw [ht_eq]; ring
    rw [ht2_eq, Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
      hp2.factorization_self] at hv2_t2
    omega
  have h2M2_dvd : 2 ^ M₂ ∣ 5 ^ N * t₀ + 1 := by
    rw [← hv2_5Nt0]; exact Nat.ordProj_dvd (5 ^ N * t₀ + 1) 2
  have hqB_mul : 2 ^ M₂ * q_B = 5 ^ N * t₀ + 1 := Nat.mul_div_cancel' h2M2_dvd
  have hqB_odd : Odd q_B := by
    have hnot2 : ¬ 2 ∣ q_B := by
      intro h2q
      have hpow : 2 ^ (M₂ + 1) ∣ 5 ^ N * t₀ + 1 := by
        rw [← hqB_mul, pow_succ]; exact mul_dvd_mul_left (2 ^ M₂) h2q
      have hle : M₂ + 1 ≤ (5 ^ N * t₀ + 1).factorization 2 :=
        (hp2.pow_dvd_iff_le_factorization (by positivity)).mp hpow
      omega
    exact Nat.odd_iff.mpr (by omega)
  have hv2_5Nk0 : (5 ^ N + k₀).factorization 2 = e := by
    have hid : t₀ * (5 ^ N + k₀) = E + (5 ^ N * t₀ + 1) := by
      calc t₀ * (5 ^ N + k₀) = 5 ^ N * t₀ + k₀ * t₀ := by ring
        _ = 5 ^ N * t₀ + (E + 1) := by rw [hk0_t0]
        _ = E + (5 ^ N * t₀ + 1) := by ring
    have h1 : (t₀ * (5 ^ N + k₀)).factorization 2 = e := by
      rw [hid]
      have hE_ne : E ≠ 0 := by dsimp [E]; positivity
      have hv2_E : E.factorization 2 = e := pp5_v2_pow10 e
      have hlt_E : E.factorization 2 < (5 ^ N * t₀ + 1).factorization 2 := by
        rw [hv2_E, hv2_5Nt0]; exact pp6_arith_e_lt_M2 e m₃ s₃ (a.factorization 2) hm₃_ge
      exact (pp5_val_add_of_lt hp2 hE_ne (by positivity) hlt_E).trans hv2_E
    rw [Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h2_not_t0, zero_add] at h1
    exact h1
  refine ⟨⟨hk_eq, hk0_t0, hev_N, hN_ge4, hjac5, hk0_mod8, ht0_mod8, hmod40, hk0_ge7, ht0_ge7⟩,
    ⟨hv5_ared, hv5_ared_exact, hv2_ared, h5_not_b⟩,
    ⟨hEk0_lo, hEk0_247, hEk0_4949, h5Nt0_247, h5Nt0_4949, h5Nt0_hi⟩,
    ⟨hv2_5Nt0, pp6_arith_m3_le_M2 m₃ s₃ (a.factorization 2),
     pp6_arith_N_le_M2 m₃ v₅ s₃ (a.factorization 2), hqB_odd, hqB_mul, hv2_5Nk0⟩⟩

/-- Helper: if `A * B = C ^ 2` with `Nat.Coprime A B` and `0 < A, 0 < B`, then both `A` and `B`
are perfect squares. -/
private lemma pp6_coprime_mul_eq_sq {A B C : ℕ} (hcop : Nat.Coprime A B) (hA : 0 < A) (hB : 0 < B)
    (heq : A * B = C ^ 2) : (∃ X : ℕ, A = X ^ 2) ∧ (∃ Y : ℕ, B = Y ^ 2) := by
  have hsq : ∀ n : ℕ, 0 < n → (∀ p : ℕ, p.Prime → Even (n.factorization p)) → ∃ x : ℕ, n = x ^ 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn hev
      by_cases hn1 : n = 1
      · subst hn1; exact ⟨1, rfl⟩
      · set p := n.minFac
        have hp : p.Prime := Nat.minFac_prime hn1
        have hpdvd : p ∣ n := Nat.minFac_dvd n
        have hv_pos : 1 ≤ n.factorization p := (hp.dvd_iff_one_le_factorization (Nat.ne_of_gt hn)).mp hpdvd
        have hv_ev : Even (n.factorization p) := hev p hp
        have hv_ge2 : 2 ≤ n.factorization p := by rcases hv_ev with ⟨r, hr⟩; omega
        have hp2_dvd : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hn)).mpr hv_ge2
        set m := n / p ^ 2
        have hm_eq : p ^ 2 * m = n := Nat.mul_div_cancel' hp2_dvd
        have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hp2_dvd) (by have := hp.pos; positivity)
        have hm_lt : m < n := Nat.div_lt_self hn (by have := hp.one_lt; nlinarith)
        have hm_ev : ∀ q : ℕ, q.Prime → Even (m.factorization q) := by
          intro q hq
          have hfac := congrArg (fun k => k.factorization q) hm_eq
          rw [Nat.factorization_mul (by have := hp.pos; positivity) (Nat.ne_of_gt hm_pos),
            Finsupp.add_apply, hp.factorization_pow] at hfac
          have hnq := hev q hq
          by_cases hqp : p = q
          · subst hqp; simp only [Finsupp.single_eq_same] at hfac
            rcases hnq with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
          · simp only [Finsupp.single_eq_of_ne (Ne.symm hqp), zero_add] at hfac
            rw [hfac]; exact hnq
        obtain ⟨y, hy⟩ := ih m hm_lt hm_pos hm_ev
        exact ⟨p * y, by rw [← hm_eq, hy]; ring⟩
  have hAB_fac : ∀ p : ℕ, p.Prime → A.factorization p + B.factorization p = 2 * C.factorization p := by
    intro p _
    have h1 := congrArg (fun n => n.factorization p) heq
    rw [Nat.factorization_mul (Nat.ne_of_gt hA) (Nat.ne_of_gt hB), Nat.factorization_pow] at h1
    simpa only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using h1
  constructor
  · apply hsq A hA
    intro p hp
    by_cases hBp : B.factorization p = 0
    · have h1 := hAB_fac p hp; rw [hBp, add_zero] at h1; exact ⟨C.factorization p, by omega⟩
    · have hpB : p ∣ B := (hp.dvd_iff_one_le_factorization (Nat.ne_of_gt hB)).mpr (by omega)
      have hnotA : ¬ p ∣ A := fun hpA => by
        have := Nat.dvd_gcd hpA hpB; rw [hcop.gcd_eq_one] at this; exact absurd this hp.not_dvd_one
      rw [Nat.factorization_eq_zero_of_not_dvd hnotA]; exact ⟨0, rfl⟩
  · apply hsq B hB
    intro p hp
    by_cases hAp : A.factorization p = 0
    · have h1 := hAB_fac p hp; rw [hAp, zero_add] at h1; exact ⟨C.factorization p, by omega⟩
    · have hpA : p ∣ A := (hp.dvd_iff_one_le_factorization (Nat.ne_of_gt hA)).mpr (by omega)
      have hnotB : ¬ p ∣ B := fun hpB => by
        have := Nat.dvd_gcd hpA hpB; rw [hcop.gcd_eq_one] at this; exact absurd this hp.not_dvd_one
      rw [Nat.factorization_eq_zero_of_not_dvd hnotB]; exact ⟨0, rfl⟩

set_option maxHeartbeats 600000 in
/-- **Theorem P6 (Part I, Item 5 — Exact Square-Splitting in Case B)**:
With `H̃ := sphereH / gcd(a, a₃)`, `ã₃ := a₃ / gcd(a, a₃)`, `ã := a / gcd(a, a₃)`, and
`ã' := ã / (2^v₂(a) * 5^((m₃ - 3 v₅)/2))`, there exist positive integers `X, Y, kX, kY, aX, aY, W_pos, W_neg`
satisfying all exact Case B square-splitting and `W₊ / W₋` identities plus `q_B ã' ≡ 5^(N/2 + s₃) (mod 8)`. -/
theorem proportional_prefix_caseB_square_splitting {a a₃ b b₃ : ℕ} (h : IsSolution a a a₃ b b b₃) :
    let e := numDigits b
    let m₃ := numDigits b₃
    let n₃ := numDigits a₃
    let s₃ := n₃ - m₃
    let k := b₃ / b
    let v₅ := k.factorization 5
    let k₀ := k / (2 ^ (m₃ - 1) * 5 ^ v₅)
    let E := 10 ^ e
    let t₀ := (E + 1) / k₀
    let N := m₃ - v₅
    let g := Nat.gcd a a₃
    let H_red := sphereH a a a₃ b b b₃ / g
    let a_red := a / g
    let a3_red := a₃ / g
    let M₂ := m₃ + s₃ - 1 + a.factorization 2
    let q_B := (5 ^ N * t₀ + 1) / 2 ^ M₂
    let a_prime := a_red / (2 ^ a.factorization 2 * 5 ^ ((m₃ - 3 * v₅) / 2))
    ∃ X Y kX kY aX aY W_pos W_neg : ℕ,
      0 < X ∧ 0 < Y ∧ Nat.Coprime X (2 * Y) ∧
      H_red + a3_red = 4 * Y ^ 2 ∧ H_red - a3_red = 2 * X ^ 2 ∧
      a_red = 2 ^ a.factorization 2 * 5 ^ ((m₃ - 3 * v₅) / 2) * a_prime ∧
      Nat.Coprime a_prime 10 ∧
      k₀ = kX * kY ∧ a_prime = aX * aY ∧ Nat.Coprime (kX * aX) (kY * aY) ∧
      X = 5 ^ (N / 2) * kX * aX ∧ Y = 2 ^ (m₃ - 2 + a.factorization 2) * kY * aY ∧
      aX ∣ t₀ ∧ aY ∣ q_B ∧
      0 < W_pos ∧ 0 < W_neg ∧
      W_pos * aX = t₀ * kY ^ 2 * aY ∧ W_neg * aY = q_B * kX ^ 2 * aX ∧
      W_pos * W_neg = t₀ * q_B * k₀ ^ 2 ∧
      5 ^ (N / 2 + s₃) * (10 * E + 1) = 2 ^ (m₃ - s₃ - 2 + a.factorization 2) * W_pos + W_neg ∧
      (q_B * a_prime) % 8 = 5 ^ (N / 2 + s₃) % 8 := by
  set e := numDigits b
  set m₃ := numDigits b₃
  set n₃ := numDigits a₃
  set s₃ := n₃ - m₃
  set k := b₃ / b
  set v₅ := k.factorization 5
  set k₀ := k / (2 ^ (m₃ - 1) * 5 ^ v₅)
  set E := 10 ^ e
  set M := 10 ^ m₃
  set R := 10 ^ s₃
  set t := (E + 1) * M / k
  set U := (10 * E + 1) * M * R
  set t₀ := (E + 1) / k₀
  set N := m₃ - v₅
  set g := Nat.gcd a a₃
  set H := sphereH a a a₃ b b b₃
  set H_red := H / g
  set a_red := a / g
  set a3_red := a₃ / g
  set M₂ := m₃ + s₃ - 1 + a.factorization 2
  set q_B := (5 ^ N * t₀ + 1) / 2 ^ M₂
  set v₂a := a.factorization 2
  set v₅a := (m₃ - 3 * v₅) / 2
  set a_prime := a_red / (2 ^ v₂a * 5 ^ v₅a)
  have ⟨hb_dvd, hk_dvd, _⟩ := proportional_prefix_b_dvd_b3 h
  have ⟨_, hm₃_ge, hs3_lt, _, _, _, ⟨_, hv5_le, _⟩, _, _, _, _, _⟩ :=
    proportional_prefix_padic_and_odd_k_mod4 h
  have ⟨he_ge3, _⟩ := proportional_prefix_odd_e_ge_three h
  have ⟨hv2_caseB, _⟩ := proportional_prefix_caseB_forced h
  change e + 3 ≤ m₃ at hm₃_ge
  change 3 * v₅ ≤ m₃ at hv5_le
  change 3 ≤ e at he_ge3
  change k.factorization 2 = m₃ - 1 at hv2_caseB
  have ⟨⟨hk_eq, hk0_t0, hev_N, hN_ge4, _, hk0_mod8, ht0_mod8, _, hk0_ge7, ht0_ge7⟩,
    ⟨hv5_ared, hv5_ared_exact, hv2_ared, _⟩, _, ⟨_, _, _, hqB_odd, hqB_mul, _⟩⟩ :=
    proportional_prefix_caseB_locks h
  change k = 2 ^ (m₃ - 1) * 5 ^ v₅ * k₀ at hk_eq
  change k₀ * t₀ = E + 1 at hk0_t0
  change Even N at hev_N
  change 4 ≤ N at hN_ge4
  change k₀ % 8 = 7 at hk0_mod8
  change t₀ % 8 = 7 at ht0_mod8
  change 7 ≤ k₀ at hk0_ge7
  change 7 ≤ t₀ at ht0_ge7
  change a_red.factorization 5 = v₅a at hv5_ared
  change 2 * a_red.factorization 5 = m₃ - 3 * v₅ at hv5_ared_exact
  change a_red.factorization 2 = v₂a at hv2_ared
  change Odd q_B at hqB_odd
  change 2 ^ M₂ * q_B = 5 ^ N * t₀ + 1 at hqB_mul
  obtain ⟨_, ⟨_, _, hodd_Hred, _, hgcd_sd, hfac_red, hword_red⟩, _⟩ :=
    proportional_prefix_lemma_P0 h
  change Odd H_red at hodd_Hred
  change Nat.gcd (H_red + a3_red) (H_red - a3_red) = 2 at hgcd_sd
  change (H_red + a3_red) * (H_red - a3_red) = 2 * k ^ 2 * a_red ^ 2 at hfac_red
  change (t + 1) * H_red = U * a_red + a3_red at hword_red
  have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd h.b₃_pos hb_dvd) h.b₁_pos
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left a₃ h.a₁_pos
  have hg_a : g ∣ a := Nat.gcd_dvd_left a a₃
  have ha_red_pos : 0 < a_red := Nat.div_pos (Nat.le_of_dvd h.a₁_pos hg_a) hg_pos
  have hH_gt_a3 : a3_red < H_red := by
    by_contra hle; push Not at hle
    have h0 : H_red - a3_red = 0 := Nat.sub_eq_zero_of_le hle
    rw [h0, mul_zero] at hfac_red
    have hpos : 0 < 2 * k ^ 2 * a_red ^ 2 := by positivity
    omega
  have hHred_pos : 0 < H_red := Nat.zero_lt_of_lt hH_gt_a3
  have hdiff_pos : 0 < H_red - a3_red := Nat.sub_pos_of_lt hH_gt_a3
  have hsum_pos : 0 < H_red + a3_red := Nat.add_pos_left hHred_pos a3_red
  have ht_eq : t = 2 * 5 ^ N * t₀ := by
    have hkt : k * t = (E + 1) * M := Nat.mul_div_cancel' hk_dvd
    have hm3_ge1 : 1 ≤ m₃ := by omega
    have hv5_le_m3 : v₅ ≤ m₃ := by omega
    have hM : M = 2 ^ m₃ * 5 ^ m₃ := by change (2 * 5) ^ m₃ = 2 ^ m₃ * 5 ^ m₃; rw [mul_pow]
    have h2m : 2 ^ m₃ = 2 ^ (m₃ - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hm3_ge1]
    have h5m : 5 ^ m₃ = 5 ^ v₅ * 5 ^ N := by rw [← pow_add, Nat.add_sub_cancel' hv5_le_m3]
    have h1 : k * t = k * (2 * 5 ^ N * t₀) := by
      rw [hkt, hk_eq, ← hk0_t0, hM, h2m, h5m]; ring
    exact mul_left_cancel₀ (Nat.ne_of_gt hk_pos) h1
  -- Step 1: Factor out 2^v₂a * 5^v₅a from a_red
  have hp2 : Nat.Prime 2 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have h25_dvd_ared : 2 ^ v₂a * 5 ^ v₅a ∣ a_red := by
    apply (Nat.Coprime.pow v₂a v₅a (by decide : Nat.Coprime 2 5)).mul_dvd_of_dvd_of_dvd
    · rw [← hv2_ared]; exact Nat.ordProj_dvd a_red 2
    · rw [← hv5_ared]; exact Nat.ordProj_dvd a_red 5
  have ha_red_eq : a_red = 2 ^ v₂a * 5 ^ v₅a * a_prime := (Nat.mul_div_cancel' h25_dvd_ared).symm
  have ha_prime_pos : 0 < a_prime := Nat.div_pos (Nat.le_of_dvd ha_red_pos h25_dvd_ared) (by positivity)
  have ha_prime_cop10 : Nat.Coprime a_prime 10 := by
    have hnot2 : ¬ 2 ∣ a_prime := by
      intro h2p
      have hpow : 2 ^ (v₂a + 1) ∣ a_red := by
        rw [ha_red_eq, pow_succ]
        rcases h2p with ⟨r, hr⟩; rw [hr]; exact ⟨5 ^ v₅a * r, by ring⟩
      have hle : v₂a + 1 ≤ a_red.factorization 2 :=
        (hp2.pow_dvd_iff_le_factorization (Nat.ne_of_gt ha_red_pos)).mp hpow
      omega
    have hnot5 : ¬ 5 ∣ a_prime := by
      intro h5p
      have hpow : 5 ^ (v₅a + 1) ∣ a_red := by
        rw [ha_red_eq, pow_succ]
        rcases h5p with ⟨r, hr⟩; rw [hr]; exact ⟨2 ^ v₂a * r, by ring⟩
      have hle : v₅a + 1 ≤ a_red.factorization 5 :=
        (hp5.pow_dvd_iff_le_factorization (Nat.ne_of_gt ha_red_pos)).mp hpow
      omega
    exact (hp2.coprime_iff_not_dvd.mpr hnot2).symm.mul_right (hp5.coprime_iff_not_dvd.mpr hnot5).symm
  -- Step 2: 2-adic and 5-adic valuations of H_red ± a3_red
  have hword_alt : t * H_red + (H_red - a3_red) = U * a_red := by
    rw [add_mul, one_mul] at hword_red; omega
  have h2_not_Hred : ¬ 2 ∣ H_red := by rcases hodd_Hred with ⟨r, hr⟩; omega
  have h2_not_t0 : ¬ 2 ∣ t₀ := by omega
  have h2_not_5N : ¬ 2 ∣ 5 ^ N := fun h2 => by have := hp2.dvd_of_dvd_pow h2; omega
  have hv2_tH : (t * H_red).factorization 2 = 1 := by
    rw [ht_eq, Nat.factorization_mul (by positivity) (by omega),
      Nat.factorization_mul (by positivity) (by omega),
      Nat.factorization_mul (by decide) (by positivity)]
    simp only [Finsupp.add_apply, hp2.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd h2_not_5N,
      Nat.factorization_eq_zero_of_not_dvd h2_not_t0,
      Nat.factorization_eq_zero_of_not_dvd h2_not_Hred]
  have hv2_Ua : (U * a_red).factorization 2 = m₃ + s₃ + v₂a := by
    dsimp [U, M, R]
    rw [Nat.factorization_mul (by positivity) (Nat.ne_of_gt ha_red_pos),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)]
    simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 10 * E + 1),
      zero_add, pp5_v2_pow10, hv2_ared]
  have htH_ne : t * H_red ≠ 0 := by rw [ht_eq]; positivity
  have hv2_diff : (H_red - a3_red).factorization 2 = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmin : (U * a_red).factorization 2 = (H_red - a3_red).factorization 2 := by
        rw [← hword_alt, add_comm]
        exact pp5_val_add_of_lt hp2 (Nat.ne_of_gt hdiff_pos) htH_ne (by omega)
      omega
    · have hmin : (U * a_red).factorization 2 = 1 := by
        rw [← hword_alt]
        exact (pp5_val_add_of_lt hp2 htH_ne (Nat.ne_of_gt hdiff_pos) (by omega)).trans hv2_tH
      omega
  have hv2_sum : (H_red + a3_red).factorization 2 = 2 * m₃ - 2 + 2 * v₂a := by
    have hfac2 := congrArg (fun n => n.factorization 2) hfac_red
    rw [Nat.factorization_mul (Nat.ne_of_gt hsum_pos) (Nat.ne_of_gt hdiff_pos),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by decide) (by positivity),
      Nat.factorization_pow, Nat.factorization_pow] at hfac2
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hv2_diff, hp2.factorization_self,
      hv2_caseB, hv2_ared] at hfac2
    have h2m : 2 * (m₃ - 1) = 2 * m₃ - 2 := Nat.mul_sub_left_distrib 2 m₃ 1
    linarith only [hfac2, h2m]
  -- Step 3: Coprime square-splitting into H_red - a3_red = 2 X^2, H_red + a3_red = 4 Y^2
  have h2_dvd_diff : 2 ∣ H_red - a3_red := by
    exact (hp2.dvd_iff_one_le_factorization (Nat.ne_of_gt hdiff_pos)).mpr (by omega)
  have h4_dvd_sum : 4 ∣ H_red + a3_red := by
    have : 2 ^ 2 ∣ H_red + a3_red :=
      (hp2.pow_dvd_iff_le_factorization (Nat.ne_of_gt hsum_pos)).mpr (by omega)
    simpa using this
  set A := (H_red - a3_red) / 2
  set B := (H_red + a3_red) / 4
  have hA_eq : 2 * A = H_red - a3_red := Nat.mul_div_cancel' h2_dvd_diff
  have hB_eq : 4 * B = H_red + a3_red := Nat.mul_div_cancel' h4_dvd_sum
  have hA_pos : 0 < A := by omega
  have hB_pos : 0 < B := by omega
  have hA_odd : Odd A := by
    have hnot2 : ¬ 2 ∣ A := by
      intro h2A
      have h4 : 2 ^ 2 ∣ H_red - a3_red := by rw [← hA_eq]; rcases h2A with ⟨r, hr⟩; rw [hr]; exact ⟨r, by ring⟩
      have := (hp2.pow_dvd_iff_le_factorization (Nat.ne_of_gt hdiff_pos)).mp h4
      omega
    exact Nat.odd_iff.mpr (by omega)
  have hcop_AB : Nat.Coprime A B := by
    apply Nat.coprime_of_dvd
    intro p hp hpA hpB
    have hp_ne2 : p ≠ 2 := by intro h2; subst h2; rcases hA_odd with ⟨r, hr⟩; rcases hpA with ⟨q, hq⟩; omega
    have h2p_diff : 2 * p ∣ H_red - a3_red := by rw [← hA_eq]; exact mul_dvd_mul_left 2 hpA
    have h2p_sum : 2 * p ∣ H_red + a3_red := by
      rw [← hB_eq]; rcases hpB with ⟨q, hq⟩; rw [hq]; exact ⟨2 * q, by ring⟩
    have h2p_g : 2 * p ∣ Nat.gcd (H_red + a3_red) (H_red - a3_red) := Nat.dvd_gcd h2p_sum h2p_diff
    rw [hgcd_sd] at h2p_g
    have := Nat.le_of_dvd (by decide) h2p_g
    have := hp.two_le; omega
  have hAB_sq : A * B = (2 ^ (m₃ - 2) * 5 ^ v₅ * k₀ * a_red) ^ 2 := by
    have hmul : 8 * (A * B) = 8 * (2 ^ (m₃ - 2) * 5 ^ v₅ * k₀ * a_red) ^ 2 := by
      calc 8 * (A * B) = (4 * B) * (2 * A) := by ring
        _ = (H_red + a3_red) * (H_red - a3_red) := by rw [hA_eq, hB_eq]
        _ = 2 * k ^ 2 * a_red ^ 2 := hfac_red
        _ = 2 * (2 ^ (m₃ - 1) * 5 ^ v₅ * k₀) ^ 2 * a_red ^ 2 := by rw [hk_eq]
        _ = 8 * (2 ^ (m₃ - 2) * 5 ^ v₅ * k₀ * a_red) ^ 2 := by
            have hm3_ge2 : 2 ≤ m₃ := by linarith only [hm₃_ge, he_ge3]
            have hexp : m₃ - 2 + 1 = m₃ - 1 := by generalize m₃ = xm at hm3_ge2 ⊢; omega
            have h2p : 2 ^ (m₃ - 1) = 2 * 2 ^ (m₃ - 2) := by rw [← pow_succ', hexp]
            rw [h2p]; ring
    exact mul_left_cancel₀ (by decide) hmul
  obtain ⟨⟨X, hAX⟩, ⟨Y, hBY⟩⟩ := pp6_coprime_mul_eq_sq hcop_AB hA_pos hB_pos hAB_sq
  have hX_pos : 0 < X := Nat.pos_of_ne_zero fun h0 => by
    rw [h0] at hAX; simp at hAX; exact absurd hAX (Nat.ne_of_gt hA_pos)
  have hY_pos : 0 < Y := Nat.pos_of_ne_zero fun h0 => by
    rw [h0] at hBY; simp at hBY; exact absurd hBY (Nat.ne_of_gt hB_pos)
  have hH_sum : H_red + a3_red = 4 * Y ^ 2 := by rw [← hB_eq, hBY]
  have hH_diff : H_red - a3_red = 2 * X ^ 2 := by rw [← hA_eq, hAX]
  have hX_odd : Odd X := by
    rcases Nat.even_or_odd X with ⟨r, hr⟩ | hodd
    · exfalso
      have h2A : 2 ∣ A := by rw [hAX, hr]; exact ⟨2 * r ^ 2, by ring⟩
      rcases hA_odd with ⟨q, hq⟩; rw [hq] at h2A; omega
    · exact hodd
  have hcop_X_2Y : Nat.Coprime X (2 * Y) := by
    have hcop_XY : Nat.Coprime X Y := by
      rw [hAX, hBY] at hcop_AB
      exact (Nat.coprime_pow_right_iff (by decide : 0 < 2) X Y).mp
        ((Nat.coprime_pow_left_iff (by decide : 0 < 2) X (Y ^ 2)).mp hcop_AB)
    have hcop_X2 : Nat.Coprime X 2 := by
      have hnot2 : ¬ 2 ∣ X := by rcases hX_odd with ⟨r, hr⟩; omega
      exact (hp2.coprime_iff_not_dvd.mpr hnot2).symm
    exact hcop_X2.mul_right hcop_XY
  have hXY_eq : X * Y = 2 ^ (m₃ - 2) * 5 ^ v₅ * k₀ * a_red := by
    have hsq : (X * Y) ^ 2 = (2 ^ (m₃ - 2) * 5 ^ v₅ * k₀ * a_red) ^ 2 := by
      calc (X * Y) ^ 2 = X ^ 2 * Y ^ 2 := by ring
        _ = A * B := by rw [← hAX, ← hBY]
        _ = (2 ^ (m₃ - 2) * 5 ^ v₅ * k₀ * a_red) ^ 2 := hAB_sq
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
  -- Step 4: Exact prime-power extraction X = 5^(N/2) * X₀, Y = 2^(m₃-2+v₂a) * Y₀
  have hv5_X : X.factorization 5 = N / 2 := by
    have h5_not_Y : ¬ 5 ∣ Y := by
      intro h5Y
      have h5_sum : 5 ∣ H_red + a3_red := by rw [hH_sum]; exact dvd_mul_of_dvd_right (dvd_pow h5Y (by decide)) 4
      -- contradicts ¬ 5 ∣ H_red + a3_red (as 5 ∣ H_red - a3_red and ¬ 5 ∣ H_red)
      have h5t : 5 ∣ t := by
        rw [ht_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) 2) _
      have h5U : 5 ∣ U := by
        dsimp [U, M]
        have h5M : 5 ∣ 10 ^ m₃ := dvd_trans (by decide : 5 ∣ 10) (dvd_pow_self 10 (by omega))
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h5M _) _
      have h5diff : 5 ∣ H_red - a3_red := by
        have hsub : H_red - a3_red = U * a_red - t * H_red := by omega
        rw [hsub]; exact Nat.dvd_sub (dvd_mul_of_dvd_left h5U _) (dvd_mul_of_dvd_left h5t _)
      have h5_2H : 5 ∣ 2 * H_red := by
        have : 2 * H_red = (H_red + a3_red) + (H_red - a3_red) := by omega
        rw [this]; exact dvd_add h5_sum h5diff
      have h5H : 5 ∣ H_red := (hp5.dvd_mul.mp h5_2H).resolve_left (by decide)
      have h5a3 : 5 ∣ a3_red := by
        have : a3_red = H_red - (H_red - a3_red) := (Nat.sub_sub_self (le_of_lt hH_gt_a3)).symm
        rw [this]; exact Nat.dvd_sub h5H h5diff
      obtain ⟨_, ⟨_, hcop_red, _, _, _, _, _⟩, _⟩ := proportional_prefix_lemma_P0 h
      change Nat.Coprime H_red a3_red at hcop_red
      have := Nat.dvd_gcd h5H h5a3; rw [hcop_red.gcd_eq_one] at this; omega
    have hfac := congrArg (fun n => n.factorization 5) hXY_eq
    rw [Nat.factorization_mul (Nat.ne_of_gt hX_pos) (Nat.ne_of_gt hY_pos),
      Nat.factorization_mul (by positivity) (Nat.ne_of_gt ha_red_pos),
      Nat.factorization_mul (by positivity) (by omega),
      Nat.factorization_mul (by positivity) (by positivity)] at hfac
    have h5_not_k0 : ¬ 5 ∣ k₀ := by
      have ⟨_, hk0_cop10_raw, _, _, _, _, _⟩ := pp_5adic_valuation_and_unit_lock h
      change Nat.Coprime (k / (2 ^ k.factorization 2 * 5 ^ v₅)) 10 at hk0_cop10_raw
      rw [hv2_caseB] at hk0_cop10_raw
      have hk0_cop10 : Nat.Coprime k₀ 10 := hk0_cop10_raw
      intro h5; have := Nat.dvd_gcd h5 (by decide : 5 ∣ 10); rw [hk0_cop10.gcd_eq_one] at this; omega
    have h5_not_2p : ¬ 5 ∣ 2 ^ (m₃ - 2) := fun h5 => by have := hp5.dvd_of_dvd_pow h5; omega
    simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd h5_not_Y, add_zero,
      Nat.factorization_eq_zero_of_not_dvd h5_not_2p, zero_add,
      hp5.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h5_not_k0, hv5_ared] at hfac
    omega
  have hv2_Y : Y.factorization 2 = m₃ - 2 + v₂a := by
    have hfac := congrArg (fun n => n.factorization 2) hH_sum
    rw [Nat.factorization_mul (by decide) (by positivity), Nat.factorization_pow, hv2_sum] at hfac
    have hv2_4 : (4 : ℕ).factorization 2 = 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, hp2.factorization_pow, Finsupp.single_eq_same]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hv2_4] at hfac
    omega
  have h5N2_dvd_X : 5 ^ (N / 2) ∣ X := by rw [← hv5_X]; exact Nat.ordProj_dvd X 5
  have h2Y_dvd_Y : 2 ^ (m₃ - 2 + v₂a) ∣ Y := by rw [← hv2_Y]; exact Nat.ordProj_dvd Y 2
  set X₀ := X / 5 ^ (N / 2)
  set Y₀ := Y / 2 ^ (m₃ - 2 + v₂a)
  have hX_split : X = 5 ^ (N / 2) * X₀ := (Nat.mul_div_cancel' h5N2_dvd_X).symm
  have hY_split : Y = 2 ^ (m₃ - 2 + v₂a) * Y₀ := (Nat.mul_div_cancel' h2Y_dvd_Y).symm
  have hX0Y0_eq : X₀ * Y₀ = k₀ * a_prime := by
    have hmul : (2 ^ (m₃ - 2 + v₂a) * 5 ^ (N / 2)) * (X₀ * Y₀) =
        (2 ^ (m₃ - 2 + v₂a) * 5 ^ (N / 2)) * (k₀ * a_prime) := by
      calc (2 ^ (m₃ - 2 + v₂a) * 5 ^ (N / 2)) * (X₀ * Y₀)
          = (5 ^ (N / 2) * X₀) * (2 ^ (m₃ - 2 + v₂a) * Y₀) := by ring
        _ = X * Y := by rw [← hX_split, ← hY_split]
        _ = 2 ^ (m₃ - 2) * 5 ^ v₅ * k₀ * (2 ^ v₂a * 5 ^ v₅a * a_prime) := by rw [hXY_eq, ha_red_eq]
        _ = (2 ^ (m₃ - 2) * 2 ^ v₂a) * (5 ^ v₅ * 5 ^ v₅a) * (k₀ * a_prime) := by ring
        _ = (2 ^ (m₃ - 2 + v₂a) * 5 ^ (N / 2)) * (k₀ * a_prime) := by
            rw [← pow_add, ← pow_add]
            congr 2; congr 1; omega
    exact mul_left_cancel₀ (by positivity) hmul
  have hcop_X0Y0 : Nat.Coprime X₀ Y₀ := by
    have hcop_XY : Nat.Coprime X Y := hcop_X_2Y.coprime_dvd_right (dvd_mul_left Y 2)
    exact hcop_XY.coprime_dvd_left (Nat.div_dvd_of_dvd h5N2_dvd_X)
      |>.coprime_dvd_right (Nat.div_dvd_of_dvd h2Y_dvd_Y)
  -- Step 5: Split k₀ = kX * kY and a_prime = aX * aY via gcd with X₀, Y₀
  set kX := Nat.gcd k₀ X₀
  set kY := Nat.gcd k₀ Y₀
  have hkX_dvd_X0 : kX ∣ X₀ := Nat.gcd_dvd_right k₀ X₀
  have hkY_dvd_Y0 : kY ∣ Y₀ := Nat.gcd_dvd_right k₀ Y₀
  set aX := X₀ / kX
  set aY := Y₀ / kY
  have hX0_eq : X₀ = kX * aX := (Nat.mul_div_cancel' hkX_dvd_X0).symm
  have hY0_eq : Y₀ = kY * aY := (Nat.mul_div_cancel' hkY_dvd_Y0).symm
  have hk0_split : k₀ = kX * kY := by
    have hdvd : k₀ ∣ X₀ * Y₀ := ⟨a_prime, hX0Y0_eq⟩
    have h1 : Nat.gcd k₀ (X₀ * Y₀) = k₀ := Nat.gcd_eq_left hdvd
    rw [← h1]
    exact hcop_X0Y0.gcd_mul k₀
  have hap_split : a_prime = aX * aY := by
    have h1 : k₀ * a_prime = k₀ * (aX * aY) := by
      calc k₀ * a_prime = X₀ * Y₀ := hX0Y0_eq.symm
        _ = (kX * aX) * (kY * aY) := by rw [hX0_eq, hY0_eq]
        _ = (kX * kY) * (aX * aY) := by ring
        _ = k₀ * (aX * aY) := by rw [← hk0_split]
    exact mul_left_cancel₀ (by omega) h1
  have hX_final : X = 5 ^ (N / 2) * kX * aX := by rw [hX_split, hX0_eq]; ring
  have hY_final : Y = 2 ^ (m₃ - 2 + v₂a) * kY * aY := by rw [hY_split, hY0_eq]; ring
  have hcop_kXaX_kYaY : Nat.Coprime (kX * aX) (kY * aY) := by rw [← hX0_eq, ← hY0_eq]; exact hcop_X0Y0
  have haX_pos : 0 < aX := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at hap_split; exact absurd hap_split (Nat.ne_of_gt ha_prime_pos)
  have haY_pos : 0 < aY := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hap_split; exact absurd hap_split (Nat.ne_of_gt ha_prime_pos)
  have hkX_pos : 0 < kX := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at hk0_split; omega
  have hkY_pos : 0 < kY := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hk0_split; omega
  -- Step 6: Substitute H_red = 2 Y^2 + X^2, a3_red = 2 Y^2 - X^2 into word equation
  have hword_XY : 2 * t * Y ^ 2 + (t + 2) * X ^ 2 = U * a_red := by
    have h2H : 2 * H_red = 4 * Y ^ 2 + 2 * X ^ 2 := by omega
    have h2a3 : 2 * a3_red = 4 * Y ^ 2 - 2 * X ^ 2 := by omega
    have hH_val : H_red = 2 * Y ^ 2 + X ^ 2 := by omega
    have ha3_val : a3_red = 2 * Y ^ 2 - X ^ 2 := by omega
    have h2Y_ge : X ^ 2 ≤ 2 * Y ^ 2 := by omega
    zify [h2Y_ge] at ha3_val
    have hwZ : ((t : ℤ) + 1) * (H_red : ℤ) = (U : ℤ) * (a_red : ℤ) + (a3_red : ℤ) := by
      exact_mod_cast hword_red
    have hHZ : (H_red : ℤ) = 2 * (Y : ℤ) ^ 2 + (X : ℤ) ^ 2 := by exact_mod_cast hH_val
    have hZ : 2 * (t : ℤ) * (Y : ℤ) ^ 2 + ((t : ℤ) + 2) * (X : ℤ) ^ 2 = (U : ℤ) * (a_red : ℤ) := by
      rw [hHZ, ha3_val] at hwZ; linarith only [hwZ]
    exact_mod_cast hZ
  have ht2_eq : t + 2 = 2 ^ (M₂ + 1) * q_B := by
    calc t + 2 = 2 * (5 ^ N * t₀ + 1) := by rw [ht_eq]; ring
      _ = 2 * (2 ^ M₂ * q_B) := by rw [← hqB_mul]
      _ = 2 ^ (M₂ + 1) * q_B := by rw [pow_succ']; ring
  have hred_eq : 2 ^ (m₃ - s₃ - 2 + v₂a) * t₀ * kY ^ 2 * aY ^ 2 + q_B * kX ^ 2 * aX ^ 2 =
      5 ^ (N / 2 + s₃) * (10 * E + 1) * aX * aY := by
    have hmul : (2 ^ (M₂ + 1) * 5 ^ N) * (2 ^ (m₃ - s₃ - 2 + v₂a) * t₀ * kY ^ 2 * aY ^ 2 +
        q_B * kX ^ 2 * aX ^ 2) =
        (2 ^ (M₂ + 1) * 5 ^ N) * (5 ^ (N / 2 + s₃) * (10 * E + 1) * aX * aY) := by
      have h2exp : (M₂ + 1) + (m₃ - s₃ - 2 + v₂a) = 2 + 2 * (m₃ - 2 + v₂a) :=
        pp6_arith_h2exp m₃ s₃ v₂a e hm₃_ge he_ge3 hs3_lt
      have h5exp_X : 2 * (N / 2) = N := by rcases hev_N with ⟨r, hr⟩; omega
      have h5exp_U : N + (N / 2 + s₃) = m₃ + s₃ + v₅a := by
        rcases hev_N with ⟨r, hr⟩
        exact pp6_arith_h5exp m₃ v₅ s₃ r hv5_le hr
      have h2exp_U : M₂ + 1 = m₃ + s₃ + v₂a :=
        pp6_arith_h2exp_U m₃ s₃ v₂a e hm₃_ge he_ge3
      have hL1 : (2 ^ (M₂ + 1) * 5 ^ N) * (2 ^ (m₃ - s₃ - 2 + v₂a) * t₀ * kY ^ 2 * aY ^ 2) =
          2 * t * Y ^ 2 := by
        rw [ht_eq, hY_final]
        calc (2 ^ (M₂ + 1) * 5 ^ N) * (2 ^ (m₃ - s₃ - 2 + v₂a) * t₀ * kY ^ 2 * aY ^ 2)
            = (2 ^ (M₂ + 1) * 2 ^ (m₃ - s₃ - 2 + v₂a)) * 5 ^ N * t₀ * kY ^ 2 * aY ^ 2 := by ring
          _ = 2 ^ (2 + 2 * (m₃ - 2 + v₂a)) * 5 ^ N * t₀ * kY ^ 2 * aY ^ 2 := by rw [← pow_add, h2exp]
          _ = 2 * (2 * 5 ^ N * t₀) * (2 ^ (m₃ - 2 + v₂a) * kY * aY) ^ 2 := by
              rw [pow_add, pow_mul']; ring
      have hL2 : (2 ^ (M₂ + 1) * 5 ^ N) * (q_B * kX ^ 2 * aX ^ 2) = (t + 2) * X ^ 2 := by
        rw [ht2_eq, hX_final]
        calc (2 ^ (M₂ + 1) * 5 ^ N) * (q_B * kX ^ 2 * aX ^ 2)
            = 2 ^ (M₂ + 1) * q_B * (5 ^ (2 * (N / 2)) * kX ^ 2 * aX ^ 2) := by rw [h5exp_X]; ring
          _ = 2 ^ (M₂ + 1) * q_B * (5 ^ (N / 2) * kX * aX) ^ 2 := by rw [pow_mul']; ring
      have hR : (2 ^ (M₂ + 1) * 5 ^ N) * (5 ^ (N / 2 + s₃) * (10 * E + 1) * aX * aY) =
          U * a_red := by
        rw [ha_red_eq, hap_split]
        have hMR : M * R = 2 ^ (m₃ + s₃) * 5 ^ (m₃ + s₃) := by
          dsimp [M, R]; rw [← pow_add, show (10 : ℕ) = 2 * 5 by decide, mul_pow]
        dsimp [U]
        calc (2 ^ (M₂ + 1) * 5 ^ N) * (5 ^ (N / 2 + s₃) * (10 * E + 1) * aX * aY)
            = 2 ^ (m₃ + s₃ + v₂a) * (5 ^ N * 5 ^ (N / 2 + s₃)) * (10 * E + 1) * (aX * aY) := by
                rw [h2exp_U]; ring
          _ = (2 ^ (m₃ + s₃) * 2 ^ v₂a) * (5 ^ (m₃ + s₃) * 5 ^ v₅a) * (10 * E + 1) * (aX * aY) := by
                rw [← pow_add, h5exp_U, pow_add 2 (m₃ + s₃) v₂a, pow_add 5 (m₃ + s₃) v₅a]
          _ = (10 * E + 1) * (2 ^ (m₃ + s₃) * 5 ^ (m₃ + s₃)) * (2 ^ v₂a * 5 ^ v₅a * (aX * aY)) := by ring
          _ = (10 * E + 1) * M * R * (2 ^ v₂a * 5 ^ v₅a * (aX * aY)) := by rw [← hMR]; ring
      rw [mul_add, hL1, hL2, hR, hword_XY]
    exact mul_left_cancel₀ (by positivity) hmul
  -- Step 7: Divisibility aX ∣ t₀, aY ∣ q_B and W_pos, W_neg
  have haX_dvd_t0 : aX ∣ t₀ := by
    have haX_dvd_lhs1 : aX ∣ 2 ^ (m₃ - s₃ - 2 + v₂a) * t₀ * kY ^ 2 * aY ^ 2 := by
      have h1 : aX ∣ 5 ^ (N / 2 + s₃) * (10 * E + 1) * aX * aY := ⟨5 ^ (N / 2 + s₃) * (10 * E + 1) * aY, by ring⟩
      have h2 : aX ∣ q_B * kX ^ 2 * aX ^ 2 := ⟨q_B * kX ^ 2 * aX, by ring⟩
      have hsub : 2 ^ (m₃ - s₃ - 2 + v₂a) * t₀ * kY ^ 2 * aY ^ 2 =
          5 ^ (N / 2 + s₃) * (10 * E + 1) * aX * aY - q_B * kX ^ 2 * aX ^ 2 :=
        Nat.eq_sub_of_add_eq hred_eq
      rw [hsub]; exact Nat.dvd_sub h1 h2
    have hcop_aX_2 : Nat.Coprime aX 2 := by
      have hcop10 : Nat.Coprime aX 10 := ha_prime_cop10.coprime_dvd_left ⟨aY, hap_split⟩
      exact hcop10.coprime_dvd_right (by decide : 2 ∣ 10)
    have hcop_aX_kYaY : Nat.Coprime aX (kY * aY) :=
      hcop_kXaX_kYaY.coprime_dvd_left ⟨kX, by ring⟩
    have hcop_all : Nat.Coprime aX (2 ^ (m₃ - s₃ - 2 + v₂a) * (kY * aY) ^ 2) :=
      (hcop_aX_2.pow_right _).mul_right (hcop_aX_kYaY.pow_right 2)
    have hre : 2 ^ (m₃ - s₃ - 2 + v₂a) * t₀ * kY ^ 2 * aY ^ 2 =
        (2 ^ (m₃ - s₃ - 2 + v₂a) * (kY * aY) ^ 2) * t₀ := by ring
    rw [hre] at haX_dvd_lhs1
    exact hcop_all.dvd_of_dvd_mul_left haX_dvd_lhs1
  have haY_dvd_qB : aY ∣ q_B := by
    have haY_dvd_lhs2 : aY ∣ q_B * kX ^ 2 * aX ^ 2 := by
      have h1 : aY ∣ 5 ^ (N / 2 + s₃) * (10 * E + 1) * aX * aY := ⟨5 ^ (N / 2 + s₃) * (10 * E + 1) * aX, by ring⟩
      have h2 : aY ∣ 2 ^ (m₃ - s₃ - 2 + v₂a) * t₀ * kY ^ 2 * aY ^ 2 :=
        ⟨2 ^ (m₃ - s₃ - 2 + v₂a) * t₀ * kY ^ 2 * aY, by ring⟩
      have hsub : q_B * kX ^ 2 * aX ^ 2 =
          5 ^ (N / 2 + s₃) * (10 * E + 1) * aX * aY - 2 ^ (m₃ - s₃ - 2 + v₂a) * t₀ * kY ^ 2 * aY ^ 2 :=
        Nat.eq_sub_of_add_eq' hred_eq
      rw [hsub]; exact Nat.dvd_sub h1 h2
    have hcop_aY_kXaX : Nat.Coprime aY (kX * aX) :=
      hcop_kXaX_kYaY.symm.coprime_dvd_left ⟨kY, by ring⟩
    have hre : q_B * kX ^ 2 * aX ^ 2 = (kX * aX) ^ 2 * q_B := by ring
    rw [hre] at haY_dvd_lhs2
    exact (hcop_aY_kXaX.pow_right 2).dvd_of_dvd_mul_left haY_dvd_lhs2
  set W_pos := (t₀ / aX) * kY ^ 2 * aY
  set W_neg := (q_B / aY) * kX ^ 2 * aX
  have hqB_pos : 0 < q_B := by rcases hqB_odd with ⟨r, hr⟩; omega
  have hWpos_pos : 0 < W_pos := by
    have : 0 < t₀ / aX := Nat.div_pos (Nat.le_of_dvd (by omega) haX_dvd_t0) haX_pos
    positivity
  have hWneg_pos : 0 < W_neg := by
    have : 0 < q_B / aY := Nat.div_pos (Nat.le_of_dvd hqB_pos haY_dvd_qB) haY_pos
    positivity
  have hWpos_eq : W_pos * aX = t₀ * kY ^ 2 * aY := by
    dsimp [W_pos]
    have h1 : aX * (t₀ / aX) = t₀ := Nat.mul_div_cancel' haX_dvd_t0
    calc (t₀ / aX) * kY ^ 2 * aY * aX = (aX * (t₀ / aX)) * kY ^ 2 * aY := by ring
      _ = t₀ * kY ^ 2 * aY := by rw [h1]
  have hWneg_eq : W_neg * aY = q_B * kX ^ 2 * aX := by
    dsimp [W_neg]
    have h1 : aY * (q_B / aY) = q_B := Nat.mul_div_cancel' haY_dvd_qB
    calc (q_B / aY) * kX ^ 2 * aX * aY = (aY * (q_B / aY)) * kX ^ 2 * aX := by ring
      _ = q_B * kX ^ 2 * aX := by rw [h1]
  have hW_prod : W_pos * W_neg = t₀ * q_B * k₀ ^ 2 := by
    have h1 : (aX * aY) * (W_pos * W_neg) = (aX * aY) * (t₀ * q_B * k₀ ^ 2) := by
      calc (aX * aY) * (W_pos * W_neg) = (W_pos * aX) * (W_neg * aY) := by ring
        _ = (t₀ * kY ^ 2 * aY) * (q_B * kX ^ 2 * aX) := by rw [hWpos_eq, hWneg_eq]
        _ = (aX * aY) * (t₀ * q_B * (kX * kY) ^ 2) := by ring
        _ = (aX * aY) * (t₀ * q_B * k₀ ^ 2) := by rw [← hk0_split]
    exact mul_left_cancel₀ (by positivity) h1
  have hW_lin : 5 ^ (N / 2 + s₃) * (10 * E + 1) = 2 ^ (m₃ - s₃ - 2 + v₂a) * W_pos + W_neg := by
    have h1 : (aX * aY) * (5 ^ (N / 2 + s₃) * (10 * E + 1)) =
        (aX * aY) * (2 ^ (m₃ - s₃ - 2 + v₂a) * W_pos + W_neg) := by
      calc (aX * aY) * (5 ^ (N / 2 + s₃) * (10 * E + 1))
          = 5 ^ (N / 2 + s₃) * (10 * E + 1) * aX * aY := by ring
        _ = 2 ^ (m₃ - s₃ - 2 + v₂a) * t₀ * kY ^ 2 * aY ^ 2 + q_B * kX ^ 2 * aX ^ 2 := hred_eq.symm
        _ = 2 ^ (m₃ - s₃ - 2 + v₂a) * (t₀ * kY ^ 2 * aY) * aY + (q_B * kX ^ 2 * aX) * aX := by ring
        _ = 2 ^ (m₃ - s₃ - 2 + v₂a) * (W_pos * aX) * aY + (W_neg * aY) * aX := by rw [← hWpos_eq, ← hWneg_eq]
        _ = (aX * aY) * (2 ^ (m₃ - s₃ - 2 + v₂a) * W_pos + W_neg) := by ring
    exact mul_left_cancel₀ (by positivity) h1
  -- Step 8: Mod-8 lock q_B * a_prime ≡ 5^(N/2 + s₃) (mod 8)
  have hmod8 : (q_B * a_prime) % 8 = 5 ^ (N / 2 + s₃) % 8 := by
    have hexp3 : 3 ≤ m₃ - s₃ - 2 + v₂a := pp6_arith_hexp3 m₃ s₃ v₂a e hm₃_ge he_ge3 hs3_lt
    have h8_pow : 8 ∣ 2 ^ (m₃ - s₃ - 2 + v₂a) := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact Nat.pow_dvd_pow 2 hexp3
    have h8_E : 8 ∣ 10 * E := by
      have h10e : 8 ∣ 10 ^ 3 := by decide
      have hE : 10 ^ 3 ∣ E := Nat.pow_dvd_pow 10 he_ge3
      exact dvd_mul_of_dvd_right (dvd_trans h10e hE) 10
    have hWneg_mod8 : W_neg % 8 = 5 ^ (N / 2 + s₃) % 8 := by
      rcases h8_pow with ⟨r1, hr1⟩
      rcases h8_E with ⟨r2, hr2⟩
      have h1 : 8 * (5 ^ (N / 2 + s₃) * r2) + 5 ^ (N / 2 + s₃) = 8 * (r1 * W_pos) + W_neg := by
        calc 8 * (5 ^ (N / 2 + s₃) * r2) + 5 ^ (N / 2 + s₃)
            = 5 ^ (N / 2 + s₃) * (8 * r2 + 1) := by ring
          _ = 5 ^ (N / 2 + s₃) * (10 * E + 1) := by rw [← hr2]
          _ = 2 ^ (m₃ - s₃ - 2 + v₂a) * W_pos + W_neg := hW_lin
          _ = (8 * r1) * W_pos + W_neg := by rw [hr1]
          _ = 8 * (r1 * W_pos) + W_neg := by ring
      have h2 := congrArg (· % 8) h1
      simp only [Nat.mul_add_mod] at h2
      exact h2.symm
    have hodd_sq8 : ∀ n : ℕ, n % 2 = 1 → n ^ 2 % 8 = 1 := by
      intro n hn
      have : n % 8 < 8 := Nat.mod_lt n (by decide)
      have hodd8 : (n % 8) % 2 = 1 := by omega
      rw [Nat.pow_mod]
      interval_cases (n % 8) <;> omega
    have haY_odd : aY % 2 = 1 := by
      have hcop2 : Nat.Coprime aY 2 := (ha_prime_cop10.coprime_dvd_left ⟨aX, by rw [hap_split]; ring⟩).coprime_dvd_right (by decide : 2 ∣ 10)
      by_contra h2
      have : 2 ∣ aY := by omega
      have := Nat.dvd_gcd this (dvd_refl 2); rw [hcop2.gcd_eq_one] at this; omega
    have hkX_odd : kX % 2 = 1 := by
      have h2_not : ¬ 2 ∣ kX := fun h2 => by
        have : 2 ∣ k₀ := dvd_trans h2 ⟨kY, hk0_split⟩; omega
      omega
    have haY_sq8 : aY ^ 2 % 8 = 1 := hodd_sq8 aY haY_odd
    have hkX_sq8 : kX ^ 2 % 8 = 1 := hodd_sq8 kX hkX_odd
    have hmul_aY : W_neg * aY ^ 2 = (q_B * a_prime) * kX ^ 2 := by
      calc W_neg * aY ^ 2 = (W_neg * aY) * aY := by ring
        _ = (q_B * kX ^ 2 * aX) * aY := by rw [hWneg_eq]
        _ = (q_B * (aX * aY)) * kX ^ 2 := by ring
        _ = (q_B * a_prime) * kX ^ 2 := by rw [← hap_split]
    have hmod := congrArg (· % 8) hmul_aY
    rw [Nat.mul_mod W_neg (aY ^ 2) 8, Nat.mul_mod (q_B * a_prime) (kX ^ 2) 8,
      haY_sq8, hkX_sq8, hWneg_mod8] at hmod
    simp only [mul_one, Nat.mod_mod] at hmod
    exact hmod.symm
  exact ⟨X, Y, kX, kY, aX, aY, W_pos, W_neg,
    hX_pos, hY_pos, hcop_X_2Y, hH_sum, hH_diff, ha_red_eq, ha_prime_cop10,
    hk0_split, hap_split, hcop_kXaX_kYaY, hX_final, hY_final,
    haX_dvd_t0, haY_dvd_qB, hWpos_pos, hWneg_pos, hWpos_eq, hWneg_eq,
    hW_prod, hW_lin, hmod8⟩

/-! ### 5. Theorem P6 (Part II): Proposition P6.2 (Φ₅ Infinite 5-Power Tower Criterion) & Small Certified Towers -/

/-- Inductive core of **Proposition P6.2**:
If `m ≥ 1` is odd and every prime `p ∣ (10^m + 1)` satisfies `p % 5 = 1 ∨ p % 5 = 4`,
then for every `r : ℕ`, every prime `p ∣ (10^(m * 5^r) + 1)` satisfies `p % 5 = 1 ∨ p % 5 = 4`. -/
theorem pp_phi5_tower_all_primes_mod5 {m : ℕ} (hm_pos : 1 ≤ m)
    (hbase : ∀ p : ℕ, p.Prime → p ∣ 10 ^ m + 1 → p % 5 = 1 ∨ p % 5 = 4) :
    ∀ (r p : ℕ), p.Prime → p ∣ 10 ^ (m * 5 ^ r) + 1 → p % 5 = 1 ∨ p % 5 = 4 := by
  intro r
  induction r with
  | zero =>
    intro p hp hpdvd
    simpa using hbase p hp (by simpa using hpdvd)
  | succ r ih =>
    intro p hp hpdvd
    set y := 10 ^ (m * 5 ^ r)
    have hy_ge10 : 10 ≤ y := by
      have h1 : 1 ≤ m * 5 ^ r := Nat.mul_pos hm_pos (by positivity)
      exact le_trans (by decide : 10 ≤ 10 ^ 1) (Nat.pow_le_pow_right (by decide) h1)
    have hpow5 : 10 ^ (m * 5 ^ (r + 1)) + 1 = y ^ 5 + 1 := by
      dsimp [y]; rw [pow_succ, ← mul_assoc, pow_mul]
    rw [hpow5] at hpdvd
    -- Factor y^5 + 1 = (y + 1) * (y^4 - y^3 + y^2 - y + 1) in ℕ
    have hphi5_nat : y ^ 5 + 1 = (y + 1) * (y ^ 4 - y ^ 3 + y ^ 2 - y + 1) := by
      have hy3 : y ^ 3 ≤ y ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      have hy1 : y ≤ y ^ 4 - y ^ 3 + y ^ 2 := by
        have : y ≤ y ^ 2 := by nlinarith only [hy_ge10]
        omega
      zify [hy3, hy1]; ring
    rw [hphi5_nat] at hpdvd
    rcases hp.dvd_mul.mp hpdvd with hd1 | hd2
    · exact ih p hp hd1
    · -- Prime p ∣ (y^4 - y^3 + y^2 - y + 1): show p % 5 = 1
      left
      have h5_dvd_y : 5 ∣ y := by
        have h1 : 1 ≤ m * 5 ^ r := Nat.mul_pos hm_pos (by positivity)
        exact dvd_trans (by decide : 5 ∣ 10) (dvd_pow_self 10 (by omega))
      have hp_ne5 : p ≠ 5 := by
        intro h5; subst h5
        have h1 : (y ^ 4 - y ^ 3 + y ^ 2 - y + 1) % 5 = 1 := by
          rcases h5_dvd_y with ⟨q, hq⟩
          have hy3 : y ^ 3 ≤ y ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
          have hy1 : y ≤ y ^ 4 - y ^ 3 + y ^ 2 := by
            have : y ≤ y ^ 2 := by nlinarith only [hy_ge10]
            omega
          have hZ : ((y ^ 4 - y ^ 3 + y ^ 2 - y + 1 : ℕ) : ℤ) =
              5 * (125 * (q : ℤ) ^ 4 - 25 * (q : ℤ) ^ 3 + 5 * (q : ℤ) ^ 2 - (q : ℤ)) + 1 := by
            zify [hy3, hy1]; rw [hq]; push_cast; ring
          have hmod := congrArg (· % (5 : ℤ)) hZ
          omega
        rcases hd2 with ⟨q, hq⟩; omega
      have : Fact p.Prime := ⟨hp⟩
      have hy5_zmod : ((y : ZMod p) ^ 5) = -1 := by
        have h0 : ((y ^ 5 + 1 : ℕ) : ZMod p) = 0 := by
          rw [ZMod.natCast_eq_zero_iff, hphi5_nat]; exact dvd_mul_of_dvd_right hd2 _
        push_cast at h0
        exact eq_neg_of_add_eq_zero_left h0
      set u : ZMod p := -(y : ZMod p)
      have hu5 : u ^ 5 = 1 := by
        dsimp [u]; rw [neg_pow, show (-1 : ZMod p) ^ 5 = -1 by norm_num, hy5_zmod]; ring
      have hu_ne0 : u ≠ 0 := by
        intro h0; rw [h0] at hu5; norm_num at hu5
      have hu_ne1 : u ≠ 1 := by
        intro h1
        have hy_neg1 : (y : ZMod p) = -1 := by dsimp [u] at h1; linear_combination -h1
        have h0 : ((y ^ 4 - y ^ 3 + y ^ 2 - y + 1 : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ p).mpr hd2
        have hy3 : y ^ 3 ≤ y ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
        have hy1 : y ≤ y ^ 4 - y ^ 3 + y ^ 2 := by
          have : y ≤ y ^ 2 := by nlinarith only [hy_ge10]
          omega
        have hcast : ((y ^ 4 - y ^ 3 + y ^ 2 - y + 1 : ℕ) : ZMod p) =
            (y : ZMod p) ^ 4 - (y : ZMod p) ^ 3 + (y : ZMod p) ^ 2 - (y : ZMod p) + 1 := by
          have hZ : ((y ^ 4 - y ^ 3 + y ^ 2 - y + 1 : ℕ) : ℤ) =
              (y : ℤ) ^ 4 - (y : ℤ) ^ 3 + (y : ℤ) ^ 2 - (y : ℤ) + 1 := by zify [hy3, hy1]
          have hZmod := congrArg (Int.cast : ℤ → ZMod p) hZ
          simpa using hZmod
        rw [hcast, hy_neg1] at h0
        have h5_zero : ((5 : ℕ) : ZMod p) = 0 := by
          have : (-1 : ZMod p) ^ 4 - (-1 : ZMod p) ^ 3 + (-1 : ZMod p) ^ 2 - (-1 : ZMod p) + 1 = 5 := by ring
          rw [this] at h0; simpa using h0
        have hp5 : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp h5_zero
        have hle := Nat.le_of_dvd (by decide) hp5
        have hge2 := hp.two_le
        interval_cases p <;> first | exact hp_ne5 rfl | exact absurd hp (by decide) | exact absurd hp5 (by decide)
      -- Lift u to (ZMod p)ˣ; its order divides 5 and ≠ 1, so orderOf = 5 ∣ p - 1
      let u_unit : (ZMod p)ˣ := Units.mk0 u hu_ne0
      have hu_unit5 : u_unit ^ 5 = 1 := by ext; exact hu5
      have hu_unit_ne1 : u_unit ≠ 1 := by intro h1; apply hu_ne1; exact congrArg Units.val h1
      have hord_dvd5 : orderOf u_unit ∣ 5 := orderOf_dvd_of_pow_eq_one hu_unit5
      have hord_ne1 : orderOf u_unit ≠ 1 := by
        intro h1; exact hu_unit_ne1 (orderOf_eq_one_iff.mp h1)
      have hord_eq5 : orderOf u_unit = 5 := by
        rcases (Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 5) hord_ne1).mp hord_dvd5 with h5
        exact h5.symm
      have h5_dvd_card : 5 ∣ Fintype.card (ZMod p)ˣ := by
        rw [← hord_eq5]; exact orderOf_dvd_card
      rw [ZMod.card_units p] at h5_dvd_card
      have hp_ge2 := hp.two_le
      rcases h5_dvd_card with ⟨q, hq⟩
      omega

/-- **Proposition P6.2 (Infinite 5-Power Tower Closure Criterion)**:
If `m ≥ 1` is odd and every prime `p ∣ (10^m + 1)` satisfies `p % 5 = 1 ∨ p % 5 = 4`,
then for every `r : ℕ`, NO coprime Base-10 proportional-prefix solution `IsSolution a a a₃ b b b₃`
has `numDigits b = m * 5^r`. -/
theorem proportional_prefix_phi5_tower_false {m r a a₃ b b₃ : ℕ} (hm_pos : 1 ≤ m)
    (hbase : ∀ p : ℕ, p.Prime → p ∣ 10 ^ m + 1 → p % 5 = 1 ∨ p % 5 = 4)
    (h : IsSolution a a a₃ b b b₃) (he : numDigits b = m * 5 ^ r) : False := by
  have ⟨⟨_, hk0_t0, _, _, _, _, _, hmod40, hk0_ge7, _⟩, _, _, _⟩ := proportional_prefix_caseB_locks h
  set k₀ := (b₃ / b) / (2 ^ (numDigits b₃ - 1) * 5 ^ (b₃ / b).factorization 5)
  have hk0_dvd : k₀ ∣ 10 ^ (m * 5 ^ r) + 1 := ⟨(10 ^ numDigits b + 1) / k₀, by rw [← he]; exact hk0_t0.symm⟩
  -- Any positive n whose prime factors all satisfy p % 5 ∈ {1, 4} satisfies n % 5 ∈ {1, 4}
  have hprod_mod5 : ∀ n : ℕ, 0 < n → (∀ p : ℕ, p.Prime → p ∣ n → p % 5 = 1 ∨ p % 5 = 4) →
      n % 5 = 1 ∨ n % 5 = 4 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn hpr
      by_cases hn1 : n = 1
      · subst hn1; exact Or.inl rfl
      · have hpf : n.minFac.Prime := Nat.minFac_prime hn1
        have hpdvd : n.minFac ∣ n := Nat.minFac_dvd n
        have hp5 := hpr n.minFac hpf hpdvd
        have hq_pos : 0 < n / n.minFac := Nat.div_pos (Nat.le_of_dvd hn hpdvd) hpf.pos
        have hq_lt : n / n.minFac < n := Nat.div_lt_self hn hpf.one_lt
        have hq5 := ih (n / n.minFac) hq_lt hq_pos (fun p hp hpq => hpr p hp (dvd_trans hpq (Nat.div_dvd_of_dvd hpdvd)))
        have hmul : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' hpdvd
        rw [← hmul, Nat.mul_mod]
        rcases hp5 with hp5 | hp5 <;> rcases hq5 with hq5 | hq5 <;> rw [hp5, hq5] <;> decide
  have hk0_mod5 := hprod_mod5 k₀ (by omega) (fun p hp hpk =>
    pp_phi5_tower_all_primes_mod5 hm_pos hbase r p hp (dvd_trans hpk hk0_dvd))
  rcases hmod40 with ⟨h7, _⟩ | ⟨h23, _⟩ <;> omega

/-! ### 6. Certified Small Infinite 5-Power Towers (`m ∈ {1, 7, 13, 19}`) -/

private def pp6PowModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m, acc => acc % m
  | fuel + 1, b, e, m, acc =>
      if e = 0 then acc % m
      else if e % 2 = 1 then pp6PowModAux fuel ((b * b) % m) (e / 2) m ((acc * b) % m)
      else pp6PowModAux fuel ((b * b) % m) (e / 2) m acc

private def pp6PowMod (b e m : ℕ) : ℕ :=
  pp6PowModAux (e.log2 + 2) (b % m) e m (1 % m)

private lemma pp6PowModAux_eq : ∀ (fuel b e m acc : ℕ), e < 2 ^ fuel →
    pp6PowModAux fuel b e m acc = (acc * b ^ e) % m
  | 0, b, e, m, acc, hlt => by
      have he : e = 0 := by simp at hlt; omega
      subst he; simp [pp6PowModAux]
  | fuel + 1, b, e, m, acc, hlt => by
      unfold pp6PowModAux
      by_cases he : e = 0
      · subst he; simp
      · simp only [he, ↓reduceIte]
        have hlt2 : e / 2 < 2 ^ fuel := by rw [pow_succ] at hlt; omega
        split_ifs with hodd
        · rw [pp6PowModAux_eq fuel _ _ _ _ hlt2]
          have h1 : ((acc * b) % m * ((b * b) % m) ^ (e / 2)) % m =
              (acc * b * (b * b) ^ (e / 2)) % m := by
            rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
          rw [h1]
          have heq : acc * b * (b * b) ^ (e / 2) = acc * b ^ e := by
            have hpow : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by rw [← pow_two, ← pow_mul]
            rw [hpow, mul_assoc, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
          rw [heq]
        · rw [pp6PowModAux_eq fuel _ _ _ _ hlt2]
          have h1 : (acc * ((b * b) % m) ^ (e / 2)) % m = (acc * (b * b) ^ (e / 2)) % m := by
            rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
          rw [h1]
          have heq : (b * b) ^ (e / 2) = b ^ e := by
            rw [← pow_two, ← pow_mul, show 2 * (e / 2) = e by omega]
          rw [heq]

private lemma pp6PowMod_eq (b e m : ℕ) : pp6PowMod b e m = b ^ e % m := by
  unfold pp6PowMod
  have hlt : e < 2 ^ (e.log2 + 2) := by
    by_cases he : e = 0
    · subst he; decide
    · have h1 : e < 2 ^ (e.log2 + 1) := Nat.lt_log2_self
      have h2 : 2 ^ (e.log2 + 1) ≤ 2 ^ (e.log2 + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  rw [pp6PowModAux_eq _ _ _ _ _ hlt, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, one_mul,
    Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]

private def pp6Prod (l : List (ℕ × ℕ)) : ℕ :=
  l.foldr (fun x acc => x.1 ^ x.2 * acc) 1

private lemma pp6_prime_dvd_of_dvd_pp6Prod {q : ℕ} (hq : Nat.Prime q) :
    ∀ l : List (ℕ × ℕ), (∀ x ∈ l, Nat.Prime x.1) → q ∣ pp6Prod l → ∃ x ∈ l, q = x.1
  | [], _, hd => by
      simp [pp6Prod] at hd; exact absurd hd (by have := hq.one_lt; omega)
  | x :: xs, hpr, hd => by
      simp only [pp6Prod, List.foldr_cons] at hd
      rcases hq.dvd_mul.mp hd with h1 | h2
      · have hqx : q ∣ x.1 := hq.dvd_of_dvd_pow h1
        have hx : Nat.Prime x.1 := hpr x (by simp)
        exact ⟨x, by simp, (Nat.prime_dvd_prime_iff_eq hq hx).mp hqx⟩
      · obtain ⟨y, hy, hyq⟩ := pp6_prime_dvd_of_dvd_pp6Prod hq xs (fun z hz => hpr z (by simp [hz])) h2
        exact ⟨y, by simp [hy], hyq⟩

private lemma pp6_prime_of_lucas {p a : ℕ} (hp2 : 2 ≤ p) (l : List (ℕ × ℕ))
    (hprod : pp6Prod l = p - 1)
    (hpr : ∀ x ∈ l, Nat.Prime x.1)
    (hpow1 : pp6PowMod a (p - 1) p = 1)
    (hpow_ne : ∀ x ∈ l, pp6PowMod a ((p - 1) / x.1) p ≠ 1) :
    Nat.Prime p := by
  have : NeZero p := ⟨by omega⟩
  apply lucas_primality p (a : ZMod p)
  · have h1 : ((a ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff', ← pp6PowMod_eq, hpow1]
      exact (Nat.mod_eq_of_lt (by omega)).symm
    simpa using h1
  · intro q hq hqdvd heq
    rw [← hprod] at hqdvd
    obtain ⟨x, hxl, hqx⟩ := pp6_prime_dvd_of_dvd_pp6Prod hq l hpr hqdvd
    subst hqx
    have h1 : ((a ^ ((p - 1) / x.1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using heq
    rw [ZMod.natCast_eq_natCast_iff', ← pp6PowMod_eq, Nat.mod_eq_of_lt (by omega)] at h1
    exact hpow_ne x hxl h1

private lemma pp6_prime_859 : Nat.Prime 859 :=
  pp6_prime_of_lucas (a := 2) (by decide) [(2, 1), (3, 1), (11, 1), (13, 1)]
    (by decide)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> decide)
    (by decide)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> decide)

private lemma pp6_prime_909091 : Nat.Prime 909091 :=
  pp6_prime_of_lucas (a := 7) (by decide) [(2, 1), (3, 3), (5, 1), (7, 1), (13, 1), (37, 1)]
    (by decide)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

set_option maxRecDepth 20000 in
private lemma pp6_prime_1058313049 : Nat.Prime 1058313049 :=
  pp6_prime_of_lucas (a := 7) (by decide) [(2, 3), (3, 1), (13, 1), (919, 1), (3691, 1)]
    (by decide)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide)

/-- **Theorem P6 (Part II — Tower `m = 1`)**: No solution has `numDigits b = 5^r` (`∀ r ≥ 0`). -/
theorem proportional_prefix_tower_m1_false {r a a₃ b b₃ : ℕ}
    (h : IsSolution a a a₃ b b b₃) (he : numDigits b = 5 ^ r) : False := by
  apply proportional_prefix_phi5_tower_false (m := 1) (r := r) (by decide) _ h (by simpa using he)
  intro p hp hpdvd
  have h11 : 10 ^ 1 + 1 = 11 := by decide
  rw [h11] at hpdvd
  have heq : p = 11 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hpdvd
  subst heq; left; decide

/-- **Theorem P6 (Part II — Tower `m = 7`)**: No solution has `numDigits b = 7 * 5^r` (`∀ r ≥ 0`). -/
theorem proportional_prefix_tower_m7_false {r a a₃ b b₃ : ℕ}
    (h : IsSolution a a a₃ b b b₃) (he : numDigits b = 7 * 5 ^ r) : False := by
  apply proportional_prefix_phi5_tower_false (m := 7) (r := r) (by decide) _ h he
  intro p hp hpdvd
  have hfac : 10 ^ 7 + 1 = 11 * 909091 := by norm_num
  rw [hfac] at hpdvd
  rcases hp.dvd_mul.mp hpdvd with h1 | h2
  · have heq := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h1; subst heq; left; decide
  · have heq := (Nat.prime_dvd_prime_iff_eq hp pp6_prime_909091).mp h2; subst heq; left; decide

/-- **Theorem P6 (Part II — Tower `m = 13`)**: No solution has `numDigits b = 13 * 5^r` (`∀ r ≥ 0`). -/
theorem proportional_prefix_tower_m13_false {r a a₃ b b₃ : ℕ}
    (h : IsSolution a a a₃ b b b₃) (he : numDigits b = 13 * 5 ^ r) : False := by
  apply proportional_prefix_phi5_tower_false (m := 13) (r := r) (by decide) _ h he
  intro p hp hpdvd
  have hfac : 10 ^ 13 + 1 = 11 * 859 * 1058313049 := by norm_num
  rw [hfac] at hpdvd
  rcases hp.dvd_mul.mp hpdvd with h12 | h3
  · rcases hp.dvd_mul.mp h12 with h1 | h2
    · have heq := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h1; subst heq; left; decide
    · have heq := (Nat.prime_dvd_prime_iff_eq hp pp6_prime_859).mp h2; subst heq; right; decide
  · have heq := (Nat.prime_dvd_prime_iff_eq hp pp6_prime_1058313049).mp h3; subst heq; right; decide

private lemma pp6_prime_52579 : Nat.Prime 52579 :=
  pp6_prime_of_lucas (a := 2) (by decide) [(2, 1), (3, 2), (23, 1), (127, 1)]
    (by decide)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> decide)
    (by decide)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> decide)

set_option maxRecDepth 20000 in
private lemma pp6_prime_333667 : Nat.Prime 333667 :=
  pp6_prime_of_lucas (a := 2) (by decide) [(2, 1), (3, 3), (37, 1), (167, 1)]
    (by decide)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> decide)
    (by decide)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> decide)

set_option maxRecDepth 20000 in
/-- Lucas primality witness `a = 22` certifying `Nat.Prime 909090909090909091` (`(10^19 + 1) / 11`). -/
theorem pp_prime_p19 : Nat.Prime 909090909090909091 :=
  pp6_prime_of_lucas (a := 22) (by decide)
    [(2, 1), (3, 4), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (52579, 1), (333667, 1)]
    (by decide)
    (by intro x hx; simp at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · exact pp6_prime_52579
        · exact pp6_prime_333667)
    (by decide)
    (by intro x hx; simp at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

/-- **Theorem P6 (Part II — Tower `m = 19`)**: No solution has `numDigits b = 19 * 5^r` (`∀ r ≥ 0`). -/
theorem proportional_prefix_tower_m19_false {r a a₃ b b₃ : ℕ}
    (h : IsSolution a a a₃ b b b₃) (he : numDigits b = 19 * 5 ^ r) : False := by
  apply proportional_prefix_phi5_tower_false (m := 19) (r := r) (by decide) _ h he
  intro p hp hpdvd
  have hfac : 10 ^ 19 + 1 = 11 * 909090909090909091 := by norm_num
  rw [hfac] at hpdvd
  rcases hp.dvd_mul.mp hpdvd with h1 | h2
  · have heq := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h1; subst heq; left; decide
  · have heq := (Nat.prime_dvd_prime_iff_eq hp pp_prime_p19).mp h2; subst heq; left; decide

end ConcatConjecture
