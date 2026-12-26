/-
  ProportionalPrefix.lean
  Standalone Lean 4.36.0 proofs of the universal all-base proportional-prefix theorems
  (a₁ / b₁ = a₂ / b₂, which with coprimality forces a₁ = a₂ and b₁ = b₂):

  - Theorem P1 (`proportional_prefix_b_dvd_b3_base`, `proportional_prefix_b_dvd_b3`):
    In EVERY integer base β ≥ 2, b ∣ b₃ and (b₃ / b) ∣ (β^e + 1) * β^m₃ unconditionally.
  - Theorem P2 (`proportional_prefix_d_lt_e_false_base`, `proportional_prefix_d_lt_e_false`):
    In EVERY integer base β ≥ 2 (even without coprimality), d < e is impossible.

  Zero `sorry`, zero `admit`, zero `native_decide`, standard Lean axioms only.
-/
import ConcatConjecture.Statement
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

namespace ConcatConjecture

/-- Base-`β` concatenation of three positive integers with explicit widths `d₂`, `d₃`. -/
def concat3Base (β x₁ x₂ x₃ d₂ d₃ : ℕ) : ℕ :=
  x₁ * β ^ (d₂ + d₃) + x₂ * β ^ d₃ + x₃

private theorem one_le_numDigits {n : ℕ} (hn : 0 < n) : 1 ≤ numDigits n := by
  have hne : numDigits n ≠ 0 := by
    simp [numDigits, List.length_eq_zero_iff, Nat.digits_eq_nil_iff_eq_zero, Nat.ne_of_gt hn]
  omega

private theorem lt_ten_pow_numDigits (n : ℕ) : n < 10 ^ numDigits n :=
  (Nat.digits_length_le_iff (by decide : 1 < 10) n).mp le_rfl

private theorem ten_pow_pred_le_of_pos {n : ℕ} (hn : 0 < n) :
    10 ^ (numDigits n - 1) ≤ n := by
  rw [← Nat.lt_digits_length_iff (by decide : 1 < 10)]
  exact Nat.sub_lt (one_le_numDigits hn) (by decide)

/-! ### Theorem P1: Universal All-Base `b ∣ b₃` Divisibility Theorem -/

/-- **Theorem P1 (All-Base Version)**: In any integer base `β ≥ 2`, a coprime
proportional-prefix solution `(a, a, a₃) / (b, b, b₃)` unconditionally forces
`b ∣ b₃` and `(b₃ / b) ∣ (β^e + 1) * β^m₃`. -/
theorem proportional_prefix_b_dvd_b3_base
    {β a b a₃ b₃ d e n₃ m₃ : ℕ}
    (hβ : 2 ≤ β) (ha : 0 < a) (hb : 0 < b) (ha₃ : 0 < a₃) (hb₃ : 0 < b₃)
    (hcop : Nat.Coprime a b) (hcop₃ : Nat.Coprime a₃ b₃)
    (heq : ((a : ℚ) / b) ^ 2 + ((a : ℚ) / b) ^ 2 + ((a₃ : ℚ) / b₃) ^ 2 =
      ((concat3Base β a a a₃ d n₃ : ℚ) /
       (concat3Base β b b b₃ e m₃ : ℚ)) ^ 2) :
    b ∣ b₃ ∧ (b₃ / b) ∣ (β ^ e + 1) * β ^ m₃ := by
  set A := concat3Base β a a a₃ d n₃
  set B := concat3Base β b b b₃ e m₃
  have hB_eq : B = b * (β ^ e + 1) * β ^ m₃ + b₃ := by
    dsimp [B, concat3Base]; rw [pow_add]; ring
  have hA_pos : 0 < A := by
    dsimp [A, concat3Base]; positivity
  have hB_pos : 0 < B := by rw [hB_eq]; positivity
  set g := Nat.gcd b b₃
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b₃ hb
  set b' := b / g
  set b₃' := b₃ / g
  have hb_eq : g * b' = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left b b₃)
  have hb₃_eq : g * b₃' = b₃ := Nat.mul_div_cancel' (Nat.gcd_dvd_right b b₃)
  have hb'_pos : 0 < b' := Nat.pos_of_mul_pos_left (by rw [hb_eq]; exact hb)
  have hb₃'_pos : 0 < b₃' := Nat.pos_of_mul_pos_left (by rw [hb₃_eq]; exact hb₃)
  have hcop_b' : Nat.Coprime b' b₃' := Nat.coprime_div_gcd_div_gcd hg_pos
  set L := g * b' * b₃'
  have hL_pos : 0 < L := by positivity
  have hsq_nat : B ^ 2 * (2 * (b₃' * a) ^ 2 + (b' * a₃) ^ 2) = (L * A) ^ 2 := by
    have hq : ((B ^ 2 * (2 * (b₃' * a) ^ 2 + (b' * a₃) ^ 2) : ℕ) : ℚ) = (((L * A) ^ 2 : ℕ) : ℚ) := by
      have hb_q : (b : ℚ) ≠ 0 := by positivity
      have hb₃_q : (b₃ : ℚ) ≠ 0 := by positivity
      have hB_q : (B : ℚ) ≠ 0 := by positivity
      have hg_q : (g : ℚ) ≠ 0 := by positivity
      have hb_eq_q : (g : ℚ) * b' = b := by exact_mod_cast hb_eq
      have hb₃_eq_q : (g : ℚ) * b₃' = b₃ := by exact_mod_cast hb₃_eq
      have hL_q : (L : ℚ) = (g : ℚ) * b' * b₃' := by dsimp [L]; push_cast; ring
      have hrat : (2 * ((a : ℚ) / b) ^ 2 + ((a₃ : ℚ) / b₃) ^ 2) = ((A : ℚ) / B) ^ 2 := by
        linarith
      push_cast
      rw [hL_q]
      field_simp at hrat
      have hmul : (b : ℚ) ^ 2 * (b₃ : ℚ) ^ 2 * ((B : ℚ) ^ 2 * (2 * ((b₃' : ℚ) * a) ^ 2 + ((b' : ℚ) * a₃) ^ 2)) =
          (b : ℚ) ^ 2 * (b₃ : ℚ) ^ 2 * ((g : ℚ) * b' * b₃' * A) ^ 2 := by
        rw [← hb_eq_q, ← hb₃_eq_q] at hrat ⊢
        linear_combination (g : ℚ) ^ 2 * (b' : ℚ) ^ 2 * (b₃' : ℚ) ^ 2 * hrat
      exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hb_q) (pow_ne_zero 2 hb₃_q)) hmul
    exact Nat.cast_injective hq
  have hB_dvd_LA : B ∣ L * A := by
    have h2 : B ^ 2 ∣ (L * A) ^ 2 := ⟨2 * (b₃' * a) ^ 2 + (b' * a₃) ^ 2, hsq_nat.symm⟩
    exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp h2
  set H := L * A / B
  have hBH : B * H = L * A := Nat.mul_div_cancel' hB_dvd_LA
  have hH_sq : H ^ 2 = 2 * (b₃' * a) ^ 2 + (b' * a₃) ^ 2 := by
    have hmul : B ^ 2 * H ^ 2 = B ^ 2 * (2 * (b₃' * a) ^ 2 + (b' * a₃) ^ 2) := by
      calc B ^ 2 * H ^ 2 = (B * H) ^ 2 := by ring
        _ = (L * A) ^ 2 := by rw [hBH]
        _ = B ^ 2 * (2 * (b₃' * a) ^ 2 + (b' * a₃) ^ 2) := hsq_nat.symm
    exact mul_left_cancel₀ (pow_ne_zero 2 (Nat.ne_of_gt hB_pos)) hmul
  have hBH_red : (b' * (β ^ e + 1) * β ^ m₃ + b₃') * H = b' * b₃' * A := by
    have h1 : g * ((b' * (β ^ e + 1) * β ^ m₃ + b₃') * H) = g * (b' * b₃' * A) := by
      calc g * ((b' * (β ^ e + 1) * β ^ m₃ + b₃') * H)
          = (g * b' * (β ^ e + 1) * β ^ m₃ + g * b₃') * H := by ring
        _ = B * H := by rw [hb_eq, hb₃_eq, hB_eq]
        _ = L * A := hBH
        _ = g * (b' * b₃' * A) := by dsimp [L]; ring
    exact mul_left_cancel₀ (Nat.ne_of_gt hg_pos) h1
  have hb'_cop_fac : Nat.Coprime b' (b' * (β ^ e + 1) * β ^ m₃ + b₃') := by
    rw [show b' * (β ^ e + 1) * β ^ m₃ + b₃' = b₃' + ((β ^ e + 1) * β ^ m₃) * b' by ring]
    exact (Nat.coprime_add_mul_right_right b' b₃' ((β ^ e + 1) * β ^ m₃)).mpr hcop_b'
  have hb'_dvd_H : b' ∣ H := by
    have hd : b' ∣ (b' * (β ^ e + 1) * β ^ m₃ + b₃') * H := by
      rw [hBH_red]; exact ⟨b₃' * A, by ring⟩
    exact hb'_cop_fac.dvd_of_dvd_mul_left hd
  have hb'2_dvd : b' ^ 2 ∣ 2 * (b₃' * a) ^ 2 := by
    obtain ⟨u, hu⟩ := hb'_dvd_H
    have h1 : b' ^ 2 * u ^ 2 = 2 * (b₃' * a) ^ 2 + b' ^ 2 * a₃ ^ 2 := by
      calc b' ^ 2 * u ^ 2 = (b' * u) ^ 2 := by ring
        _ = H ^ 2 := by rw [hu]
        _ = 2 * (b₃' * a) ^ 2 + (b' * a₃) ^ 2 := hH_sq
        _ = 2 * (b₃' * a) ^ 2 + b' ^ 2 * a₃ ^ 2 := by ring
    exact (Nat.dvd_add_left ⟨a₃ ^ 2, rfl⟩).mp ⟨u ^ 2, h1.symm⟩
  have hcop_b'_a : Nat.Coprime b' a := by
    have hb'_dvd_b : b' ∣ b := ⟨g, by rw [mul_comm, hb_eq]⟩
    exact (hcop.symm.coprime_dvd_left hb'_dvd_b)
  have hcop_b'_prod : Nat.Coprime (b' ^ 2) ((b₃' * a) ^ 2) :=
    ((hcop_b'.mul_right hcop_b'_a).pow_left 2).pow_right 2
  have hb'2_dvd_2 : b' ^ 2 ∣ 2 := hcop_b'_prod.dvd_of_dvd_mul_right hb'2_dvd
  have hb'1 : b' = 1 := by
    have hle : b' ^ 2 ≤ 2 := Nat.le_of_dvd (by decide) hb'2_dvd_2
    nlinarith
  have hb_dvd_b₃ : b ∣ b₃ := by
    have hgb : g = b := by rw [← hb_eq, hb'1, mul_one]
    exact ⟨b₃', by rw [← hgb, hb₃_eq]⟩
  refine ⟨hb_dvd_b₃, ?_⟩
  have hk_eq : b₃ / b = b₃' := by
    have hgb : g = b := by rw [← hb_eq, hb'1, mul_one]
    rw [← hgb]
  rw [hk_eq]
  have hBH_k : ((β ^ e + 1) * β ^ m₃ + b₃') * H = b₃' * A := by
    simpa [hb'1] using hBH_red
  have hcop_kH : Nat.Coprime b₃' H := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let p := (Nat.gcd b₃' H).minFac
    have hp : Nat.Prime p := Nat.minFac_prime hne
    have hpg : p ∣ Nat.gcd b₃' H := Nat.minFac_dvd _
    have hpk : p ∣ b₃' := dvd_trans hpg (Nat.gcd_dvd_left _ _)
    have hpH : p ∣ H := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    have hpa3_sq : p ∣ a₃ ^ 2 := by
      have h1 : H ^ 2 = 2 * (b₃' * a) ^ 2 + a₃ ^ 2 := by simpa [hb'1] using hH_sq
      have hpH2 : p ∣ H ^ 2 := dvd_trans hpH (dvd_pow_self H (by decide))
      have hpk2 : p ∣ 2 * (b₃' * a) ^ 2 := by
        have : p ∣ b₃' * a := dvd_mul_of_dvd_left hpk a
        exact dvd_mul_of_dvd_right (dvd_trans this (dvd_pow_self _ (by decide))) 2
      exact (Nat.dvd_add_right hpk2).mp (h1 ▸ hpH2)
    have hpa3 : p ∣ a₃ := hp.dvd_of_dvd_pow hpa3_sq
    have hpb3 : p ∣ b₃ := dvd_trans hpk ⟨g, by rw [mul_comm, hb₃_eq]⟩
    exact hp.not_dvd_one (hcop₃.gcd_eq_one ▸ Nat.dvd_gcd hpa3 hpb3)
  have hk_dvd_sum : b₃' ∣ (β ^ e + 1) * β ^ m₃ + b₃' := by
    exact hcop_kH.dvd_of_dvd_mul_right ⟨A, hBH_k⟩
  exact (Nat.dvd_add_left (dvd_refl b₃')).mp hk_dvd_sum

/-- **Theorem P1 (Base-10 Specialization for `IsSolution`)**:
Any base-10 coprime solution `IsSolution a a a₃ b b b₃` satisfies `b ∣ b₃` and
`(b₃ / b) ∣ (10 ^ numDigits b + 1) * 10 ^ numDigits b₃`. -/
theorem proportional_prefix_b_dvd_b3 {a b a₃ b₃ : ℕ} (h : IsSolution a a a₃ b b b₃) :
    b ∣ b₃ ∧ (b₃ / b) ∣ (10 ^ numDigits b + 1) * 10 ^ numDigits b₃ := by
  rcases h with ⟨ha, _, ha₃, hb, _, hb₃, hcop, _, hcop₃, heq⟩
  have heq' : ((a : ℚ) / b) ^ 2 + ((a : ℚ) / b) ^ 2 + ((a₃ : ℚ) / b₃) ^ 2 =
      ((concat3Base 10 a a a₃ (numDigits a) (numDigits a₃) : ℚ) /
       (concat3Base 10 b b b₃ (numDigits b) (numDigits b₃) : ℚ)) ^ 2 := by
    rw [concat3_eq, concat3_eq] at heq
    exact heq
  exact proportional_prefix_b_dvd_b3_base (by decide : 2 ≤ 10)
    ha hb ha₃ hb₃ hcop hcop₃ heq'

/-! ### Theorem P2: Universal All-Base `d < e` Impossibility Theorem -/

/-- **Theorem P2 (All-Base Version)**: In any integer base `β ≥ 2` (even without
assuming coprimality), no proportional-prefix solution has `d < e`. -/
theorem proportional_prefix_d_lt_e_false_base
    {β a b a₃ b₃ d e n₃ m₃ : ℕ}
    (hβ : 2 ≤ β) (ha : 0 < a) (hb : 0 < b) (ha₃ : 0 < a₃) (hb₃ : 0 < b₃)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hn₃ : 1 ≤ n₃) (_hm₃ : 1 ≤ m₃)
    (ha_hi : a < β ^ d) (hb_lo : β ^ (e - 1) ≤ b)
    (ha₃_lo : β ^ (n₃ - 1) ≤ a₃) (hb₃_hi : b₃ < β ^ m₃)
    (hdlt : d < e)
    (heq : ((a : ℚ) / b) ^ 2 + ((a : ℚ) / b) ^ 2 + ((a₃ : ℚ) / b₃) ^ 2 =
      ((concat3Base β a a a₃ d n₃ : ℚ) /
       (concat3Base β b b b₃ e m₃ : ℚ)) ^ 2) : False := by
  set A := concat3Base β a a a₃ d n₃
  set B := concat3Base β b b b₃ e m₃
  have hA_eq : A = a * (β ^ d + 1) * β ^ n₃ + a₃ := by
    dsimp [A, concat3Base]; rw [pow_add]; ring
  have hB_eq : B = b * (β ^ e + 1) * β ^ m₃ + b₃ := by
    dsimp [B, concat3Base]; rw [pow_add]; ring
  have hA_pos : 0 < A := by rw [hA_eq]; positivity
  have hB_pos : 0 < B := by rw [hB_eq]; positivity
  set x : ℚ := (a : ℚ) / b
  set X : ℚ := (a₃ : ℚ) / b₃
  set Y : ℚ := (A : ℚ) / B
  have hx_pos : 0 < x := by positivity
  have hX_pos : 0 < X := by positivity
  have hY_pos : 0 < Y := by positivity
  have hX_lt_Y : X < Y := by
    have : Y ^ 2 = 2 * x ^ 2 + X ^ 2 := by linarith
    nlinarith
  have hY_ub : Y * (b : ℚ) * ((β : ℚ) ^ e + 1) * (β : ℚ) ^ m₃ <
      (a : ℚ) * ((β : ℚ) ^ d + 1) * (β : ℚ) ^ n₃ := by
    have hAB : (A : ℚ) = Y * (B : ℚ) := by dsimp [Y]; field_simp
    have ha₃_eq : (a₃ : ℚ) = X * (b₃ : ℚ) := by dsimp [X]; field_simp
    have hA_q : (A : ℚ) = (a : ℚ) * ((β : ℚ) ^ d + 1) * (β : ℚ) ^ n₃ + (a₃ : ℚ) := by
      exact_mod_cast hA_eq
    have hB_q : (B : ℚ) = (b : ℚ) * ((β : ℚ) ^ e + 1) * (β : ℚ) ^ m₃ + (b₃ : ℚ) := by
      exact_mod_cast hB_eq
    have hb₃_q : (0 : ℚ) < b₃ := by positivity
    nlinarith
  have hX_ub : X * (b : ℚ) * ((β : ℚ) ^ e + 1) * (β : ℚ) ^ m₃ <
      (a : ℚ) * ((β : ℚ) ^ d + 1) * (β : ℚ) ^ n₃ := by
    have hfac : (0 : ℚ) < (b : ℚ) * ((β : ℚ) ^ e + 1) * (β : ℚ) ^ m₃ := by positivity
    nlinarith
  have hnat_lt : a₃ * b * (β ^ e + 1) * β ^ m₃ < a * b₃ * (β ^ d + 1) * β ^ n₃ := by
    have hq : ((a₃ * b * (β ^ e + 1) * β ^ m₃ : ℕ) : ℚ) <
        ((a * b₃ * (β ^ d + 1) * β ^ n₃ : ℕ) : ℚ) := by
      have hb₃_q : (0 : ℚ) < b₃ := by positivity
      have h1 : X * (b₃ : ℚ) = (a₃ : ℚ) := by dsimp [X]; field_simp
      push_cast
      calc (a₃ : ℚ) * b * ((β : ℚ) ^ e + 1) * (β : ℚ) ^ m₃
          = X * b * ((β : ℚ) ^ e + 1) * (β : ℚ) ^ m₃ * b₃ := by rw [← h1]; ring
        _ < (a : ℚ) * ((β : ℚ) ^ d + 1) * (β : ℚ) ^ n₃ * b₃ := mul_lt_mul_of_pos_right hX_ub hb₃_q
        _ = (a : ℚ) * b₃ * ((β : ℚ) ^ d + 1) * (β : ℚ) ^ n₃ := by ring
    exact Nat.cast_lt.mp hq
  have hβ_pos : 0 < β := by omega
  have ha_le : a ≤ β ^ d - 1 := by omega
  have hLHS : β ^ (n₃ - 1) * β ^ (e - 1) * (β ^ e + 1) * β ^ m₃ ≤
      a₃ * b * (β ^ e + 1) * β ^ m₃ := by
    gcongr
  have hRHS : a * b₃ * (β ^ d + 1) * β ^ n₃ < (β ^ d - 1) * β ^ m₃ * (β ^ d + 1) * β ^ n₃ := by
    have h1 : a * b₃ < (β ^ d - 1) * β ^ m₃ := by
      calc a * b₃ ≤ (β ^ d - 1) * b₃ := Nat.mul_le_mul_right b₃ ha_le
        _ < (β ^ d - 1) * β ^ m₃ := by
            apply Nat.mul_lt_mul_of_pos_left hb₃_hi
            have : 2 ≤ β ^ d := le_trans hβ (Nat.le_self_pow (by omega) β)
            omega
    have hpos : 0 < (β ^ d + 1) * β ^ n₃ := by positivity
    calc a * b₃ * (β ^ d + 1) * β ^ n₃ = (a * b₃) * ((β ^ d + 1) * β ^ n₃) := by ring
      _ < ((β ^ d - 1) * β ^ m₃) * ((β ^ d + 1) * β ^ n₃) := Nat.mul_lt_mul_of_pos_right h1 hpos
      _ = (β ^ d - 1) * β ^ m₃ * (β ^ d + 1) * β ^ n₃ := by ring
  have hcomb : β ^ (n₃ - 1) * β ^ (e - 1) * (β ^ e + 1) * β ^ m₃ <
      (β ^ d - 1) * β ^ m₃ * (β ^ d + 1) * β ^ n₃ := lt_of_le_of_lt hLHS (lt_trans hnat_lt hRHS)
  have hβn : β ^ n₃ = β ^ (n₃ - 1) * β := by
    conv_lhs => rw [show n₃ = (n₃ - 1) + 1 by omega, pow_succ]
  have hcancel : β ^ (e - 1) * (β ^ e + 1) < (β ^ d - 1) * (β ^ d + 1) * β := by
    have hmul : (β ^ (n₃ - 1) * β ^ m₃) * (β ^ (e - 1) * (β ^ e + 1)) <
        (β ^ (n₃ - 1) * β ^ m₃) * ((β ^ d - 1) * (β ^ d + 1) * β) := by
      calc (β ^ (n₃ - 1) * β ^ m₃) * (β ^ (e - 1) * (β ^ e + 1))
          = β ^ (n₃ - 1) * β ^ (e - 1) * (β ^ e + 1) * β ^ m₃ := by ring
        _ < (β ^ d - 1) * β ^ m₃ * (β ^ d + 1) * β ^ n₃ := hcomb
        _ = (β ^ (n₃ - 1) * β ^ m₃) * ((β ^ d - 1) * (β ^ d + 1) * β) := by rw [hβn]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hge1 : β ^ d ≤ β ^ (e - 1) := Nat.pow_le_pow_right hβ_pos (by omega)
  have hge2 : β ^ d * β ≤ β ^ e := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right hβ_pos (by omega)
  have hpow_ge : 1 ≤ β ^ d := Nat.one_le_pow d β hβ_pos
  have hsub_le : (β ^ d - 1) * (β ^ d + 1) < β ^ d * β ^ d := by
    zify [hpow_ge]; nlinarith
  have hcontra : (β ^ d - 1) * (β ^ d + 1) * β < β ^ (e - 1) * (β ^ e + 1) := by
    calc (β ^ d - 1) * (β ^ d + 1) * β
        < (β ^ d * β ^ d) * β := Nat.mul_lt_mul_of_pos_right hsub_le hβ_pos
      _ = β ^ d * (β ^ d * β) := by ring
      _ ≤ β ^ (e - 1) * β ^ e := Nat.mul_le_mul hge1 hge2
      _ < β ^ (e - 1) * (β ^ e + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  omega

/-- **Theorem P2 (Base-10 Specialization)**: No base-10 solution `IsSolution a a a₃ b b b₃`
has `numDigits a < numDigits b`. -/
theorem proportional_prefix_d_lt_e_false {a b a₃ b₃ : ℕ} (h : IsSolution a a a₃ b b b₃)
    (hdlt : numDigits a < numDigits b) : False := by
  rcases h with ⟨ha, _, ha₃, hb, _, hb₃, _, _, _, heq⟩
  have heq' : ((a : ℚ) / b) ^ 2 + ((a : ℚ) / b) ^ 2 + ((a₃ : ℚ) / b₃) ^ 2 =
      ((concat3Base 10 a a a₃ (numDigits a) (numDigits a₃) : ℚ) /
       (concat3Base 10 b b b₃ (numDigits b) (numDigits b₃) : ℚ)) ^ 2 := by
    rw [concat3_eq, concat3_eq] at heq
    exact heq
  exact proportional_prefix_d_lt_e_false_base (by decide : 2 ≤ 10)
    ha hb ha₃ hb₃
    (one_le_numDigits ha) (one_le_numDigits hb)
    (one_le_numDigits ha₃) (one_le_numDigits hb₃)
    (lt_ten_pow_numDigits a) (ten_pow_pred_le_of_pos hb)
    (ten_pow_pred_le_of_pos ha₃) (lt_ten_pow_numDigits b₃) hdlt heq'

end ConcatConjecture
