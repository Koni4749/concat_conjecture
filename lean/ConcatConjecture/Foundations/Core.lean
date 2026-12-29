import ConcatConjecture.Foundations.Valuations
import Mathlib.NumberTheory.LegendreSymbol.Basic

namespace ConcatConjecture

/-! ### Core definitions for structural analysis of `IsSolution` -/

/-- Digit-length shift `s = numDigits a - numDigits b` in `ℤ`. -/
def digitShift (a b : ℕ) : ℤ :=
  (numDigits a : ℤ) - (numDigits b : ℤ)

/-- Branch A2: `s₃ > 0` and `s₂ + s₃ ≤ 0`. -/
def IsBranchA2 (a₂ a₃ b₂ b₃ : ℕ) : Prop :=
  0 < digitShift a₃ b₃ ∧ digitShift a₂ b₂ + digitShift a₃ b₃ ≤ 0

/-- Branch DD: `s₃ > 0` and `s₂ + s₃ > 0`. -/
def IsBranchDD (a₂ a₃ b₂ b₃ : ℕ) : Prop :=
  0 < digitShift a₃ b₃ ∧ 0 < digitShift a₂ b₂ + digitShift a₃ b₃

/-- Branch A1: `s₃ ≤ 0` and `s₂ + s₃ > 0`. -/
def IsBranchA1 (a₂ a₃ b₂ b₃ : ℕ) : Prop :=
  digitShift a₃ b₃ ≤ 0 ∧ 0 < digitShift a₂ b₂ + digitShift a₃ b₃

/-- Common denominator `q = lcm(b₁, lcm(b₂, b₃))`. -/
def qLcm (b₁ b₂ b₃ : ℕ) : ℕ :=
  Nat.lcm b₁ (Nat.lcm b₂ b₃)

/-- Prefix concatenation `Q = concat2 b₁ b₂ = b₁ * 10^(numDigits b₂) + b₂`. -/
def prefixQ (b₁ b₂ : ℕ) : ℕ :=
  concat2 b₁ b₂

/-- Product of first two denominators `G = b₁ * b₂`. -/
def prodG (b₁ b₂ : ℕ) : ℕ :=
  b₁ * b₂

/-- Pairwise-complement denominator expressions `C₁, C₂, C₃`. -/
def compC₁ (b₂ b₃ : ℕ) : ℕ := b₂ * 10 ^ numDigits b₃ + b₃
def compC₂ (b₁ b₂ b₃ : ℕ) : ℕ := b₁ * 10 ^ (numDigits b₂ + numDigits b₃) + b₃
def compC₃ (b₁ b₂ b₃ : ℕ) : ℕ := prefixQ b₁ b₂ * 10 ^ numDigits b₃

/-- Scaled integer sphere coordinates `yᵢ = (q / bᵢ) * aᵢ` and radius `H = (q * α) / β`. -/
def sphereY₁ (a₁ b₁ b₂ b₃ : ℕ) : ℕ := (qLcm b₁ b₂ b₃ / b₁) * a₁
def sphereY₂ (a₂ b₁ b₂ b₃ : ℕ) : ℕ := (qLcm b₁ b₂ b₃ / b₂) * a₂
def sphereY₃ (a₃ b₁ b₂ b₃ : ℕ) : ℕ := (qLcm b₁ b₂ b₃ / b₃) * a₃
def sphereH (a₁ a₂ a₃ b₁ b₂ b₃ : ℕ) : ℕ :=
  (qLcm b₁ b₂ b₃ * concat3 a₁ a₂ a₃) / concat3 b₁ b₂ b₃

/-! ### Basic complement identities -/

theorem concat3_eq_compC₁ (b₁ b₂ b₃ : ℕ) :
    concat3 b₁ b₂ b₃ = b₁ * 10 ^ (numDigits b₂ + numDigits b₃) + compC₁ b₂ b₃ := by
  rw [concat3_eq, compC₁, add_assoc]

theorem concat3_eq_compC₂ (b₁ b₂ b₃ : ℕ) :
    concat3 b₁ b₂ b₃ = b₂ * 10 ^ numDigits b₃ + compC₂ b₁ b₂ b₃ := by
  rw [concat3_eq, compC₂]; ring

theorem concat3_eq_compC₃ (b₁ b₂ b₃ : ℕ) :
    concat3 b₁ b₂ b₃ = b₃ + compC₃ b₁ b₂ b₃ := by
  rw [concat3_eq, compC₃, prefixQ, concat2, pow_add]; ring

theorem compC₁_pos {b₂ b₃ : ℕ} (hb₃ : 0 < b₃) : 0 < compC₁ b₂ b₃ := by
  unfold compC₁; omega

theorem compC₂_pos {b₁ b₂ b₃ : ℕ} (hb₃ : 0 < b₃) : 0 < compC₂ b₁ b₂ b₃ := by
  unfold compC₂; omega

theorem compC₃_pos {b₁ b₂ b₃ : ℕ} (hb₁ : 0 < b₁) : 0 < compC₃ b₁ b₂ b₃ := by
  unfold compC₃ prefixQ concat2; positivity

/-! ### Helper: Prime `p ≡ 3 (mod 4)` divides `x^2 + y^2` iff it divides both `x` and `y` -/

theorem dvd_and_dvd_of_dvd_sq_add_sq_nat {p x y : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (hdvd : p ∣ x ^ 2 + y ^ 2) : p ∣ x ∧ p ∣ y := by
  have : Fact p.Prime := ⟨hp⟩
  have hz : ((x : ZMod p) ^ 2 + (y : ZMod p) ^ 2) = 0 := by
    have h0 : ((x ^ 2 + y ^ 2 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff (x ^ 2 + y ^ 2) p).mpr hdvd
    simpa using h0
  have hneg : (x : ZMod p) ^ 2 = -(y : ZMod p) ^ 2 := eq_neg_of_add_eq_zero_left hz
  have hx0 : (x : ZMod p) = 0 := by
    by_contra hne
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq hne hneg hp4
  have hy0 : (y : ZMod p) = 0 := by
    rw [hx0] at hz
    have : (y : ZMod p) ^ 2 = 0 := by simpa using hz
    exact eq_zero_of_pow_eq_zero this
  exact ⟨(ZMod.natCast_eq_zero_iff x p).mp hx0, (ZMod.natCast_eq_zero_iff y p).mp hy0⟩

theorem dvd_and_dvd_of_dvd_sq_add_sq_int {p : ℕ} {x y : ℤ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (hdvd : (p : ℤ) ∣ x ^ 2 + y ^ 2) : (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  have hnat : p ∣ x.natAbs ^ 2 + y.natAbs ^ 2 := by
    rw [← Int.natCast_dvd_natCast]
    push_cast
    simpa [sq_abs] using hdvd
  obtain ⟨hx, hy⟩ := dvd_and_dvd_of_dvd_sq_add_sq_nat hp hp4 hnat
  exact ⟨Int.natCast_dvd.mpr hx, Int.natCast_dvd.mpr hy⟩

namespace IsSolution

variable {a₁ a₂ a₃ b₁ b₂ b₃ : ℕ}

/-! ### Theorem 1 (C01): Carrier Trichotomy — Normal Region Excluded -/

theorem not_normal_region (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    ¬ (digitShift a₃ b₃ ≤ 0 ∧ digitShift a₂ b₂ + digitShift a₃ b₃ ≤ 0) := by
  rintro ⟨hs3, hs23⟩
  set R : ℚ := (concat3 a₁ a₂ a₃ : ℚ) / (concat3 b₁ b₂ b₃ : ℚ)
  set r₁ : ℚ := (a₁ : ℚ) / b₁
  set r₂ : ℚ := (a₂ : ℚ) / b₂
  set r₃ : ℚ := (a₃ : ℚ) / b₃
  set w₁ : ℚ := (b₁ : ℚ) * (10 : ℚ) ^ (numDigits b₂ + numDigits b₃)
  set w₂ : ℚ := (b₂ : ℚ) * (10 : ℚ) ^ (numDigits b₃)
  set w₃ : ℚ := (b₃ : ℚ)
  set Λ₁ : ℚ := (10 : ℚ) ^ (digitShift a₂ b₂ + digitShift a₃ b₃)
  set Λ₂ : ℚ := (10 : ℚ) ^ (digitShift a₃ b₃)
  have hw₁ : 0 < w₁ := by positivity [h.b₁_pos]
  have hw₂ : 0 < w₂ := by positivity [h.b₂_pos]
  have hw₃ : 0 < w₃ := by positivity [h.b₃_pos]
  have hr₁_pos : 0 < r₁ := by positivity [h.a₁_pos, h.b₁_pos]
  have hr₂_pos : 0 < r₂ := by positivity [h.a₂_pos, h.b₂_pos]
  have hr₁ : r₁ < R := h.ratio₁_lt
  have hr₂ : r₂ < R := h.ratio₂_lt
  have hr₃ : r₃ < R := h.ratio₃_lt
  have hΛ₁ : Λ₁ ≤ 1 := by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 10) hs23
    simpa [Λ₁] using this
  have hΛ₂ : Λ₂ ≤ 1 := by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 10) hs3
    simpa [Λ₂] using this
  have hb₁ne : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h.b₁_pos)
  have hb₂ne : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h.b₂_pos)
  have hb₃ne : (b₃ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h.b₃_pos)
  have hBne : (concat3 b₁ b₂ b₃ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h.concat_b_pos)
  have h10ne : (10 : ℚ) ≠ 0 := by norm_num
  have ht1 : w₁ * Λ₁ * r₁ = (a₁ : ℚ) * (10 : ℚ) ^ (numDigits a₂ + numDigits a₃) := by
    have hexp :
        ((numDigits b₂ + numDigits b₃ : ℕ) : ℤ) + (digitShift a₂ b₂ + digitShift a₃ b₃) =
          ((numDigits a₂ + numDigits a₃ : ℕ) : ℤ) := by
      unfold digitShift; push_cast; ring
    calc w₁ * Λ₁ * r₁
        = ((b₁ : ℚ) * ((a₁ : ℚ) / b₁)) *
            ((10 : ℚ) ^ ((numDigits b₂ + numDigits b₃ : ℕ) : ℤ) *
              (10 : ℚ) ^ (digitShift a₂ b₂ + digitShift a₃ b₃)) := by
          simp only [w₁, Λ₁, r₁, zpow_natCast]; ring
      _ = (a₁ : ℚ) * (10 : ℚ) ^ (((numDigits b₂ + numDigits b₃ : ℕ) : ℤ) +
            (digitShift a₂ b₂ + digitShift a₃ b₃)) := by
          rw [mul_div_cancel₀ _ hb₁ne, ← zpow_add₀ h10ne]
      _ = (a₁ : ℚ) * (10 : ℚ) ^ (numDigits a₂ + numDigits a₃) := by
          rw [hexp, zpow_natCast]
  have ht2 : w₂ * Λ₂ * r₂ = (a₂ : ℚ) * (10 : ℚ) ^ (numDigits a₃) := by
    have hexp : ((numDigits b₃ : ℕ) : ℤ) + digitShift a₃ b₃ = ((numDigits a₃ : ℕ) : ℤ) := by
      unfold digitShift; ring
    calc w₂ * Λ₂ * r₂
        = ((b₂ : ℚ) * ((a₂ : ℚ) / b₂)) *
            ((10 : ℚ) ^ ((numDigits b₃ : ℕ) : ℤ) * (10 : ℚ) ^ (digitShift a₃ b₃)) := by
          simp only [w₂, Λ₂, r₂, zpow_natCast]; ring
      _ = (a₂ : ℚ) * (10 : ℚ) ^ (((numDigits b₃ : ℕ) : ℤ) + digitShift a₃ b₃) := by
          rw [mul_div_cancel₀ _ hb₂ne, ← zpow_add₀ h10ne]
      _ = (a₂ : ℚ) * (10 : ℚ) ^ (numDigits a₃) := by
          rw [hexp, zpow_natCast]
  have ht3 : w₃ * r₃ = (a₃ : ℚ) := by
    simp only [w₃, r₃]; exact mul_div_cancel₀ _ hb₃ne
  have hα : (concat3 a₁ a₂ a₃ : ℚ) = w₁ * Λ₁ * r₁ + w₂ * Λ₂ * r₂ + w₃ * r₃ := by
    rw [ht1, ht2, ht3, concat3_eq]; push_cast; ring
  have hβ : (concat3 b₁ b₂ b₃ : ℚ) = w₁ + w₂ + w₃ := by
    rw [concat3_eq]; simp only [w₁, w₂, w₃]; push_cast; ring
  have hRβ : R * (w₁ + w₂ + w₃) = (concat3 a₁ a₂ a₃ : ℚ) := by
    rw [← hβ]; exact div_mul_cancel₀ _ hBne
  have hlt1 : w₁ * Λ₁ * r₁ < w₁ * R := by
    have : Λ₁ * r₁ ≤ r₁ := by nlinarith
    nlinarith
  have hlt2 : w₂ * Λ₂ * r₂ < w₂ * R := by
    have : Λ₂ * r₂ ≤ r₂ := by nlinarith
    nlinarith
  have hlt3 : w₃ * r₃ < w₃ * R := by nlinarith
  linarith

theorem carrier_trichotomy (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    IsBranchA2 a₂ a₃ b₂ b₃ ∨ IsBranchDD a₂ a₃ b₂ b₃ ∨ IsBranchA1 a₂ a₃ b₂ b₃ := by
  have hnn := h.not_normal_region
  unfold IsBranchA2 IsBranchDD IsBranchA1
  omega

/-! ### Theorem 2 (C02): Integer Sphere & Word Equation -/

theorem qLcm_pos (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) : 0 < qLcm b₁ b₂ b₃ := by
  unfold qLcm
  exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt h.b₁_pos)
    (Nat.lcm_ne_zero (Nat.ne_of_gt h.b₂_pos) (Nat.ne_of_gt h.b₃_pos)))

theorem b₁_dvd_qLcm : b₁ ∣ qLcm b₁ b₂ b₃ := Nat.dvd_lcm_left _ _
theorem b₂_dvd_qLcm : b₂ ∣ qLcm b₁ b₂ b₃ := dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
theorem b₃_dvd_qLcm : b₃ ∣ qLcm b₁ b₂ b₃ := dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)

theorem sphereY₁_mul_b₁ : sphereY₁ a₁ b₁ b₂ b₃ * b₁ = qLcm b₁ b₂ b₃ * a₁ := by
  unfold sphereY₁
  calc (qLcm b₁ b₂ b₃ / b₁) * a₁ * b₁ = ((qLcm b₁ b₂ b₃ / b₁) * b₁) * a₁ := by ring
    _ = qLcm b₁ b₂ b₃ * a₁ := by rw [Nat.div_mul_cancel b₁_dvd_qLcm]

theorem sphereY₂_mul_b₂ : sphereY₂ a₂ b₁ b₂ b₃ * b₂ = qLcm b₁ b₂ b₃ * a₂ := by
  unfold sphereY₂
  calc (qLcm b₁ b₂ b₃ / b₂) * a₂ * b₂ = ((qLcm b₁ b₂ b₃ / b₂) * b₂) * a₂ := by ring
    _ = qLcm b₁ b₂ b₃ * a₂ := by rw [Nat.div_mul_cancel b₂_dvd_qLcm]

theorem sphereY₃_mul_b₃ : sphereY₃ a₃ b₁ b₂ b₃ * b₃ = qLcm b₁ b₂ b₃ * a₃ := by
  unfold sphereY₃
  calc (qLcm b₁ b₂ b₃ / b₃) * a₃ * b₃ = ((qLcm b₁ b₂ b₃ / b₃) * b₃) * a₃ := by ring
    _ = qLcm b₁ b₂ b₃ * a₃ := by rw [Nat.div_mul_cancel b₃_dvd_qLcm]

theorem sphereY₁_pos (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) : 0 < sphereY₁ a₁ b₁ b₂ b₃ := by
  have hmul : sphereY₁ a₁ b₁ b₂ b₃ * b₁ = qLcm b₁ b₂ b₃ * a₁ := sphereY₁_mul_b₁
  have hpos : 0 < qLcm b₁ b₂ b₃ * a₁ := Nat.mul_pos h.qLcm_pos h.a₁_pos
  by_contra h0; push Not at h0
  have : sphereY₁ a₁ b₁ b₂ b₃ = 0 := by omega
  rw [this, zero_mul] at hmul; omega

theorem sphereY₂_pos (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) : 0 < sphereY₂ a₂ b₁ b₂ b₃ := by
  have hmul : sphereY₂ a₂ b₁ b₂ b₃ * b₂ = qLcm b₁ b₂ b₃ * a₂ := sphereY₂_mul_b₂
  have hpos : 0 < qLcm b₁ b₂ b₃ * a₂ := Nat.mul_pos h.qLcm_pos h.a₂_pos
  by_contra h0; push Not at h0
  have : sphereY₂ a₂ b₁ b₂ b₃ = 0 := by omega
  rw [this, zero_mul] at hmul; omega

theorem sphereY₃_pos (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) : 0 < sphereY₃ a₃ b₁ b₂ b₃ := by
  have hmul : sphereY₃ a₃ b₁ b₂ b₃ * b₃ = qLcm b₁ b₂ b₃ * a₃ := sphereY₃_mul_b₃
  have hpos : 0 < qLcm b₁ b₂ b₃ * a₃ := Nat.mul_pos h.qLcm_pos h.a₃_pos
  by_contra h0; push Not at h0
  have : sphereY₃ a₃ b₁ b₂ b₃ = 0 := by omega
  rw [this, zero_mul] at hmul; omega

theorem sphere_sum_mul_beta_sq (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    (sphereY₁ a₁ b₁ b₂ b₃ ^ 2 + sphereY₂ a₂ b₁ b₂ b₃ ^ 2 + sphereY₃ a₃ b₁ b₂ b₃ ^ 2) *
      concat3 b₁ b₂ b₃ ^ 2 = (qLcm b₁ b₂ b₃ * concat3 a₁ a₂ a₃) ^ 2 := by
  have hq : (qLcm b₁ b₂ b₃ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h.qLcm_pos)
  have hb₁ : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h.b₁_pos)
  have hb₂ : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h.b₂_pos)
  have hb₃ : (b₃ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h.b₃_pos)
  have hB : (concat3 b₁ b₂ b₃ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h.concat_b_pos)
  have hy1 : (sphereY₁ a₁ b₁ b₂ b₃ : ℚ) / qLcm b₁ b₂ b₃ = (a₁ : ℚ) / b₁ := by
    rw [div_eq_div_iff hq hb₁]
    have hm : (sphereY₁ a₁ b₁ b₂ b₃ : ℚ) * b₁ = qLcm b₁ b₂ b₃ * a₁ := by
      exact_mod_cast (sphereY₁_mul_b₁ (a₁ := a₁) (b₁ := b₁) (b₂ := b₂) (b₃ := b₃))
    linarith
  have hy2 : (sphereY₂ a₂ b₁ b₂ b₃ : ℚ) / qLcm b₁ b₂ b₃ = (a₂ : ℚ) / b₂ := by
    rw [div_eq_div_iff hq hb₂]
    have hm : (sphereY₂ a₂ b₁ b₂ b₃ : ℚ) * b₂ = qLcm b₁ b₂ b₃ * a₂ := by
      exact_mod_cast (sphereY₂_mul_b₂ (a₂ := a₂) (b₁ := b₁) (b₂ := b₂) (b₃ := b₃))
    linarith
  have hy3 : (sphereY₃ a₃ b₁ b₂ b₃ : ℚ) / qLcm b₁ b₂ b₃ = (a₃ : ℚ) / b₃ := by
    rw [div_eq_div_iff hq hb₃]
    have hm : (sphereY₃ a₃ b₁ b₂ b₃ : ℚ) * b₃ = qLcm b₁ b₂ b₃ * a₃ := by
      exact_mod_cast (sphereY₃_mul_b₃ (a₃ := a₃) (b₁ := b₁) (b₂ := b₂) (b₃ := b₃))
    linarith
  have heq := h.eq_rat
  rw [← hy1, ← hy2, ← hy3] at heq
  have hrat :
      ((sphereY₁ a₁ b₁ b₂ b₃ : ℚ) ^ 2 + (sphereY₂ a₂ b₁ b₂ b₃ : ℚ) ^ 2 +
        (sphereY₃ a₃ b₁ b₂ b₃ : ℚ) ^ 2) * (concat3 b₁ b₂ b₃ : ℚ) ^ 2 =
      ((qLcm b₁ b₂ b₃ : ℚ) * (concat3 a₁ a₂ a₃ : ℚ)) ^ 2 := by
    field_simp [hq, hB] at heq
    linarith
  exact_mod_cast hrat

theorem beta_dvd_qLcm_mul_alpha (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    concat3 b₁ b₂ b₃ ∣ qLcm b₁ b₂ b₃ * concat3 a₁ a₂ a₃ := by
  have hdvd2 : concat3 b₁ b₂ b₃ ^ 2 ∣ (qLcm b₁ b₂ b₃ * concat3 a₁ a₂ a₃) ^ 2 :=
    ⟨sphereY₁ a₁ b₁ b₂ b₃ ^ 2 + sphereY₂ a₂ b₁ b₂ b₃ ^ 2 + sphereY₃ a₃ b₁ b₂ b₃ ^ 2,
      by rw [← h.sphere_sum_mul_beta_sq, mul_comm]⟩
  exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hdvd2

/-- Theorem 2(1): Word equation `q * α = H * β`. -/
theorem word_eq (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    qLcm b₁ b₂ b₃ * concat3 a₁ a₂ a₃ =
      sphereH a₁ a₂ a₃ b₁ b₂ b₃ * concat3 b₁ b₂ b₃ := by
  unfold sphereH
  exact (Nat.div_mul_cancel h.beta_dvd_qLcm_mul_alpha).symm

/-- Theorem 2(2): Integer sphere equation `y₁² + y₂² + y₃² = H²`. -/
theorem sphere_eq (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    sphereY₁ a₁ b₁ b₂ b₃ ^ 2 + sphereY₂ a₂ b₁ b₂ b₃ ^ 2 + sphereY₃ a₃ b₁ b₂ b₃ ^ 2 =
      sphereH a₁ a₂ a₃ b₁ b₂ b₃ ^ 2 := by
  have hmul := h.sphere_sum_mul_beta_sq
  rw [h.word_eq, mul_pow] at hmul
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos h.concat_b_pos) hmul

theorem sphereH_pos (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) : 0 < sphereH a₁ a₂ a₃ b₁ b₂ b₃ := by
  have hsq := h.sphere_eq
  have hy1 := h.sphereY₁_pos
  by_contra h0; push Not at h0
  have : sphereH a₁ a₂ a₃ b₁ b₂ b₃ = 0 := by omega
  rw [this] at hsq; nlinarith

/-- Theorem 2(3): `gcd(q, yᵢ) = q / bᵢ`. -/
theorem gcd_qLcm_sphereY₁ (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    Nat.gcd (qLcm b₁ b₂ b₃) (sphereY₁ a₁ b₁ b₂ b₃) = qLcm b₁ b₂ b₃ / b₁ := by
  unfold sphereY₁
  nth_rw 1 [← Nat.div_mul_cancel (b₁_dvd_qLcm (b₁ := b₁) (b₂ := b₂) (b₃ := b₃))]
  rw [Nat.gcd_mul_left, h.coprime₁.symm.gcd_eq_one, mul_one]

theorem gcd_qLcm_sphereY₂ (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    Nat.gcd (qLcm b₁ b₂ b₃) (sphereY₂ a₂ b₁ b₂ b₃) = qLcm b₁ b₂ b₃ / b₂ := by
  unfold sphereY₂
  nth_rw 1 [← Nat.div_mul_cancel (b₂_dvd_qLcm (b₁ := b₁) (b₂ := b₂) (b₃ := b₃))]
  rw [Nat.gcd_mul_left, h.coprime₂.symm.gcd_eq_one, mul_one]

theorem gcd_qLcm_sphereY₃ (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    Nat.gcd (qLcm b₁ b₂ b₃) (sphereY₃ a₃ b₁ b₂ b₃) = qLcm b₁ b₂ b₃ / b₃ := by
  unfold sphereY₃
  nth_rw 1 [← Nat.div_mul_cancel (b₃_dvd_qLcm (b₁ := b₁) (b₂ := b₂) (b₃ := b₃))]
  rw [Nat.gcd_mul_left, h.coprime₃.symm.gcd_eq_one, mul_one]

/-! ### Prime factorization helpers for `qLcm`, `yᵢ`, and `H` -/

theorem qLcm_factorization (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) (p : ℕ) :
    (qLcm b₁ b₂ b₃).factorization p =
      max (b₁.factorization p) (max (b₂.factorization p) (b₃.factorization p)) := by
  unfold qLcm
  have hb₁ : b₁ ≠ 0 := Nat.ne_of_gt h.b₁_pos
  have hb₂ : b₂ ≠ 0 := Nat.ne_of_gt h.b₂_pos
  have hb₃ : b₃ ≠ 0 := Nat.ne_of_gt h.b₃_pos
  have h23 : Nat.lcm b₂ b₃ ≠ 0 := Nat.lcm_ne_zero hb₂ hb₃
  rw [Nat.factorization_lcm hb₁ h23, Nat.factorization_lcm hb₂ hb₃]
  rfl

theorem dvd_sphereY_iff_lt_qLcm (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) {p : ℕ} (hp : p.Prime)
    (hE : 0 < (qLcm b₁ b₂ b₃).factorization p) :
    (p ∣ sphereY₁ a₁ b₁ b₂ b₃ ↔ b₁.factorization p < (qLcm b₁ b₂ b₃).factorization p) ∧
    (p ∣ sphereY₂ a₂ b₁ b₂ b₃ ↔ b₂.factorization p < (qLcm b₁ b₂ b₃).factorization p) ∧
    (p ∣ sphereY₃ a₃ b₁ b₂ b₃ ↔ b₃.factorization p < (qLcm b₁ b₂ b₃).factorization p) := by
  have hq : qLcm b₁ b₂ b₃ ≠ 0 := Nat.ne_of_gt h.qLcm_pos
  have h1 := h.qLcm_factorization p
  have aux : ∀ {a b y : ℕ}, 0 < a → 0 < b → Nat.Coprime a b → b ∣ qLcm b₁ b₂ b₃ →
      y = (qLcm b₁ b₂ b₃ / b) * a →
      (p ∣ y ↔ b.factorization p < (qLcm b₁ b₂ b₃).factorization p) := by
    intro a b y ha hb hcop hdvd hy
    have hqdiv_ne : qLcm b₁ b₂ b₃ / b ≠ 0 :=
      Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd h.qLcm_pos hdvd) hb)
    have hfy : y.factorization p = (qLcm b₁ b₂ b₃ / b).factorization p + a.factorization p := by
      rw [hy, Nat.factorization_mul hqdiv_ne (Nat.ne_of_gt ha)]; rfl
    have hfdiv : (qLcm b₁ b₂ b₃ / b).factorization p =
        (qLcm b₁ b₂ b₃).factorization p - b.factorization p := by
      have hmul : (qLcm b₁ b₂ b₃ / b) * b = qLcm b₁ b₂ b₃ := Nat.div_mul_cancel hdvd
      have hfm : ((qLcm b₁ b₂ b₃ / b) * b).factorization p = (qLcm b₁ b₂ b₃).factorization p :=
        congrArg (fun f => f p) (congrArg Nat.factorization hmul)
      rw [Nat.factorization_mul hqdiv_ne (Nat.ne_of_gt hb)] at hfm
      simp only [Finsupp.coe_add, Pi.add_apply] at hfm
      omega
    have hble : b.factorization p ≤ (qLcm b₁ b₂ b₃).factorization p :=
      (Nat.factorization_le_iff_dvd (Nat.ne_of_gt hb) hq).mpr hdvd p
    have hyne : y ≠ 0 := by rw [hy]; exact mul_ne_zero hqdiv_ne (Nat.ne_of_gt ha)
    rw [hp.dvd_iff_one_le_factorization hyne, hfy, hfdiv]
    constructor
    · intro hle
      by_contra hge
      have hbeq : b.factorization p = (qLcm b₁ b₂ b₃).factorization p := by omega
      have hpb : p ∣ b := Nat.dvd_of_factorization_pos (by omega)
      have hpa : ¬ p ∣ a := fun ha' => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd ha' hpb)
      have haz : a.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpa
      omega
    · intro hlt; omega
  exact ⟨aux h.a₁_pos h.b₁_pos h.coprime₁ b₁_dvd_qLcm rfl,
         aux h.a₂_pos h.b₂_pos h.coprime₂ b₂_dvd_qLcm rfl,
         aux h.a₃_pos h.b₃_pos h.coprime₃ b₃_dvd_qLcm rfl⟩

/-! ### Theorem 3a (C04): Full Prime-Power Complement Divisibility -/

theorem dvd_lcm_compC₁ (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    b₁ ∣ Nat.lcm b₂ (Nat.lcm b₃ (compC₁ b₂ b₃)) := by
  have hb₁ : b₁ ≠ 0 := Nat.ne_of_gt h.b₁_pos
  have hb₂ : b₂ ≠ 0 := Nat.ne_of_gt h.b₂_pos
  have hb₃ : b₃ ≠ 0 := Nat.ne_of_gt h.b₃_pos
  have hC₁ : compC₁ b₂ b₃ ≠ 0 := Nat.ne_of_gt (compC₁_pos h.b₃_pos)
  have hlcm3 : Nat.lcm b₃ (compC₁ b₂ b₃) ≠ 0 := Nat.lcm_ne_zero hb₃ hC₁
  have hlcm : Nat.lcm b₂ (Nat.lcm b₃ (compC₁ b₂ b₃)) ≠ 0 := Nat.lcm_ne_zero hb₂ hlcm3
  rw [← Nat.factorization_le_iff_dvd hb₁ hlcm]
  intro p
  rw [Nat.factorization_lcm hb₂ hlcm3, Nat.factorization_lcm hb₃ hC₁]
  simp only [Finsupp.sup_apply]
  by_cases hp : p.Prime
  · by_cases hle : b₁.factorization p ≤ max (b₂.factorization p) (b₃.factorization p)
    · exact le_trans hle (max_le_max le_rfl (le_max_left _ _))
    · have h2 : b₂.factorization p < b₁.factorization p := by omega
      have h3 : b₃.factorization p < b₁.factorization p := by omega
      have hvB := h.concat_b_factorization_eq_of_unique_max₁ hp h2 h3
      have hpeB : p ^ b₁.factorization p ∣ concat3 b₁ b₂ b₃ :=
        (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.concat_b_pos)).mpr (by omega)
      have hpeb1 : p ^ b₁.factorization p ∣ b₁ := Nat.ordProj_dvd b₁ p
      have hpeC1 : p ^ b₁.factorization p ∣ compC₁ b₂ b₃ := by
        rw [concat3_eq_compC₁] at hpeB
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hpeb1 _)).mp hpeB
      have hvC1 : b₁.factorization p ≤ (compC₁ b₂ b₃).factorization p :=
        (hp.pow_dvd_iff_le_factorization hC₁).mp hpeC1
      exact le_trans hvC1 (le_trans (le_max_right _ _) (le_max_right _ _))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem dvd_lcm_compC₂ (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    b₂ ∣ Nat.lcm b₁ (Nat.lcm b₃ (compC₂ b₁ b₂ b₃)) := by
  have hb₁ : b₁ ≠ 0 := Nat.ne_of_gt h.b₁_pos
  have hb₂ : b₂ ≠ 0 := Nat.ne_of_gt h.b₂_pos
  have hb₃ : b₃ ≠ 0 := Nat.ne_of_gt h.b₃_pos
  have hC₂ : compC₂ b₁ b₂ b₃ ≠ 0 := Nat.ne_of_gt (compC₂_pos h.b₃_pos)
  have hlcm3 : Nat.lcm b₃ (compC₂ b₁ b₂ b₃) ≠ 0 := Nat.lcm_ne_zero hb₃ hC₂
  have hlcm : Nat.lcm b₁ (Nat.lcm b₃ (compC₂ b₁ b₂ b₃)) ≠ 0 := Nat.lcm_ne_zero hb₁ hlcm3
  rw [← Nat.factorization_le_iff_dvd hb₂ hlcm]
  intro p
  rw [Nat.factorization_lcm hb₁ hlcm3, Nat.factorization_lcm hb₃ hC₂]
  simp only [Finsupp.sup_apply]
  by_cases hp : p.Prime
  · by_cases hle : b₂.factorization p ≤ max (b₁.factorization p) (b₃.factorization p)
    · exact le_trans hle (max_le_max le_rfl (le_max_left _ _))
    · have h1 : b₁.factorization p < b₂.factorization p := by omega
      have h3 : b₃.factorization p < b₂.factorization p := by omega
      have hvB := h.concat_b_factorization_eq_of_unique_max₂ hp h1 h3
      have hpeB : p ^ b₂.factorization p ∣ concat3 b₁ b₂ b₃ :=
        (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.concat_b_pos)).mpr (by omega)
      have hpeb2 : p ^ b₂.factorization p ∣ b₂ := Nat.ordProj_dvd b₂ p
      have hpeC2 : p ^ b₂.factorization p ∣ compC₂ b₁ b₂ b₃ := by
        rw [concat3_eq_compC₂] at hpeB
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hpeb2 _)).mp hpeB
      have hvC2 : b₂.factorization p ≤ (compC₂ b₁ b₂ b₃).factorization p :=
        (hp.pow_dvd_iff_le_factorization hC₂).mp hpeC2
      exact le_trans hvC2 (le_trans (le_max_right _ _) (le_max_right _ _))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem dvd_lcm_compC₃ (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    b₃ ∣ Nat.lcm b₁ (Nat.lcm b₂ (compC₃ b₁ b₂ b₃)) := by
  have hb₁ : b₁ ≠ 0 := Nat.ne_of_gt h.b₁_pos
  have hb₂ : b₂ ≠ 0 := Nat.ne_of_gt h.b₂_pos
  have hb₃ : b₃ ≠ 0 := Nat.ne_of_gt h.b₃_pos
  have hC₃ : compC₃ b₁ b₂ b₃ ≠ 0 := Nat.ne_of_gt (compC₃_pos h.b₁_pos)
  have hlcm2 : Nat.lcm b₂ (compC₃ b₁ b₂ b₃) ≠ 0 := Nat.lcm_ne_zero hb₂ hC₃
  have hlcm : Nat.lcm b₁ (Nat.lcm b₂ (compC₃ b₁ b₂ b₃)) ≠ 0 := Nat.lcm_ne_zero hb₁ hlcm2
  rw [← Nat.factorization_le_iff_dvd hb₃ hlcm]
  intro p
  rw [Nat.factorization_lcm hb₁ hlcm2, Nat.factorization_lcm hb₂ hC₃]
  simp only [Finsupp.sup_apply]
  by_cases hp : p.Prime
  · by_cases hle : b₃.factorization p ≤ max (b₁.factorization p) (b₂.factorization p)
    · exact le_trans hle (max_le_max le_rfl (le_max_left _ _))
    · have h1 : b₁.factorization p < b₃.factorization p := by omega
      have h2 : b₂.factorization p < b₃.factorization p := by omega
      have hvB := h.concat_b_factorization_eq_of_unique_max₃ hp h1 h2
      have hpeB : p ^ b₃.factorization p ∣ concat3 b₁ b₂ b₃ :=
        (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.concat_b_pos)).mpr (by omega)
      have hpeb3 : p ^ b₃.factorization p ∣ b₃ := Nat.ordProj_dvd b₃ p
      have hpeC3 : p ^ b₃.factorization p ∣ compC₃ b₁ b₂ b₃ := by
        rw [concat3_eq_compC₃] at hpeB
        exact (Nat.dvd_add_right hpeb3).mp hpeB
      have hvC3 : b₃.factorization p ≤ (compC₃ b₁ b₂ b₃).factorization p :=
        (hp.pow_dvd_iff_le_factorization hC₃).mp hpeC3
      exact le_trans hvC3 (le_trans (le_max_right _ _) (le_max_right _ _))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem b₃_dvd_Q_G_pow (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    b₃ ∣ prefixQ b₁ b₂ * prodG b₁ b₂ * 10 ^ numDigits b₃ := by
  refine dvd_trans h.dvd_lcm_compC₃ ?_
  apply Nat.lcm_dvd
  · refine ⟨prefixQ b₁ b₂ * b₂ * 10 ^ numDigits b₃, ?_⟩
    unfold prodG; ring
  · apply Nat.lcm_dvd
    · refine ⟨prefixQ b₁ b₂ * b₁ * 10 ^ numDigits b₃, ?_⟩
      unfold prodG; ring
    · refine ⟨prodG b₁ b₂, ?_⟩
      unfold compC₃; ring

/-! ### Theorem 3b (C05): Dyadic Rules (including Odd `H` and Mod-8 Parity) -/

theorem odd_sphereH_of_even_denom (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃)
    (he : 0 < (qLcm b₁ b₂ b₃).factorization 2) :
    Odd (sphereH a₁ a₂ a₃ b₁ b₂ b₃) := by
  have hE := h.qLcm_factorization 2
  have hpos : 0 < max (b₁.factorization 2) (max (b₂.factorization 2) (b₃.factorization 2)) := by
    omega
  obtain ⟨_, hvB, _⟩ := h.two_adic_of_even_denom hpos
  have hw := congrArg (fun n => n.factorization 2) h.word_eq
  rw [Nat.factorization_mul (Nat.ne_of_gt h.qLcm_pos) (Nat.ne_of_gt h.concat_a_pos),
      Nat.factorization_mul (Nat.ne_of_gt h.sphereH_pos) (Nat.ne_of_gt h.concat_b_pos)] at hw
  simp only [Finsupp.coe_add, Pi.add_apply] at hw
  have hH0 : (sphereH a₁ a₂ a₃ b₁ b₂ b₃).factorization 2 = 0 := by omega
  have hndvd : ¬ 2 ∣ sphereH a₁ a₂ a₃ b₁ b₂ b₃ := fun hd => by
    have := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.ne_of_gt h.sphereH_pos)).mp hd
    omega
  rw [Nat.odd_iff]; omega

private theorem sq_mod_eight_of_odd {n : ℕ} (h : n % 2 = 1) : n ^ 2 % 8 = 1 := by
  have hm := Nat.mod_lt n (by decide : 0 < 8)
  rw [Nat.pow_mod]
  have h2 : (n % 8) % 2 = 1 := by omega
  generalize n % 8 = r at hm h2 ⊢
  interval_cases r <;> simp_all

private theorem sq_mod_eight_of_v2_eq_one {n : ℕ} (hn : n ≠ 0) (hv : n.factorization 2 = 1) :
    n ^ 2 % 8 = 4 := by
  have hd2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hnd4 : ¬ 4 ∣ n := fun h4 => by
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp (show 2 ^ 2 ∣ n from h4)
    omega
  have hm := Nat.mod_lt n (by decide : 0 < 8)
  rw [Nat.pow_mod]
  have hr2 : (n % 8) % 2 = 0 := by omega
  have hr4 : (n % 8) % 4 ≠ 0 := by omega
  generalize n % 8 = r at hm hr2 hr4 ⊢
  interval_cases r <;> simp_all

private theorem sq_mod_eight_of_v2_ge_two {n : ℕ} (hn : n ≠ 0) (hv : 2 ≤ n.factorization 2) :
    n ^ 2 % 8 = 0 := by
  have hd4 : 2 ^ 2 ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr hv
  rcases hd4 with ⟨k, rfl⟩
  have : (2 ^ 2 * k) ^ 2 = 8 * (2 * k ^ 2) := by ring
  rw [this, Nat.mul_mod_right]

/-- Theorem 3b(2): Mod-8 dyadic parity rule. When `E₂ ≥ 2`, the number of denominators with
`v₂(bᵣ) = E₂ - 1` is even (`0` or `2`, never `1`). -/
theorem dyadic_mod8_parity (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃)
    (hE2 : 2 ≤ (qLcm b₁ b₂ b₃).factorization 2) :
    let E₂ := (qLcm b₁ b₂ b₃).factorization 2
    ((if b₁.factorization 2 = E₂ - 1 then 1 else 0) +
     (if b₂.factorization 2 = E₂ - 1 then 1 else 0) +
     (if b₃.factorization 2 = E₂ - 1 then 1 else 0)) % 2 = 0 := by
  intro E₂
  have hq : qLcm b₁ b₂ b₃ ≠ 0 := Nat.ne_of_gt h.qLcm_pos
  have hHodd : sphereH a₁ a₂ a₃ b₁ b₂ b₃ % 2 = 1 :=
    Nat.odd_iff.mp (h.odd_sphereH_of_even_denom (by omega))
  have hHsq : sphereH a₁ a₂ a₃ b₁ b₂ b₃ ^ 2 % 8 = 1 := sq_mod_eight_of_odd hHodd
  have term_mod8 : ∀ {a b y : ℕ}, 0 < a → 0 < b → Nat.Coprime a b → b ∣ qLcm b₁ b₂ b₃ →
      y = (qLcm b₁ b₂ b₃ / b) * a →
      y ^ 2 % 8 =
        if b.factorization 2 = E₂ then 1
        else if b.factorization 2 = E₂ - 1 then 4
        else 0 := by
    intro a b y ha hb hcop hdvd hy
    have hqdiv_ne : qLcm b₁ b₂ b₃ / b ≠ 0 :=
      Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd h.qLcm_pos hdvd) hb)
    have hyne : y ≠ 0 := by rw [hy]; exact mul_ne_zero hqdiv_ne (Nat.ne_of_gt ha)
    have hfdiv : (qLcm b₁ b₂ b₃ / b).factorization 2 = E₂ - b.factorization 2 := by
      have hmul : (qLcm b₁ b₂ b₃ / b) * b = qLcm b₁ b₂ b₃ := Nat.div_mul_cancel hdvd
      have hfm := congrArg (fun n => n.factorization 2) hmul
      rw [Nat.factorization_mul hqdiv_ne (Nat.ne_of_gt hb)] at hfm
      simp only [Finsupp.coe_add, Pi.add_apply] at hfm
      omega
    have hfy : y.factorization 2 = E₂ - b.factorization 2 + a.factorization 2 := by
      rw [hy, Nat.factorization_mul hqdiv_ne (Nat.ne_of_gt ha)]; simp [hfdiv]
    have hble : b.factorization 2 ≤ E₂ :=
      (Nat.factorization_le_iff_dvd (Nat.ne_of_gt hb) hq).mpr hdvd 2
    by_cases htop : b.factorization 2 = E₂
    · simp only [htop, ↓reduceIte]
      have h2b : 2 ∣ b := Nat.dvd_of_factorization_pos (by omega)
      have h2a : ¬ 2 ∣ a := fun ha' => Nat.prime_two.not_dvd_one (hcop ▸ Nat.dvd_gcd ha' h2b)
      have haz : a.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2a
      have hy0 : y.factorization 2 = 0 := by omega
      have hyodd : y % 2 = 1 := by
        have hnd : ¬ 2 ∣ y := fun hd => by
          have := (Nat.prime_two.dvd_iff_one_le_factorization hyne).mp hd; omega
        omega
      exact sq_mod_eight_of_odd hyodd
    · simp only [htop, ↓reduceIte]
      by_cases hsub : b.factorization 2 = E₂ - 1
      · simp only [hsub, ↓reduceIte]
        have h2b : 2 ∣ b := Nat.dvd_of_factorization_pos (by omega)
        have h2a : ¬ 2 ∣ a := fun ha' => Nat.prime_two.not_dvd_one (hcop ▸ Nat.dvd_gcd ha' h2b)
        have haz : a.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2a
        have hy1 : y.factorization 2 = 1 := by omega
        exact sq_mod_eight_of_v2_eq_one hyne hy1
      · simp only [hsub, ↓reduceIte]
        have hy2 : 2 ≤ y.factorization 2 := by omega
        exact sq_mod_eight_of_v2_ge_two hyne hy2
  have hm1 := term_mod8 (y := sphereY₁ a₁ b₁ b₂ b₃) h.a₁_pos h.b₁_pos h.coprime₁ b₁_dvd_qLcm rfl
  have hm2 := term_mod8 (y := sphereY₂ a₂ b₁ b₂ b₃) h.a₂_pos h.b₂_pos h.coprime₂ b₂_dvd_qLcm rfl
  have hm3 := term_mod8 (y := sphereY₃ a₃ b₁ b₂ b₃) h.a₃_pos h.b₃_pos h.coprime₃ b₃_dvd_qLcm rfl
  have hmod : (sphereY₁ a₁ b₁ b₂ b₃ ^ 2 + sphereY₂ a₂ b₁ b₂ b₃ ^ 2 +
      sphereY₃ a₃ b₁ b₂ b₃ ^ 2) % 8 = sphereH a₁ a₂ a₃ b₁ b₂ b₃ ^ 2 % 8 :=
    congrArg (· % 8) h.sphere_eq
  rw [Nat.add_mod, Nat.add_mod (_ ^ 2), hm1, hm2, hm3, hHsq] at hmod
  have hqfac := h.qLcm_factorization 2
  have hpos : 0 < max (b₁.factorization 2) (max (b₂.factorization 2) (b₃.factorization 2)) := by
    omega
  obtain ⟨huniq, _, _⟩ := h.two_adic_of_even_denom hpos
  have hEne : E₂ ≠ E₂ - 1 := by omega
  rcases huniq with ⟨e1, l2, l3⟩ | ⟨l1, e2, l3⟩ | ⟨l1, l2, e3⟩
  · have e1' : b₁.factorization 2 = E₂ := by omega
    have n2 : b₂.factorization 2 ≠ E₂ := by omega
    have n3 : b₃.factorization 2 ≠ E₂ := by omega
    simp only [e1', n2, n3, hEne, ↓reduceIte] at hmod ⊢
    by_cases c2 : b₂.factorization 2 = E₂ - 1 <;>
    by_cases c3 : b₃.factorization 2 = E₂ - 1 <;>
    simp [c2, c3] at hmod ⊢
  · have n1 : b₁.factorization 2 ≠ E₂ := by omega
    have e2' : b₂.factorization 2 = E₂ := by omega
    have n3 : b₃.factorization 2 ≠ E₂ := by omega
    simp only [n1, e2', n3, hEne, ↓reduceIte] at hmod ⊢
    by_cases c1 : b₁.factorization 2 = E₂ - 1 <;>
    by_cases c3 : b₃.factorization 2 = E₂ - 1 <;>
    simp [c1, c3] at hmod ⊢
  · have n1 : b₁.factorization 2 ≠ E₂ := by omega
    have n2 : b₂.factorization 2 ≠ E₂ := by omega
    have e3' : b₃.factorization 2 = E₂ := by omega
    simp only [n1, n2, e3', hEne, ↓reduceIte] at hmod ⊢
    by_cases c1 : b₁.factorization 2 = E₂ - 1 <;>
    by_cases c2 : b₂.factorization 2 = E₂ - 1 <;>
    simp [c1, c2] at hmod ⊢

/-- Theorem 3b(3): Odd `b₃` forces all three denominators `b₁, b₂, b₃` to be odd. -/
theorem all_odd_of_odd_b₃ (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) (hb₃ : Odd b₃) :
    Odd b₁ ∧ Odd b₂ ∧ Odd b₃ := by
  have hnd3 : ¬ 2 ∣ b₃ := by
    rw [Nat.odd_iff] at hb₃; omega
  have hnd1 : ¬ 2 ∣ b₁ := fun hd => hnd3 (h.two_dvd_b₃_of_even_denom (Or.inl hd))
  have hnd2 : ¬ 2 ∣ b₂ := fun hd => hnd3 (h.two_dvd_b₃_of_even_denom (Or.inr (Or.inl hd)))
  exact ⟨Nat.odd_iff.mpr (by omega), Nat.odd_iff.mpr (by omega), hb₃⟩

/-! ### Theorem 3c: Strengthened Complement Divisibility for `p = 2` and `p ≡ 3 (mod 4)` -/

private theorem beta_factorization_lt_of_comp_lt {p b W C B : ℕ} (hp : p.Prime)
    (hB : B = b * W + C) (hCne : C ≠ 0) (hlt : C.factorization p < b.factorization p) :
    B.factorization p = C.factorization p := by
  set t := C.factorization p
  have hBne : B ≠ 0 := by omega
  have hptC : p ^ t ∣ C := Nat.ordProj_dvd C p
  have hpt1b : p ^ (t + 1) ∣ b :=
    (hp.pow_dvd_iff_le_factorization (by
      intro hb0; subst hb0; simp at hlt)).mpr hlt
  have hptb : p ^ t ∣ b := dvd_trans (Nat.pow_dvd_pow p (Nat.le_succ t)) hpt1b
  have hptB : p ^ t ∣ B := by
    rw [hB]; exact dvd_add (dvd_mul_of_dvd_left hptb W) hptC
  have hnpt1B : ¬ p ^ (t + 1) ∣ B := by
    intro hdiv
    rw [hB] at hdiv
    have hpt1C : p ^ (t + 1) ∣ C := (Nat.dvd_add_right (dvd_mul_of_dvd_left hpt1b W)).mp hdiv
    have := (hp.pow_dvd_iff_le_factorization hCne).mp hpt1C
    omega
  have hge : t ≤ B.factorization p := (hp.pow_dvd_iff_le_factorization hBne).mp hptB
  have hlt' : ¬ t + 1 ≤ B.factorization p := fun hle =>
    hnpt1B ((hp.pow_dvd_iff_le_factorization hBne).mpr hle)
  omega

private theorem not_dvd_H_of_p_mod4_eq3_not_all_max (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃)
    {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (hE : 0 < (qLcm b₁ b₂ b₃).factorization p)
    (hnotall : ¬ (b₁.factorization p = (qLcm b₁ b₂ b₃).factorization p ∧
                  b₂.factorization p = (qLcm b₁ b₂ b₃).factorization p ∧
                  b₃.factorization p = (qLcm b₁ b₂ b₃).factorization p)) :
    ¬ p ∣ sphereH a₁ a₂ a₃ b₁ b₂ b₃ := by
  intro hpH
  set E := (qLcm b₁ b₂ b₃).factorization p
  obtain ⟨hy1, hy2, hy3⟩ := h.dvd_sphereY_iff_lt_qLcm hp hE
  have hqfac := h.qLcm_factorization p
  have h1le : b₁.factorization p ≤ E := by omega
  have h2le : b₂.factorization p ≤ E := by omega
  have h3le : b₃.factorization p ≤ E := by omega
  have hpy : p ∣ sphereY₁ a₁ b₁ b₂ b₃ ^ 2 + sphereY₂ a₂ b₁ b₂ b₃ ^ 2 + sphereY₃ a₃ b₁ b₂ b₃ ^ 2 := by
    rw [h.sphere_eq]; exact dvd_trans hpH (dvd_pow_self _ (by decide))
  have hlt_or : b₁.factorization p < E ∨ b₂.factorization p < E ∨ b₃.factorization p < E := by
    omega
  have hat_least : b₁.factorization p = E ∨ b₂.factorization p = E ∨ b₃.factorization p = E := by
    omega
  rcases hlt_or with hlt1 | hlt2 | hlt3
  · have d1 : p ∣ sphereY₁ a₁ b₁ b₂ b₃ := hy1.mpr hlt1
    have d1sq : p ∣ sphereY₁ a₁ b₁ b₂ b₃ ^ 2 := dvd_trans d1 (dvd_pow_self _ (by decide))
    have d23 : p ∣ sphereY₂ a₂ b₁ b₂ b₃ ^ 2 + sphereY₃ a₃ b₁ b₂ b₃ ^ 2 := by
      have : sphereY₁ a₁ b₁ b₂ b₃ ^ 2 + (sphereY₂ a₂ b₁ b₂ b₃ ^ 2 + sphereY₃ a₃ b₁ b₂ b₃ ^ 2) =
          sphereY₁ a₁ b₁ b₂ b₃ ^ 2 + sphereY₂ a₂ b₁ b₂ b₃ ^ 2 + sphereY₃ a₃ b₁ b₂ b₃ ^ 2 := by ring
      exact (Nat.dvd_add_right d1sq).mp (this.symm ▸ hpy)
    obtain ⟨d2, d3⟩ := dvd_and_dvd_of_dvd_sq_add_sq_nat hp hp4 d23
    have hlt2 := hy2.mp d2; have hlt3 := hy3.mp d3; omega
  · have d2 : p ∣ sphereY₂ a₂ b₁ b₂ b₃ := hy2.mpr hlt2
    have d2sq : p ∣ sphereY₂ a₂ b₁ b₂ b₃ ^ 2 := dvd_trans d2 (dvd_pow_self _ (by decide))
    have d13 : p ∣ sphereY₁ a₁ b₁ b₂ b₃ ^ 2 + sphereY₃ a₃ b₁ b₂ b₃ ^ 2 := by
      have : sphereY₂ a₂ b₁ b₂ b₃ ^ 2 + (sphereY₁ a₁ b₁ b₂ b₃ ^ 2 + sphereY₃ a₃ b₁ b₂ b₃ ^ 2) =
          sphereY₁ a₁ b₁ b₂ b₃ ^ 2 + sphereY₂ a₂ b₁ b₂ b₃ ^ 2 + sphereY₃ a₃ b₁ b₂ b₃ ^ 2 := by ring
      exact (Nat.dvd_add_right d2sq).mp (this.symm ▸ hpy)
    obtain ⟨d1, d3⟩ := dvd_and_dvd_of_dvd_sq_add_sq_nat hp hp4 d13
    have hlt1 := hy1.mp d1; have hlt3 := hy3.mp d3; omega
  · have d3 : p ∣ sphereY₃ a₃ b₁ b₂ b₃ := hy3.mpr hlt3
    have d3sq : p ∣ sphereY₃ a₃ b₁ b₂ b₃ ^ 2 := dvd_trans d3 (dvd_pow_self _ (by decide))
    have d12 : p ∣ sphereY₁ a₁ b₁ b₂ b₃ ^ 2 + sphereY₂ a₂ b₁ b₂ b₃ ^ 2 :=
      (Nat.dvd_add_left d3sq).mp hpy
    obtain ⟨d1, d2⟩ := dvd_and_dvd_of_dvd_sq_add_sq_nat hp hp4 d12
    have hlt1 := hy1.mp d1; have hlt2 := hy2.mp d2; omega

theorem factorization_b₁_le_compC₁ (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃)
    {p : ℕ} (hp : p.Prime) (hp23 : p = 2 ∨ p % 4 = 3) :
    b₁.factorization p ≤ (compC₁ b₂ b₃).factorization p := by
  by_contra hlt; push Not at hlt
  have hC1ne : compC₁ b₂ b₃ ≠ 0 := Nat.ne_of_gt (compC₁_pos h.b₃_pos)
  have hvB := beta_factorization_lt_of_comp_lt hp (concat3_eq_compC₁ b₁ b₂ b₃) hC1ne hlt
  have hqfac := h.qLcm_factorization p
  have hEpos : 0 < (qLcm b₁ b₂ b₃).factorization p := by omega
  have hndH : ¬ p ∣ sphereH a₁ a₂ a₃ b₁ b₂ b₃ := by
    rcases hp23 with rfl | hp4
    · have hodd := Nat.odd_iff.mp (h.odd_sphereH_of_even_denom hEpos); omega
    · refine h.not_dvd_H_of_p_mod4_eq3_not_all_max hp hp4 hEpos ?_
      rintro ⟨e1, e2, e3⟩
      have hd2 : p ^ (qLcm b₁ b₂ b₃).factorization p ∣ b₂ :=
        (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.b₂_pos)).mpr (by omega)
      have hd3 : p ^ (qLcm b₁ b₂ b₃).factorization p ∣ b₃ :=
        (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.b₃_pos)).mpr (by omega)
      have hdC : p ^ (qLcm b₁ b₂ b₃).factorization p ∣ compC₁ b₂ b₃ :=
        dvd_add (dvd_mul_of_dvd_left hd2 _) hd3
      have := (hp.pow_dvd_iff_le_factorization hC1ne).mp hdC
      omega
  have hHz : (sphereH a₁ a₂ a₃ b₁ b₂ b₃).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hndH
  have hw := congrArg (fun n => n.factorization p) h.word_eq
  rw [Nat.factorization_mul (Nat.ne_of_gt h.qLcm_pos) (Nat.ne_of_gt h.concat_a_pos),
      Nat.factorization_mul (Nat.ne_of_gt h.sphereH_pos) (Nat.ne_of_gt h.concat_b_pos)] at hw
  simp only [Finsupp.coe_add, Pi.add_apply] at hw
  omega

theorem factorization_b₂_le_compC₂ (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃)
    {p : ℕ} (hp : p.Prime) (hp23 : p = 2 ∨ p % 4 = 3) :
    b₂.factorization p ≤ (compC₂ b₁ b₂ b₃).factorization p := by
  by_contra hlt; push Not at hlt
  have hC2ne : compC₂ b₁ b₂ b₃ ≠ 0 := Nat.ne_of_gt (compC₂_pos h.b₃_pos)
  have hvB := beta_factorization_lt_of_comp_lt hp (concat3_eq_compC₂ b₁ b₂ b₃) hC2ne hlt
  have hqfac := h.qLcm_factorization p
  have hEpos : 0 < (qLcm b₁ b₂ b₃).factorization p := by omega
  have hndH : ¬ p ∣ sphereH a₁ a₂ a₃ b₁ b₂ b₃ := by
    rcases hp23 with rfl | hp4
    · have hodd := Nat.odd_iff.mp (h.odd_sphereH_of_even_denom hEpos); omega
    · refine h.not_dvd_H_of_p_mod4_eq3_not_all_max hp hp4 hEpos ?_
      rintro ⟨e1, e2, e3⟩
      have hd1 : p ^ (qLcm b₁ b₂ b₃).factorization p ∣ b₁ :=
        (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.b₁_pos)).mpr (by omega)
      have hd3 : p ^ (qLcm b₁ b₂ b₃).factorization p ∣ b₃ :=
        (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.b₃_pos)).mpr (by omega)
      have hdC : p ^ (qLcm b₁ b₂ b₃).factorization p ∣ compC₂ b₁ b₂ b₃ :=
        dvd_add (dvd_mul_of_dvd_left hd1 _) hd3
      have := (hp.pow_dvd_iff_le_factorization hC2ne).mp hdC
      omega
  have hHz : (sphereH a₁ a₂ a₃ b₁ b₂ b₃).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hndH
  have hw := congrArg (fun n => n.factorization p) h.word_eq
  rw [Nat.factorization_mul (Nat.ne_of_gt h.qLcm_pos) (Nat.ne_of_gt h.concat_a_pos),
      Nat.factorization_mul (Nat.ne_of_gt h.sphereH_pos) (Nat.ne_of_gt h.concat_b_pos)] at hw
  simp only [Finsupp.coe_add, Pi.add_apply] at hw
  omega

theorem factorization_b₃_le_compC₃ (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃)
    {p : ℕ} (hp : p.Prime) (hp23 : p = 2 ∨ p % 4 = 3) :
    b₃.factorization p ≤ (compC₃ b₁ b₂ b₃).factorization p := by
  by_contra hlt; push Not at hlt
  have hC3ne : compC₃ b₁ b₂ b₃ ≠ 0 := Nat.ne_of_gt (compC₃_pos h.b₁_pos)
  have hBeq : concat3 b₁ b₂ b₃ = b₃ * 1 + compC₃ b₁ b₂ b₃ := by
    rw [mul_one, concat3_eq_compC₃]
  have hvB := beta_factorization_lt_of_comp_lt hp hBeq hC3ne hlt
  have hqfac := h.qLcm_factorization p
  have hEpos : 0 < (qLcm b₁ b₂ b₃).factorization p := by omega
  have hndH : ¬ p ∣ sphereH a₁ a₂ a₃ b₁ b₂ b₃ := by
    rcases hp23 with rfl | hp4
    · have hodd := Nat.odd_iff.mp (h.odd_sphereH_of_even_denom hEpos); omega
    · refine h.not_dvd_H_of_p_mod4_eq3_not_all_max hp hp4 hEpos ?_
      rintro ⟨e1, e2, e3⟩
      have hd1 : p ^ (qLcm b₁ b₂ b₃).factorization p ∣ b₁ :=
        (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.b₁_pos)).mpr (by omega)
      have hd2 : p ^ (qLcm b₁ b₂ b₃).factorization p ∣ b₂ :=
        (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.b₂_pos)).mpr (by omega)
      have hdC : p ^ (qLcm b₁ b₂ b₃).factorization p ∣ compC₃ b₁ b₂ b₃ := by
        unfold compC₃ prefixQ concat2
        exact dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_left hd1 _) hd2) _
      have := (hp.pow_dvd_iff_le_factorization hC3ne).mp hdC
      omega
  have hHz : (sphereH a₁ a₂ a₃ b₁ b₂ b₃).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hndH
  have hw := congrArg (fun n => n.factorization p) h.word_eq
  rw [Nat.factorization_mul (Nat.ne_of_gt h.qLcm_pos) (Nat.ne_of_gt h.concat_a_pos),
      Nat.factorization_mul (Nat.ne_of_gt h.sphereH_pos) (Nat.ne_of_gt h.concat_b_pos)] at hw
  simp only [Finsupp.coe_add, Pi.add_apply] at hw
  omega

/-- Corollary (C08): If `b₃ ≤ 9`, then `b₃ ∣ 10 * Q`. -/
theorem b₃_dvd_ten_mul_Q_of_le_nine (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) (hb₃ : b₃ ≤ 9) :
    b₃ ∣ 10 * prefixQ b₁ b₂ := by
  have hm3 : numDigits b₃ = 1 := (numDigits_eq_iff (by decide : 1 ≤ 1)).mpr ⟨h.b₃_pos, by omega⟩
  have hC3 : compC₃ b₁ b₂ b₃ = 10 * prefixQ b₁ b₂ := by
    unfold compC₃; rw [hm3, pow_one, mul_comm]
  have hneQ : 10 * prefixQ b₁ b₂ ≠ 0 := by
    rw [← hC3]; exact Nat.ne_of_gt (compC₃_pos h.b₁_pos)
  rw [← Nat.factorization_le_iff_dvd (Nat.ne_of_gt h.b₃_pos) hneQ]
  intro p
  by_cases hp : p.Prime
  · by_cases hple : p ≤ 9
    · have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
        interval_cases p
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · left; rfl
        · right; left; rfl
        · exact absurd hp (by decide)
        · right; right; left; rfl
        · exact absurd hp (by decide)
        · right; right; right; rfl
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
      rcases hp_cases with rfl | rfl | rfl | rfl
      · simpa [hC3] using h.factorization_b₃_le_compC₃ hp (Or.inl rfl)
      · simpa [hC3] using h.factorization_b₃_le_compC₃ hp (Or.inr (by decide))
      · have hle1 : b₃.factorization 5 ≤ 1 := by
          by_contra hgt; push Not at hgt
          have hd25 : 5 ^ 2 ∣ b₃ := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.b₃_pos)).mpr hgt
          have := Nat.le_of_dvd h.b₃_pos hd25; omega
        have hge1 : 1 ≤ (10 * prefixQ b₁ b₂).factorization 5 :=
          (hp.dvd_iff_one_le_factorization hneQ).mp (dvd_mul_of_dvd_left (by decide) _)
        omega
      · simpa [hC3] using h.factorization_b₃_le_compC₃ hp (Or.inr (by decide))
    · have : b₃.factorization p = 0 := Nat.factorization_eq_zero_of_lt (by omega)
      omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end IsSolution

end ConcatConjecture
