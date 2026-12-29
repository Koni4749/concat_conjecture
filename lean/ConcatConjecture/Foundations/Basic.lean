import ConcatConjecture.Statement
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace ConcatConjecture

/-! ### Basic properties of `numDigits` -/

theorem numDigits_zero : numDigits 0 = 0 := by
  simp [numDigits]

theorem numDigits_eq_zero_iff {n : ℕ} : numDigits n = 0 ↔ n = 0 := by
  simp [numDigits, List.length_eq_zero_iff, Nat.digits_eq_nil_iff_eq_zero]

theorem numDigits_pos {n : ℕ} (hn : 0 < n) : 0 < numDigits n := by
  rw [Nat.pos_iff_ne_zero, ne_eq, numDigits_eq_zero_iff]
  exact Nat.ne_of_gt hn

theorem one_le_numDigits {n : ℕ} (hn : 0 < n) : 1 ≤ numDigits n :=
  numDigits_pos hn

theorem numDigits_le_iff {n k : ℕ} : numDigits n ≤ k ↔ n < 10 ^ k :=
  Nat.digits_length_le_iff (by decide : 1 < 10) n

theorem lt_numDigits_iff {n k : ℕ} : k < numDigits n ↔ 10 ^ k ≤ n :=
  Nat.lt_digits_length_iff (by decide : 1 < 10) n

theorem lt_ten_pow_numDigits (n : ℕ) : n < 10 ^ numDigits n :=
  numDigits_le_iff.mp le_rfl

theorem ten_pow_numDigits_sub_one_le {n : ℕ} (hn : 0 < n) :
    10 ^ (numDigits n - 1) ≤ n := by
  rw [← lt_numDigits_iff]
  exact Nat.sub_lt (numDigits_pos hn) (by decide)

theorem ten_pow_numDigits_le_ten_mul {n : ℕ} (hn : 0 < n) :
    10 ^ numDigits n ≤ 10 * n :=
  Nat.base_pow_length_digits_le 10 n (by decide) (Nat.ne_of_gt hn)

theorem numDigits_eq_iff {n k : ℕ} (hk : 1 ≤ k) :
    numDigits n = k ↔ 10 ^ (k - 1) ≤ n ∧ n < 10 ^ k := by
  rw [← lt_numDigits_iff, ← numDigits_le_iff]
  omega

theorem numDigits_mono {m n : ℕ} (h : m ≤ n) : numDigits m ≤ numDigits n :=
  Nat.le_length_digits_le 10 m n h

theorem numDigits_concat2 (x y : ℕ) :
    numDigits (concat2 x y) = numDigits x + numDigits y := by
  have hdig : Nat.digits 10 y ++ Nat.digits 10 x = Nat.digits 10 (concat2 x y) := by
    have h := Nat.digits_append_digits (b := 10) (m := x) (n := y) (by decide)
    simpa [concat2, numDigits, Nat.add_comm, Nat.mul_comm] using h
  unfold numDigits
  rw [← hdig, List.length_append, Nat.add_comm]

theorem numDigits_concat3 (x y z : ℕ) :
    numDigits (concat3 x y z) = numDigits x + numDigits y + numDigits z := by
  unfold concat3
  rw [numDigits_concat2, numDigits_concat2]

/-! ### Positivity, bounds, and modular properties of `concat2` and `concat3` -/

theorem concat2_pos_of_left {x y : ℕ} (hx : 0 < x) : 0 < concat2 x y := by
  unfold concat2
  positivity

theorem concat2_pos_of_right {x y : ℕ} (hy : 0 < y) : 0 < concat2 x y := by
  unfold concat2
  omega

theorem concat3_pos {x y z : ℕ} (hx : 0 < x) : 0 < concat3 x y z :=
  concat2_pos_of_left (concat2_pos_of_left hx)

theorem mul_pow_lt_concat2 {x y : ℕ} (hy : 0 < y) :
    x * 10 ^ numDigits y < concat2 x y := by
  unfold concat2
  omega

theorem concat2_lt_succ_mul_pow (x y : ℕ) :
    concat2 x y < (x + 1) * 10 ^ numDigits y := by
  unfold concat2
  have hy : y < 10 ^ numDigits y := lt_ten_pow_numDigits y
  linarith

theorem mul_pow_lt_concat3 {x y z : ℕ} (hz : 0 < z) :
    x * 10 ^ (numDigits y + numDigits z) < concat3 x y z := by
  rw [concat3_eq]
  omega

theorem concat3_lt_succ_mul_pow (x y z : ℕ) :
    concat3 x y z < (x + 1) * 10 ^ (numDigits y + numDigits z) := by
  rw [concat3_eq]
  have hy : y + 1 ≤ 10 ^ numDigits y := lt_ten_pow_numDigits y
  have hz : z < 10 ^ numDigits z := lt_ten_pow_numDigits z
  have h1 : y * 10 ^ numDigits z + z < (y + 1) * 10 ^ numDigits z := by
    linarith
  have h2 : (y + 1) * 10 ^ numDigits z ≤ 10 ^ numDigits y * 10 ^ numDigits z :=
    Nat.mul_le_mul_right _ hy
  rw [← pow_add] at h2
  linarith

theorem concat3_mod_pow_last (x y z : ℕ) :
    concat3 x y z % 10 ^ numDigits z = z := by
  rw [concat3_eq, pow_add]
  have hrew :
      x * (10 ^ numDigits y * 10 ^ numDigits z) + y * 10 ^ numDigits z + z =
        z + 10 ^ numDigits z * (x * 10 ^ numDigits y + y) := by
    ring
  rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lt_ten_pow_numDigits z)]

theorem concat3_modEq_last (x y z : ℕ) :
    concat3 x y z ≡ z [MOD 10 ^ numDigits z] := by
  change concat3 x y z % 10 ^ numDigits z = z % 10 ^ numDigits z
  rw [concat3_mod_pow_last, Nat.mod_eq_of_lt (lt_ten_pow_numDigits z)]

theorem concat3_modEq_concat2_tail (x y z : ℕ) :
    concat3 x y z ≡ concat2 y z [MOD 10 ^ (numDigits y + numDigits z)] := by
  have hlt : concat2 y z < 10 ^ (numDigits y + numDigits z) := by
    have h1 := concat2_lt_succ_mul_pow y z
    have h2 : y + 1 ≤ 10 ^ numDigits y := lt_ten_pow_numDigits y
    have h3 : (y + 1) * 10 ^ numDigits z ≤ 10 ^ numDigits y * 10 ^ numDigits z :=
      Nat.mul_le_mul_right _ h2
    rw [← pow_add] at h3
    omega
  change concat3 x y z % 10 ^ (numDigits y + numDigits z) =
    concat2 y z % 10 ^ (numDigits y + numDigits z)
  rw [concat3_eq]
  have hrew :
      x * 10 ^ (numDigits y + numDigits z) + y * 10 ^ numDigits z + z =
        concat2 y z + 10 ^ (numDigits y + numDigits z) * x := by
    unfold concat2
    ring
  rw [hrew, Nat.add_mul_mod_self_left]

theorem concat3_modEq_sum_mod_nine (x y z : ℕ) :
    concat3 x y z ≡ x + y + z [MOD 9] := by
  have hpow : ∀ k : ℕ, 10 ^ k ≡ 1 [MOD 9] := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ]
      simpa using ih.mul (show 10 ≡ 1 [MOD 9] by decide)
  rw [concat3_eq]
  have h1 := (Nat.ModEq.refl x).mul (hpow (numDigits y + numDigits z))
  have h2 := (Nat.ModEq.refl y).mul (hpow (numDigits z))
  simpa using (h1.add h2).add (Nat.ModEq.refl z)

/-! ### Accessors and denominator-cleared identities for `IsSolution` -/

namespace IsSolution

variable {a₁ a₂ a₃ b₁ b₂ b₃ : ℕ}

theorem a₁_pos (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) : 0 < a₁ := h.1
theorem a₂_pos (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) : 0 < a₂ := h.2.1
theorem a₃_pos (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) : 0 < a₃ := h.2.2.1
theorem b₁_pos (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) : 0 < b₁ := h.2.2.2.1
theorem b₂_pos (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) : 0 < b₂ := h.2.2.2.2.1
theorem b₃_pos (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) : 0 < b₃ := h.2.2.2.2.2.1
theorem coprime₁ (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) : Nat.Coprime a₁ b₁ := h.2.2.2.2.2.2.1
theorem coprime₂ (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) : Nat.Coprime a₂ b₂ := h.2.2.2.2.2.2.2.1
theorem coprime₃ (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) : Nat.Coprime a₃ b₃ := h.2.2.2.2.2.2.2.2.1

theorem eq_rat (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    ((a₁ : ℚ) / b₁) ^ 2 + ((a₂ : ℚ) / b₂) ^ 2 + ((a₃ : ℚ) / b₃) ^ 2 =
      ((concat3 a₁ a₂ a₃ : ℚ) / (concat3 b₁ b₂ b₃ : ℚ)) ^ 2 :=
  h.2.2.2.2.2.2.2.2.2

theorem concat_a_pos (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) : 0 < concat3 a₁ a₂ a₃ :=
  concat3_pos h.a₁_pos

theorem concat_b_pos (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) : 0 < concat3 b₁ b₂ b₃ :=
  concat3_pos h.b₁_pos

/-- Exact cleared-denominator equation in `ℕ`. -/
theorem nat_eq (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    (a₁ * b₂ * b₃ * concat3 b₁ b₂ b₃) ^ 2 +
      (b₁ * a₂ * b₃ * concat3 b₁ b₂ b₃) ^ 2 +
      (b₁ * b₂ * a₃ * concat3 b₁ b₂ b₃) ^ 2 =
    (b₁ * b₂ * b₃ * concat3 a₁ a₂ a₃) ^ 2 := by
  have hb₁ : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h.b₁_pos)
  have hb₂ : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h.b₂_pos)
  have hb₃ : (b₃ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h.b₃_pos)
  have hB : (concat3 b₁ b₂ b₃ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h.concat_b_pos)
  have hq := h.eq_rat
  have hq' :
      ((a₁ : ℚ) * b₂ * b₃ * concat3 b₁ b₂ b₃) ^ 2 +
        ((b₁ : ℚ) * a₂ * b₃ * concat3 b₁ b₂ b₃) ^ 2 +
        ((b₁ : ℚ) * b₂ * a₃ * concat3 b₁ b₂ b₃) ^ 2 =
      ((b₁ : ℚ) * b₂ * b₃ * concat3 a₁ a₂ a₃) ^ 2 := by
    field_simp [hb₁, hb₂, hb₃, hB] at hq
    linarith
  exact_mod_cast hq'

/-- Exact cleared-denominator equation in `ℤ`. -/
theorem int_eq (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    ((a₁ : ℤ) * b₂ * b₃ * concat3 b₁ b₂ b₃) ^ 2 +
      ((b₁ : ℤ) * a₂ * b₃ * concat3 b₁ b₂ b₃) ^ 2 +
      ((b₁ : ℤ) * b₂ * a₃ * concat3 b₁ b₂ b₃) ^ 2 =
    ((b₁ : ℤ) * b₂ * b₃ * concat3 a₁ a₂ a₃) ^ 2 := by
  exact_mod_cast h.nat_eq

/-! ### Strict ratio bounds -/

private theorem rat_div_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : (0 : ℚ) < (a : ℚ) / b := by
  positivity

private theorem rat_div_lt_of_sq_lt {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hsq : x ^ 2 < y ^ 2) :
    x < y := by
  by_contra h
  push Not at h
  have hle : y ^ 2 ≤ x ^ 2 := by nlinarith
  linarith

theorem ratio₁_lt (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    (a₁ : ℚ) / b₁ < (concat3 a₁ a₂ a₃ : ℚ) / (concat3 b₁ b₂ b₃ : ℚ) := by
  have h1 : (0 : ℚ) ≤ (a₁ : ℚ) / b₁ := by positivity
  have h2 : (0 : ℚ) ≤ (concat3 a₁ a₂ a₃ : ℚ) / (concat3 b₁ b₂ b₃ : ℚ) := by positivity
  have hp2 : (0 : ℚ) < ((a₂ : ℚ) / b₂) ^ 2 := sq_pos_of_pos (rat_div_pos h.a₂_pos h.b₂_pos)
  have hp3 : (0 : ℚ) < ((a₃ : ℚ) / b₃) ^ 2 := sq_pos_of_pos (rat_div_pos h.a₃_pos h.b₃_pos)
  apply rat_div_lt_of_sq_lt h1 h2
  linarith [h.eq_rat]

theorem ratio₂_lt (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    (a₂ : ℚ) / b₂ < (concat3 a₁ a₂ a₃ : ℚ) / (concat3 b₁ b₂ b₃ : ℚ) := by
  have h1 : (0 : ℚ) ≤ (a₂ : ℚ) / b₂ := by positivity
  have h2 : (0 : ℚ) ≤ (concat3 a₁ a₂ a₃ : ℚ) / (concat3 b₁ b₂ b₃ : ℚ) := by positivity
  have hp1 : (0 : ℚ) < ((a₁ : ℚ) / b₁) ^ 2 := sq_pos_of_pos (rat_div_pos h.a₁_pos h.b₁_pos)
  have hp3 : (0 : ℚ) < ((a₃ : ℚ) / b₃) ^ 2 := sq_pos_of_pos (rat_div_pos h.a₃_pos h.b₃_pos)
  apply rat_div_lt_of_sq_lt h1 h2
  linarith [h.eq_rat]

theorem ratio₃_lt (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    (a₃ : ℚ) / b₃ < (concat3 a₁ a₂ a₃ : ℚ) / (concat3 b₁ b₂ b₃ : ℚ) := by
  have h1 : (0 : ℚ) ≤ (a₃ : ℚ) / b₃ := by positivity
  have h2 : (0 : ℚ) ≤ (concat3 a₁ a₂ a₃ : ℚ) / (concat3 b₁ b₂ b₃ : ℚ) := by positivity
  have hp1 : (0 : ℚ) < ((a₁ : ℚ) / b₁) ^ 2 := sq_pos_of_pos (rat_div_pos h.a₁_pos h.b₁_pos)
  have hp2 : (0 : ℚ) < ((a₂ : ℚ) / b₂) ^ 2 := sq_pos_of_pos (rat_div_pos h.a₂_pos h.b₂_pos)
  apply rat_div_lt_of_sq_lt h1 h2
  linarith [h.eq_rat]

theorem mul_concat_b_lt₁ (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    a₁ * concat3 b₁ b₂ b₃ < concat3 a₁ a₂ a₃ * b₁ := by
  have hb₁ : (0 : ℚ) < b₁ := Nat.cast_pos.mpr h.b₁_pos
  have hB : (0 : ℚ) < concat3 b₁ b₂ b₃ := Nat.cast_pos.mpr h.concat_b_pos
  have hlt := h.ratio₁_lt
  rw [div_lt_div_iff₀ hb₁ hB] at hlt
  exact_mod_cast hlt

theorem mul_concat_b_lt₂ (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    a₂ * concat3 b₁ b₂ b₃ < concat3 a₁ a₂ a₃ * b₂ := by
  have hb₂ : (0 : ℚ) < b₂ := Nat.cast_pos.mpr h.b₂_pos
  have hB : (0 : ℚ) < concat3 b₁ b₂ b₃ := Nat.cast_pos.mpr h.concat_b_pos
  have hlt := h.ratio₂_lt
  rw [div_lt_div_iff₀ hb₂ hB] at hlt
  exact_mod_cast hlt

theorem mul_concat_b_lt₃ (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    a₃ * concat3 b₁ b₂ b₃ < concat3 a₁ a₂ a₃ * b₃ := by
  have hb₃ : (0 : ℚ) < b₃ := Nat.cast_pos.mpr h.b₃_pos
  have hB : (0 : ℚ) < concat3 b₁ b₂ b₃ := Nat.cast_pos.mpr h.concat_b_pos
  have hlt := h.ratio₃_lt
  rw [div_lt_div_iff₀ hb₃ hB] at hlt
  exact_mod_cast hlt

/-- Fundamental tail digit-length inequality:
`numDigits b₂ + numDigits b₃ ≤ numDigits a₂ + numDigits a₃`. -/
theorem tail_digits_b_le_a (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    numDigits b₂ + numDigits b₃ ≤ numDigits a₂ + numDigits a₃ := by
  by_contra hlt
  push Not at hlt
  set P := numDigits a₂ + numDigits a₃
  set Q := numDigits b₂ + numDigits b₃
  have hPQ : P + 1 ≤ Q := hlt
  have hpow : 10 * 10 ^ P ≤ 10 ^ Q := by
    calc 10 * 10 ^ P = 10 ^ (P + 1) := by rw [pow_succ, Nat.mul_comm]
      _ ≤ 10 ^ Q := Nat.pow_le_pow_right (by decide) hPQ
  have hB : b₁ * 10 ^ Q < concat3 b₁ b₂ b₃ := mul_pow_lt_concat3 h.b₃_pos
  have hA : concat3 a₁ a₂ a₃ < (a₁ + 1) * 10 ^ P := concat3_lt_succ_mul_pow a₁ a₂ a₃
  have hmain : a₁ * concat3 b₁ b₂ b₃ < concat3 a₁ a₂ a₃ * b₁ := h.mul_concat_b_lt₁
  have hlow : a₁ * (b₁ * 10 ^ Q) < a₁ * concat3 b₁ b₂ b₃ :=
    Nat.mul_lt_mul_of_pos_left hB h.a₁_pos
  have hhigh : concat3 a₁ a₂ a₃ * b₁ < (a₁ + 1) * 10 ^ P * b₁ :=
    Nat.mul_lt_mul_of_pos_right hA h.b₁_pos
  have hchain : a₁ * b₁ * (10 * 10 ^ P) < (a₁ + 1) * b₁ * 10 ^ P := by
    have hstep1 : a₁ * b₁ * (10 * 10 ^ P) ≤ a₁ * (b₁ * 10 ^ Q) := by
      calc a₁ * b₁ * (10 * 10 ^ P) ≤ a₁ * b₁ * 10 ^ Q := Nat.mul_le_mul_left _ hpow
        _ = a₁ * (b₁ * 10 ^ Q) := by ring
    have hstep2 : (a₁ + 1) * 10 ^ P * b₁ = (a₁ + 1) * b₁ * 10 ^ P := by ring
    omega
  have hpos : 0 < b₁ * 10 ^ P := Nat.mul_pos h.b₁_pos (by positivity)
  have hchain' : (10 * a₁) * (b₁ * 10 ^ P) < (a₁ + 1) * (b₁ * 10 ^ P) := by
    convert hchain using 1 <;> ring
  have hcancel : 10 * a₁ < a₁ + 1 := Nat.lt_of_mul_lt_mul_right hchain'
  have ha₁ : 0 < a₁ := h.a₁_pos
  omega

end IsSolution

/-! ### Helpers for disproving `Conjecture` via an explicit verified counterexample -/

theorem not_conjecture_of_isSolution {a₁ a₂ a₃ b₁ b₂ b₃ : ℕ}
    (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) : ¬ Conjecture :=
  fun hconj => hconj a₁ a₂ a₃ b₁ b₂ b₃ h

/-- Construct `IsSolution` from pure `ℕ` conditions (positivity, coprimality, and cleared-denominator
natural-number equality), enabling `norm_num` / `decide` verification without `native_decide`. -/
theorem isSolution_of_nat_eq {a₁ a₂ a₃ b₁ b₂ b₃ : ℕ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃)
    (hc₁ : Nat.Coprime a₁ b₁) (hc₂ : Nat.Coprime a₂ b₂) (hc₃ : Nat.Coprime a₃ b₃)
    (heq :
      (a₁ * b₂ * b₃ * concat3 b₁ b₂ b₃) ^ 2 +
        (b₁ * a₂ * b₃ * concat3 b₁ b₂ b₃) ^ 2 +
        (b₁ * b₂ * a₃ * concat3 b₁ b₂ b₃) ^ 2 =
      (b₁ * b₂ * b₃ * concat3 a₁ a₂ a₃) ^ 2) :
    IsSolution a₁ a₂ a₃ b₁ b₂ b₃ := by
  refine ⟨ha₁, ha₂, ha₃, hb₁, hb₂, hb₃, hc₁, hc₂, hc₃, ?_⟩
  have hBpos : 0 < concat3 b₁ b₂ b₃ := concat3_pos hb₁
  have hb₁q : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb₁)
  have hb₂q : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb₂)
  have hb₃q : (b₃ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb₃)
  have hBq : (concat3 b₁ b₂ b₃ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hBpos)
  have hq :
      ((a₁ : ℚ) * b₂ * b₃ * concat3 b₁ b₂ b₃) ^ 2 +
        ((b₁ : ℚ) * a₂ * b₃ * concat3 b₁ b₂ b₃) ^ 2 +
        ((b₁ : ℚ) * b₂ * a₃ * concat3 b₁ b₂ b₃) ^ 2 =
      ((b₁ : ℚ) * b₂ * b₃ * concat3 a₁ a₂ a₃) ^ 2 := by
    exact_mod_cast heq
  field_simp [hb₁q, hb₂q, hb₃q, hBq]
  linarith

end ConcatConjecture
