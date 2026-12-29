/-
  ProportionalPrefix.lean
  Formal Lean 4.36.0 proofs of the proportional-prefix theorems (a₁ / b₁ = a₂ / b₂):

  - Same-prefix equal-digits impossibility (`MuseSparkAudit.same_prefix_equal_digits_impossible`):
    No base-10 coprime solution satisfies a₁ = a₂, b₁ = b₂, and numDigits a = numDigits b.
  - Theorem P1 (`proportional_prefix_b_dvd_b3_base`, `proportional_prefix_b_dvd_b3`):
    In EVERY integer base β ≥ 2, b ∣ b₃ and (b₃ / b) ∣ (β^e + 1) * β^m₃ unconditionally.
  - Theorem P2 (`proportional_prefix_d_lt_e_false_base`, `proportional_prefix_d_lt_e_false`):
    In EVERY integer base β ≥ 2 (even without coprimality), d < e is impossible.
  - Theorem P3 (`proportional_prefix_d_eq_e_add_one_and_s3_nonneg`,
    `proportional_prefix_padic_and_odd_k_mod4`, `proportional_prefix_even_e_false`,
    `proportional_prefix_odd_e_ge_three`):
    In base 10, d = e + 1, 0 ≤ s₃ < e / 2, odd(k) ≡ 3 (mod 4), and ALL even e ≥ 2 → ∞ are impossible.

  Zero `sorry`, zero `admit`, zero `native_decide`, standard Lean axioms only.
-/
import ConcatConjecture.Foundations.Basic
import ConcatConjecture.Foundations.Core
import ConcatConjecture.Foundations.NormMod9
import ConcatConjecture.Foundations.PadicLaws
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace MuseSparkAudit

open ConcatConjecture

/-! ### Helper Arithmetic Lemmas -/

private lemma ten_pow_mod_three (e : ℕ) : 10 ^ e % 3 = 1 := by
  induction e with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]

private lemma ten_pow_add_one_not_sq (e p : ℕ) : 10 ^ e + 1 ≠ p ^ 2 := by
  intro h
  have h1 : (10 ^ e + 1) % 3 = 2 := by
    rw [Nat.add_mod, ten_pow_mod_three]
  have h2 : p ^ 2 % 3 = 0 ∨ p ^ 2 % 3 = 1 := by
    have hp : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hp with hp | hp | hp <;> simp [pow_two, Nat.mul_mod, hp]
  omega

private lemma exists_prime_dvd_mod_four_eq_three :
    ∀ n : ℕ, n % 4 = 3 → ∃ ℓ : ℕ, Nat.Prime ℓ ∧ ℓ ∣ n ∧ ℓ % 4 = 3 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hmod
    by_cases hp : Nat.Prime n
    · exact ⟨n, hp, dvd_refl n, hmod⟩
    · have hne0 : n ≠ 0 := by omega
      have hne1 : n ≠ 1 := by omega
      let q := n.minFac
      have hq_prime : Nat.Prime q := Nat.minFac_prime hne1
      have hq_dvd : q ∣ n := Nat.minFac_dvd n
      have hq_odd : q % 2 = 1 := by
        by_contra hev
        have h2 : 2 ∣ q := by omega
        have : 2 ∣ n := dvd_trans h2 hq_dvd
        omega
      by_cases hq3 : q % 4 = 3
      · exact ⟨q, hq_prime, hq_dvd, hq3⟩
      · have hq1 : q % 4 = 1 := by omega
        obtain ⟨m, hm⟩ := hq_dvd
        have hm_lt : m < n := by
          have hq_gt1 : 1 < q := hq_prime.one_lt
          have hm_pos : 0 < m := by
            by_contra hm0
            have : m = 0 := by omega
            subst this; omega
          nlinarith
        have hm_mod : m % 4 = 3 := by
          have : (q * m) % 4 = 3 := by rw [← hm]; exact hmod
          rw [Nat.mul_mod, hq1] at this
          omega
        obtain ⟨ℓ, hℓp, hℓm, hℓ3⟩ := ih m hm_lt hm_mod
        exact ⟨ℓ, hℓp, dvd_trans hℓm ⟨q, by rw [hm, mul_comm]⟩, hℓ3⟩

private lemma no_sq_add_one_dvd_prime_three_mod_four
    (ℓ X : ℕ) (hℓ : Nat.Prime ℓ) (h3 : ℓ % 4 = 3) (hdvd : ℓ ∣ X ^ 2 + 1) : False := by
  have : Fact (Nat.Prime ℓ) := ⟨hℓ⟩
  have hz : ((X ^ 2 + 1 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff (X ^ 2 + 1) ℓ).mpr hdvd
  have hiff := (ZMod.exists_sq_eq_neg_one_iff (p := ℓ)).mp ⟨(X : ZMod ℓ), by
    push_cast at hz
    linear_combination -hz⟩
  exact hiff h3

private lemma nat_eq_one_of_odd_only_two (D : ℕ) (hodd : D % 2 = 1)
    (honly : ∀ ℓ, Nat.Prime ℓ → ℓ ∣ D → ℓ = 2) : D = 1 := by
  by_contra hne1
  have hp : Nat.Prime D.minFac := Nat.minFac_prime hne1
  have hdvd : D.minFac ∣ D := Nat.minFac_dvd D
  have h2 : D.minFac = 2 := honly D.minFac hp hdvd
  rw [h2] at hdvd
  omega

private lemma nat_eq_two_of_mod4_only_two (D : ℕ) (hmod4 : D % 4 = 2)
    (honly : ∀ ℓ, Nat.Prime ℓ → ℓ ∣ D → ℓ = 2) : D = 2 := by
  have h2dvd : 2 ∣ D := by omega
  obtain ⟨k, hk⟩ := h2dvd
  have hkodd : k % 2 = 1 := by omega
  have hk1 : k = 1 := nat_eq_one_of_odd_only_two k hkodd fun ℓ hℓ hℓk =>
    honly ℓ hℓ (dvd_trans hℓk ⟨2, by rw [hk, mul_comm]⟩)
  omega

/-! ### 1. Same-Prefix Equal-Digits Impossibility Theorem (`23r` + `23y` repair) -/

set_option maxHeartbeats 800000 in
theorem same_prefix_equal_digits_impossible
    (a b a₃ b₃ : ℕ)
    (hsol : IsSolution a a a₃ b b b₃)
    (heq : numDigits a = numDigits b) : False := by
  rcases hsol with ⟨ha, -, ha₃, hb, -, hb₃, hcop, -, hcop₃, hrat⟩
  set e := numDigits a
  set n₃ := numDigits a₃
  set m₃ := numDigits b₃
  set F : ℕ := 10 ^ e + 1
  have he_pos : 1 ≤ e := one_le_numDigits ha
  have ha₃_hi : a₃ < 10 ^ n₃ := lt_ten_pow_numDigits a₃
  have hb₃_hi : b₃ < 10 ^ m₃ := lt_ten_pow_numDigits b₃
  have hF_ge : 11 ≤ F := by
    have : 10 ^ 1 ≤ 10 ^ e := Nat.pow_le_pow_right (by norm_num) he_pos
    omega
  have hA_eq : concat3 a a a₃ = a * F * 10 ^ n₃ + a₃ := by
    rw [concat3_eq]
    change a * 10 ^ (e + n₃) + a * 10 ^ n₃ + a₃ = a * (10 ^ e + 1) * 10 ^ n₃ + a₃
    rw [pow_add]; ring
  have hB_eq : concat3 b b b₃ = b * F * 10 ^ m₃ + b₃ := by
    rw [concat3_eq]
    have hmb : numDigits b = e := heq.symm
    change b * 10 ^ (numDigits b + m₃) + b * 10 ^ m₃ + b₃ = b * (10 ^ e + 1) * 10 ^ m₃ + b₃
    rw [hmb, pow_add]; ring
  have hA_pos : 0 < concat3 a a a₃ := by rw [hA_eq]; positivity
  have hB_pos : 0 < concat3 b b b₃ := by rw [hB_eq]; positivity
  set x : ℚ := (a : ℚ) / b
  set X : ℚ := (a₃ : ℚ) / b₃
  set Y : ℚ := (concat3 a a a₃ : ℚ) / concat3 b b b₃
  have hx_pos : 0 < x := by positivity
  have hX_pos : 0 < X := by positivity
  have hY_pos : 0 < Y := by positivity
  have hYsq : Y ^ 2 = 2 * x ^ 2 + X ^ 2 := by
    have h1 : Y ^ 2 = x ^ 2 + x ^ 2 + X ^ 2 := hrat.symm
    linarith
  -- Case 1: n₃ ≤ m₃ (d ≤ 0)
  by_cases hle : n₃ ≤ m₃
  · have hpow_le : (10 : ℚ) ^ n₃ ≤ (10 : ℚ) ^ m₃ := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hle
    have ha₃_lt_m : (a₃ : ℚ) < (a : ℚ) * (10 : ℚ) ^ m₃ := by
      have h1 : (a₃ : ℚ) < (10 : ℚ) ^ n₃ := by exact_mod_cast ha₃_hi
      have h2 : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
      nlinarith
    have hA_lt : (concat3 a a a₃ : ℚ) < (a : ℚ) * ((F : ℚ) + 1) * (10 : ℚ) ^ m₃ := by
      rw [hA_eq]; push_cast
      have h1 : (a : ℚ) * (F : ℚ) * (10 : ℚ) ^ n₃ ≤ (a : ℚ) * (F : ℚ) * (10 : ℚ) ^ m₃ := by
        have : 0 ≤ (a : ℚ) * (F : ℚ) := by positivity
        nlinarith
      linarith
    have hB_gt : (b : ℚ) * (F : ℚ) * (10 : ℚ) ^ m₃ < (concat3 b b b₃ : ℚ) := by
      rw [hB_eq]; push_cast
      have : (0 : ℚ) < (b₃ : ℚ) := by exact_mod_cast hb₃
      linarith
    have hY_lt : Y < x * ((F : ℚ) + 1) / (F : ℚ) := by
      have hB_qpos : (0 : ℚ) < concat3 b b b₃ := by exact_mod_cast hB_pos
      have hb_qpos : (0 : ℚ) < b := by exact_mod_cast hb
      have hF_qpos : (0 : ℚ) < F := by exact_mod_cast (by omega : 0 < F)
      have hm_qpos : (0 : ℚ) < (10 : ℚ) ^ m₃ := by positivity
      change (concat3 a a a₃ : ℚ) / concat3 b b b₃ < ((a : ℚ) / b) * ((F : ℚ) + 1) / F
      rw [div_lt_iff₀ hB_qpos]
      have hmul : (concat3 a a a₃ : ℚ) * ((b : ℚ) * F) <
          (a : ℚ) * ((F : ℚ) + 1) * (concat3 b b b₃ : ℚ) := by
        have hstep1 : (concat3 a a a₃ : ℚ) * ((b : ℚ) * F * (10 : ℚ) ^ m₃) <
            ((a : ℚ) * ((F : ℚ) + 1) * (10 : ℚ) ^ m₃) * (concat3 b b b₃ : ℚ) := by
          nlinarith
        nlinarith
      have hbF : (0 : ℚ) < (b : ℚ) * F := by positivity
      have : ((a : ℚ) / b) * ((F : ℚ) + 1) / F * (concat3 b b b₃ : ℚ) =
          (a : ℚ) * ((F : ℚ) + 1) * (concat3 b b b₃ : ℚ) / ((b : ℚ) * F) := by
        field_simp
      rw [this, lt_div_iff₀ hbF]
      exact hmul
    have hratio : ((F : ℚ) + 1) / (F : ℚ) ≤ 12 / 11 := by
      have hF_q : (11 : ℚ) ≤ (F : ℚ) := by exact_mod_cast hF_ge
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hY_lt2 : Y < x * (12 / 11) := by
      have : x * ((F : ℚ) + 1) / (F : ℚ) = x * (((F : ℚ) + 1) / (F : ℚ)) := by ring
      rw [this] at hY_lt
      nlinarith
    have hYsq_lt : Y ^ 2 < (144 / 121 : ℚ) * x ^ 2 := by
      have : Y ^ 2 < (x * (12 / 11)) ^ 2 := by nlinarith
      linarith
    have hYsq_gt : 2 * x ^ 2 < Y ^ 2 := by nlinarith
    nlinarith
  -- Case 2: m₃ < n₃ (d ≥ 1)
  · push Not at hle
    set d : ℕ := n₃ - m₃
    have hd_pos : 1 ≤ d := by omega
    have hn₃_eq : n₃ = m₃ + d := by omega
    have hX_lt_Y : X < Y := by nlinarith
    set ρ : ℚ := (Y - X) / x
    have hρ_pos : 0 < ρ := div_pos (by linarith) hx_pos
    have hY_sub_X : Y - X = x * ρ := by
      dsimp [ρ]; field_simp
    have hX_ρ : X = x * (1 / ρ - ρ / 2) := by
      have h1 : (X + x * ρ) ^ 2 = 2 * x ^ 2 + X ^ 2 := by
        have : X + x * ρ = Y := by linarith
        rw [this]; exact hYsq
      have h2 : 2 * x * ρ * X = 2 * x ^ 2 - x ^ 2 * ρ ^ 2 := by linarith
      have hxρ : x * ρ ≠ 0 := by positivity
      field_simp
      nlinarith
    have hY_ρ : Y = x * (1 / ρ + ρ / 2) := by
      rw [show Y = X + x * ρ by linarith, hX_ρ]; ring
    obtain ⟨p, q, hp_pos, hq_pos, hcop_pq, hρ_eq⟩ :
        ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ Nat.Coprime p q ∧ ρ = (p : ℚ) / q := by
      refine ⟨ρ.num.natAbs, ρ.den, ?_, ρ.pos, ρ.reduced, ?_⟩
      · have hnum : 0 < ρ.num := Rat.num_pos.mpr hρ_pos
        omega
      · have hnum : 0 < ρ.num := Rat.num_pos.mpr hρ_pos
        have hp_int : (ρ.num.natAbs : ℤ) = ρ.num := Int.natAbs_of_nonneg (le_of_lt hnum)
        have hp_q : ((ρ.num.natAbs : ℕ) : ℚ) = (ρ.num : ℚ) := by rw [← Int.cast_natCast, hp_int]
        rw [hp_q, Rat.num_div_den]
    set Dd : ℤ := 2 * (10 : ℤ) ^ d * p * q - (p : ℤ) ^ 2 - 2 * (q : ℤ) ^ 2
    set E : ℤ := 2 * (q : ℤ) ^ 2 - (p : ℤ) ^ 2
    -- Derive cleared-denominator integer identities (1) and (2)
    have h1_int : 2 * (p : ℤ) ^ 2 * (b₃ : ℤ) = (10 : ℤ) ^ m₃ * (b : ℤ) * (F : ℤ) * Dd := by
      have hAB : (concat3 a a a₃ : ℚ) = Y * (concat3 b b b₃ : ℚ) := by
        dsimp [Y]; field_simp
      rw [hA_eq, hB_eq, hn₃_eq, pow_add] at hAB
      push_cast at hAB
      have ha₃_eq : (a₃ : ℚ) = X * (b₃ : ℚ) := by dsimp [X]; field_simp
      rw [ha₃_eq, hX_ρ, hY_ρ, hρ_eq] at hAB
      dsimp [x] at hAB
      have hq_id : ((2 * (p : ℤ) ^ 2 * (b₃ : ℤ) : ℤ) : ℚ) =
          (((10 : ℤ) ^ m₃ * (b : ℤ) * (F : ℤ) * Dd : ℤ) : ℚ) := by
        dsimp [Dd]
        push_cast
        field_simp at hAB
        linear_combination -hAB
      exact Int.cast_injective hq_id
    have h2_int : 4 * (p : ℤ) ^ 3 * (q : ℤ) * (a₃ : ℤ) =
        (10 : ℤ) ^ m₃ * (a : ℤ) * (F : ℤ) * Dd * E := by
      have ha₃_eq : (a₃ : ℚ) = X * (b₃ : ℚ) := by dsimp [X]; field_simp
      rw [hX_ρ, hρ_eq] at ha₃_eq
      dsimp [x] at ha₃_eq
      have ha₃_z : 2 * (b : ℤ) * (p : ℤ) * (q : ℤ) * (a₃ : ℤ) = (a : ℤ) * E * (b₃ : ℤ) := by
        have hq_rel : ((2 * (b : ℤ) * (p : ℤ) * (q : ℤ) * (a₃ : ℤ) : ℤ) : ℚ) =
            (((a : ℤ) * E * (b₃ : ℤ) : ℤ) : ℚ) := by
          dsimp [E]
          push_cast
          field_simp at ha₃_eq
          ring_nf at ha₃_eq ⊢
          linarith
        exact Int.cast_injective hq_rel
      have hmul : (b : ℤ) * (4 * (p : ℤ) ^ 3 * (q : ℤ) * (a₃ : ℤ)) =
          (b : ℤ) * ((10 : ℤ) ^ m₃ * (a : ℤ) * (F : ℤ) * Dd * E) := by
        linear_combination 2 * (p : ℤ) ^ 2 * ha₃_z + (a : ℤ) * E * h1_int
      have hb_ne : (b : ℤ) ≠ 0 := by omega
      exact mul_left_cancel₀ hb_ne hmul
    have hDd_pos : 0 < Dd := by
      have hprod : (0 : ℤ) < ((10 : ℤ) ^ m₃ * (b : ℤ) * (F : ℤ)) * Dd := by
        rw [← h1_int]; positivity
      have hfac : (0 : ℤ) ≤ (10 : ℤ) ^ m₃ * (b : ℤ) * (F : ℤ) := by positivity
      exact pos_of_mul_pos_right hprod hfac
    have hE_pos : 0 < E := by
      have hprod : (0 : ℤ) < ((10 : ℤ) ^ m₃ * (a : ℤ) * (F : ℤ) * Dd) * E := by
        rw [← h2_int]; positivity
      have hfac : (0 : ℤ) ≤ (10 : ℤ) ^ m₃ * (a : ℤ) * (F : ℤ) * Dd :=
        mul_nonneg (by positivity) (le_of_lt hDd_pos)
      exact pos_of_mul_pos_right hprod hfac
    obtain ⟨D, hD_cast⟩ : ∃ D : ℕ, (D : ℤ) = Dd := ⟨Dd.toNat, Int.toNat_of_nonneg (le_of_lt hDd_pos)⟩
    obtain ⟨En, hE_cast⟩ : ∃ En : ℕ, (En : ℤ) = E := ⟨E.toNat, Int.toNat_of_nonneg (le_of_lt hE_pos)⟩
    have hD_pos : 0 < D := (Nat.cast_pos (α := ℤ)).mp (hD_cast.symm ▸ hDd_pos)
    have h1_nat : 2 * p ^ 2 * b₃ = 10 ^ m₃ * b * F * D := by
      apply Nat.cast_injective (R := ℤ)
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hD_cast]
      exact h1_int
    have h2_nat : 4 * p ^ 3 * q * a₃ = 10 ^ m₃ * a * F * D * En := by
      apply Nat.cast_injective (R := ℤ)
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hD_cast, hE_cast]
      exact h2_int
    -- Lemma D: any prime dividing D must be 2 or 5
    have hD_smooth : ∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ D → ℓ = 2 ∨ ℓ = 5 := by
      intro ℓ hℓ hℓD
      by_contra hne
      push Not at hne
      rcases hne with ⟨hne2, hne5⟩
      have hℓDd : (ℓ : ℤ) ∣ Dd := by rw [← hD_cast]; exact_mod_cast hℓD
      have hℓp : ¬(ℓ ∣ p) := by
        intro hp_dvd
        have hp_int_dvd : (ℓ : ℤ) ∣ (p : ℤ) := by exact_mod_cast hp_dvd
        have h2q2 : (ℓ : ℤ) ∣ 2 * (q : ℤ) ^ 2 := by
          have : (2 : ℤ) * (q : ℤ) ^ 2 = (p : ℤ) * (2 * (10 : ℤ) ^ d * q - p) - Dd := by
            dsimp [Dd]; ring
          rw [this]
          exact dvd_sub (dvd_mul_of_dvd_left hp_int_dvd _) hℓDd
        have h2q2_n : ℓ ∣ 2 * q ^ 2 := by exact_mod_cast h2q2
        rcases hℓ.dvd_mul.mp h2q2_n with h2 | hq2
        · exact hne2 ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hℓ.ne_one)
        · exact hℓ.not_dvd_one (hcop_pq.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd (hℓ.dvd_of_dvd_pow hq2))
      have hℓq : ¬(ℓ ∣ q) := by
        intro hq_dvd
        have hq_int_dvd : (ℓ : ℤ) ∣ (q : ℤ) := by exact_mod_cast hq_dvd
        have hp2 : (ℓ : ℤ) ∣ (p : ℤ) ^ 2 := by
          have : (p : ℤ) ^ 2 = (q : ℤ) * (2 * (10 : ℤ) ^ d * p - 2 * q) - Dd := by
            dsimp [Dd]; ring
          rw [this]
          exact dvd_sub (dvd_mul_of_dvd_left hq_int_dvd _) hℓDd
        have hp2_n : ℓ ∣ p ^ 2 := by exact_mod_cast hp2
        exact hℓp (hℓ.dvd_of_dvd_pow hp2_n)
      have hℓb₃ : ℓ ∣ b₃ := by
        have h1 : ℓ ∣ 2 * p ^ 2 * b₃ := by rw [h1_nat]; exact dvd_mul_of_dvd_right hℓD _
        rcases hℓ.dvd_mul.mp h1 with h2p2 | hb3
        · rcases hℓ.dvd_mul.mp h2p2 with h2 | hp2
          · exact absurd ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hℓ.ne_one) hne2
          · exact absurd (hℓ.dvd_of_dvd_pow hp2) hℓp
        · exact hb3
      have hℓa₃ : ℓ ∣ a₃ := by
        have h2 : ℓ ∣ 4 * p ^ 3 * q * a₃ := by
          rw [h2_nat]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hℓD _) _
        rcases hℓ.dvd_mul.mp h2 with h4p3q | ha3
        · rcases hℓ.dvd_mul.mp h4p3q with h4p3 | hq
          · rcases hℓ.dvd_mul.mp h4p3 with h4 | hp3
            · have : ℓ ∣ 2 ^ 2 := h4
              exact absurd ((Nat.dvd_prime Nat.prime_two).mp (hℓ.dvd_of_dvd_pow this) |>.resolve_left hℓ.ne_one) hne2
            · exact absurd (hℓ.dvd_of_dvd_pow hp3) hℓp
          · exact absurd hq hℓq
        · exact ha3
      exact hℓ.not_dvd_one (hcop₃.gcd_eq_one ▸ Nat.dvd_gcd hℓa₃ hℓb₃)
    -- v₅(D) = 0
    have hD_not5 : ¬(5 ∣ D) := by
      intro h5D
      have h5Dd : (5 : ℤ) ∣ Dd := by rw [← hD_cast]; exact_mod_cast h5D
      have h5ten : (5 : ℤ) ∣ (10 : ℤ) ^ d := by
        obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        rw [hd', pow_succ]; exact dvd_mul_of_dvd_right (by norm_num) _
      have h5sum : (5 : ℤ) ∣ (p : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 := by
        have : (p : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 = 2 * (10 : ℤ) ^ d * p * q - Dd := by
          dsimp [Dd]; ring
        rw [this]
        exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h5ten _) _) _) h5Dd
      have h5sum_n : 5 ∣ p ^ 2 + 2 * q ^ 2 := by exact_mod_cast h5sum
      have hp5 : p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
      have hq5 : q % 5 = 0 ∨ q % 5 = 1 ∨ q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4 := by omega
      have hmod0 : (p ^ 2 + 2 * q ^ 2) % 5 = 0 := Nat.mod_eq_zero_of_dvd h5sum_n
      have hboth : p % 5 = 0 ∧ q % 5 = 0 := by
        rcases hp5 with hp5 | hp5 | hp5 | hp5 | hp5 <;>
        rcases hq5 with hq5 | hq5 | hq5 | hq5 | hq5 <;>
        simp [pow_two, Nat.add_mod, Nat.mul_mod, hp5, hq5] at hmod0 ⊢
      have h5p : 5 ∣ p := Nat.dvd_of_mod_eq_zero hboth.1
      have h5q : 5 ∣ q := Nat.dvd_of_mod_eq_zero hboth.2
      exact (by norm_num : ¬(5 ∣ 1)) (hcop_pq.gcd_eq_one ▸ Nat.dvd_gcd h5p h5q)
    have hD_only2 : ∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ D → ℓ = 2 := by
      intro ℓ hℓ hℓD
      rcases hD_smooth ℓ hℓ hℓD with rfl | rfl
      · rfl
      · exact absurd hℓD hD_not5
    -- Split on parity of p
    by_cases hp_odd : p % 2 = 1
    · -- Case 2a: p odd ⇒ D = 1
      have hD_odd : D % 2 = 1 := by
        have h1 : Dd % 2 = 1 := by
          have hpz : (p : ℤ) % 2 = 1 := by omega
          have hpsq : (p : ℤ) ^ 2 % 2 = 1 := by
            rw [pow_two, Int.mul_emod, hpz]; norm_num
          have hDd_eq : Dd = 2 * ((10 : ℤ) ^ d * (p : ℤ) * (q : ℤ) - (q : ℤ) ^ 2) - (p : ℤ) ^ 2 := by
            dsimp [Dd]; ring
          omega
        omega
      have hD1 : D = 1 := nat_eq_one_of_odd_only_two D hD_odd hD_only2
      -- 5 ∤ p since D = 1
      have hp_not5 : ¬(5 ∣ p) := by
        intro h5p
        have h5ten : (5 : ℤ) ∣ (10 : ℤ) ^ d := by
          obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
          rw [hd', pow_succ]; exact dvd_mul_of_dvd_right (by norm_num) _
        have hDd1 : Dd = 1 := by omega
        have h5p_z : (5 : ℤ) ∣ (p : ℤ) := by exact_mod_cast h5p
        have hq_not5 : ¬(5 ∣ q) := fun h5q =>
          (by norm_num : ¬(5 ∣ 1)) (hcop_pq.gcd_eq_one ▸ Nat.dvd_gcd h5p h5q)
        have h1 : (5 : ℤ) ∣ (1 + 2 * (q : ℤ) ^ 2) := by
          have : 1 + 2 * (q : ℤ) ^ 2 = 2 * (10 : ℤ) ^ d * p * q - (p : ℤ) ^ 2 := by
            dsimp [Dd] at hDd1; linarith
          rw [this]
          exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h5ten _) _) _)
            (dvd_pow h5p_z (by norm_num))
        have h1n : (1 + 2 * q ^ 2) % 5 = 0 := Nat.mod_eq_zero_of_dvd (by exact_mod_cast h1)
        have hq5 : q % 5 = 1 ∨ q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4 := by omega
        rcases hq5 with hq5 | hq5 | hq5 | hq5 <;>
          simp [pow_two, Nat.add_mod, Nat.mul_mod, hq5] at h1n
      have hcop_p10 : Nat.Coprime p 10 := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        let r := (Nat.gcd p 10).minFac
        have hr_p : Nat.Prime r := Nat.minFac_prime hne
        have hr_gcd : r ∣ Nat.gcd p 10 := Nat.minFac_dvd _
        have hr_10 : r ∣ 10 := dvd_trans hr_gcd (Nat.gcd_dvd_right p 10)
        have hr_p_dvd : r ∣ p := dvd_trans hr_gcd (Nat.gcd_dvd_left p 10)
        have hr25 : r = 2 ∨ r = 5 := by
          have hr_le : r ≤ 10 := Nat.le_of_dvd (by norm_num) hr_10
          have hr_ge : 2 ≤ r := hr_p.two_le
          interval_cases r <;> first | (left; rfl) | (right; rfl) | contradiction
        rcases hr25 with hr2 | hr5
        · rw [hr2] at hr_p_dvd; omega
        · rw [hr5] at hr_p_dvd; exact hp_not5 hr_p_dvd
      have hcop_pE : Nat.Coprime p En := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        let r := (Nat.gcd p En).minFac
        have hr_p : Nat.Prime r := Nat.minFac_prime hne
        have hr_gcd : r ∣ Nat.gcd p En := Nat.minFac_dvd _
        have hr_p_dvd : r ∣ p := dvd_trans hr_gcd (Nat.gcd_dvd_left p En)
        have hr_E_dvd : r ∣ En := dvd_trans hr_gcd (Nat.gcd_dvd_right p En)
        have hr_ne2 : r ≠ 2 := by intro h2; rw [h2] at hr_p_dvd; omega
        have hr_2q2 : (r : ℤ) ∣ 2 * (q : ℤ) ^ 2 := by
          have : 2 * (q : ℤ) ^ 2 = (En : ℤ) + (p : ℤ) ^ 2 := by rw [hE_cast]; dsimp [E]; ring
          rw [this]
          exact dvd_add (by exact_mod_cast hr_E_dvd) (dvd_pow (by exact_mod_cast hr_p_dvd) (by norm_num))
        have hr_2q2_n : r ∣ 2 * q ^ 2 := by exact_mod_cast hr_2q2
        rcases hr_p.dvd_mul.mp hr_2q2_n with h2 | hq2
        · exact hr_ne2 ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hr_p.ne_one)
        · exact hr_p.not_dvd_one (hcop_pq.gcd_eq_one ▸ Nat.dvd_gcd hr_p_dvd (hr_p.dvd_of_dvd_pow hq2))
      have hp2_bF : p ^ 2 ∣ b * F := by
        have h1 : p ^ 2 ∣ 10 ^ m₃ * (b * F) := by
          rw [show 10 ^ m₃ * (b * F) = 2 * p ^ 2 * b₃ by rw [h1_nat, hD1]; ring]
          exact ⟨2 * b₃, by ring⟩
        exact ((hcop_p10.pow_left 2).pow_right m₃).dvd_of_dvd_mul_left h1
      have hp2_aF : p ^ 2 ∣ a * F := by
        have h2 : p ^ 2 ∣ (10 ^ m₃ * En) * (a * F) := by
          rw [show (10 ^ m₃ * En) * (a * F) = 4 * p ^ 3 * q * a₃ by rw [h2_nat, hD1]; ring]
          exact ⟨4 * p * q * a₃, by ring⟩
        have hcop_left : Nat.Coprime (p ^ 2) (10 ^ m₃ * En) :=
          ((hcop_p10.pow_left 2).pow_right m₃).mul_right (hcop_pE.pow_left 2)
        exact hcop_left.dvd_of_dvd_mul_left h2
      have hp2_F : p ^ 2 ∣ F := by
        have hgcd : p ^ 2 ∣ Nat.gcd (a * F) (b * F) := Nat.dvd_gcd hp2_aF hp2_bF
        rwa [Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul] at hgcd
      obtain ⟨k, hk⟩ := hp2_F
      have hbk : 2 * b₃ = 10 ^ m₃ * b * k := by
        have h1 : p ^ 2 * (2 * b₃) = p ^ 2 * (10 ^ m₃ * b * k) := by
          calc p ^ 2 * (2 * b₃) = 2 * p ^ 2 * b₃ := by ring
            _ = 10 ^ m₃ * b * F * D := h1_nat
            _ = p ^ 2 * (10 ^ m₃ * b * k) := by rw [hD1, hk]; ring
        exact mul_left_cancel₀ (by positivity) h1
      have hbk_lt : b * k < 2 := by
        by_contra hge
        have h2le : 2 ≤ b * k := by omega
        have h10 : 2 * 10 ^ m₃ ≤ 10 ^ m₃ * (b * k) := by
          calc 2 * 10 ^ m₃ = 10 ^ m₃ * 2 := by ring
            _ ≤ 10 ^ m₃ * (b * k) := Nat.mul_le_mul_left _ h2le
        have hmul : 10 ^ m₃ * (b * k) = 2 * b₃ := by rw [← mul_assoc, ← hbk]
        omega
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk_eq : k = 0 := by omega
        rw [hk_eq, mul_zero] at hk
        omega
      have hbk_eq1 : b * k = 1 := by
        have hpos : 0 < b * k := Nat.mul_pos hb hk_pos
        omega
      have hk1 : k = 1 := by
        have hle : k ≤ b * k := Nat.le_mul_of_pos_left k hb
        omega
      have hF_sq : 10 ^ e + 1 = p ^ 2 := by
        change F = p ^ 2; rw [hk, hk1, mul_one]
      exact ten_pow_add_one_not_sq e p hF_sq
    · -- Case 2b: p even ⇒ D = 2 ⇒ X² + 1 = 2Nw² contradiction (`23y` repair)
      have hp_even : 2 ∣ p := by omega
      obtain ⟨w, hw⟩ := hp_even
      have hq_odd : q % 2 = 1 := by
        by_contra hq_ev
        have h2q : 2 ∣ q := by omega
        exact (by norm_num : ¬(2 ∣ 1)) (hcop_pq.gcd_eq_one ▸ Nat.dvd_gcd ⟨w, hw⟩ h2q)
      have hD_mod4 : D % 4 = 2 := by
        have h2ten : (2 : ℤ) ∣ (10 : ℤ) ^ d := by
          obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
          rw [hd', pow_succ]; exact dvd_mul_of_dvd_right (by norm_num) _
        obtain ⟨t, ht⟩ := h2ten
        have hDd_eq : Dd = 4 * (2 * t * (w : ℤ) * (q : ℤ) - (w : ℤ) ^ 2) - 2 * (q : ℤ) ^ 2 := by
          dsimp [Dd]; rw [ht, hw]; push_cast; ring
        have hqsq : (q : ℤ) ^ 2 % 2 = 1 := by
          have : (q : ℤ) % 2 = 1 := by omega
          rw [pow_two, Int.mul_emod, this]; norm_num
        omega
      have hD2 : D = 2 := nat_eq_two_of_mod4_only_two D hD_mod4 hD_only2
      have hDd2 : Dd = 2 := by omega
      set N : ℕ := 5 * 10 ^ (2 * d - 1) - 1
      have hN_eq : 2 * (N : ℤ) = (10 : ℤ) ^ (2 * d) - 2 := by
        have h1 : 1 ≤ 5 * 10 ^ (2 * d - 1) := Nat.succ_le_of_lt (by positivity)
        have hpow : 10 ^ (2 * d) = 2 * (5 * 10 ^ (2 * d - 1)) := by
          have : 2 * d = (2 * d - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          ring
        dsimp [N]
        rw [Nat.cast_sub h1]
        push_cast
        have hpow_z : (10 : ℤ) ^ (2 * d) = 2 * (5 * (10 : ℤ) ^ (2 * d - 1)) := by exact_mod_cast hpow
        linarith
      have hX_int : ((q : ℤ) - (10 : ℤ) ^ d * (w : ℤ)) ^ 2 + 1 = 2 * (N : ℤ) * (w : ℤ) ^ 2 := by
        have hDd_w : 4 * (10 : ℤ) ^ d * (w : ℤ) * (q : ℤ) - 4 * (w : ℤ) ^ 2 - 2 * (q : ℤ) ^ 2 = 2 := by
          dsimp [Dd] at hDd2; rw [hw] at hDd2; push_cast at hDd2; linarith
        have h10 : ((10 : ℤ) ^ d) ^ 2 = (10 : ℤ) ^ (2 * d) := by rw [← pow_mul, mul_comm]
        have h2x : 2 * (((q : ℤ) - (10 : ℤ) ^ d * (w : ℤ)) ^ 2 + 1) =
            2 * (2 * (N : ℤ) * (w : ℤ) ^ 2) := by
          linear_combination -hDd_w + 2 * (w : ℤ) ^ 2 * h10 - 2 * (w : ℤ) ^ 2 * hN_eq
        omega
      set Xn : ℕ := ((q : ℤ) - (10 : ℤ) ^ d * (w : ℤ)).natAbs
      have hX_nat : Xn ^ 2 + 1 = 2 * N * w ^ 2 := by
        apply Nat.cast_injective (R := ℤ)
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
        have hsq : ((Xn : ℤ) ^ 2) = ((q : ℤ) - (10 : ℤ) ^ d * (w : ℤ)) ^ 2 := by
          dsimp [Xn]; exact Int.natAbs_sq _
        rw [hsq]; exact hX_int
      have hN_prime3 : ∃ ℓ : ℕ, Nat.Prime ℓ ∧ ℓ ∣ N ∧ ℓ % 4 = 3 := by
        by_cases hd1 : d = 1
        · have hN49 : N = 49 := by dsimp [N]; rw [hd1]; norm_num
          exact ⟨7, by decide, by rw [hN49]; norm_num, by norm_num⟩
        · have h2d : 2 ≤ 2 * d - 1 := by omega
          have h4dvd : 4 ∣ 10 ^ (2 * d - 1) := by
            obtain ⟨k, hk⟩ : ∃ k, 2 * d - 1 = k + 2 := ⟨2 * d - 3, by omega⟩
            rw [hk, pow_add]
            exact dvd_mul_of_dvd_right (by norm_num) _
          have hN_mod4 : N % 4 = 3 := by
            have h1 : 1 ≤ 5 * 10 ^ (2 * d - 1) := Nat.succ_le_of_lt (by positivity)
            have h4mul : 4 ∣ 5 * 10 ^ (2 * d - 1) := dvd_mul_of_dvd_right h4dvd 5
            omega
          exact exists_prime_dvd_mod_four_eq_three N hN_mod4
      obtain ⟨ℓ, hℓ, hℓN, hℓ3⟩ := hN_prime3
      have hℓ_dvd : ℓ ∣ Xn ^ 2 + 1 := by
        rw [hX_nat]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hℓN 2) (w ^ 2)
      exact no_sq_add_one_dvd_prime_three_mod_four ℓ Xn hℓ hℓ3 hℓ_dvd

def concat3Base (k x₁ x₂ x₃ e₂ e₃ : ℕ) : ℕ :=
  x₁ * k ^ (e₂ + e₃) + x₂ * k ^ e₃ + x₃

end MuseSparkAudit

/-!
## Proportional Prefix Extension (`12_proportional_prefix_d_ne_e.md`)

Formal Lean 4.36.0 verification of Theorems P1–P3:
1. `proportional_prefix_b_dvd_b3_base` & `proportional_prefix_b_dvd_b3` (Theorem P1)
2. `proportional_prefix_d_lt_e_false_base` & `proportional_prefix_d_lt_e_false` (Theorem P2)
3. `proportional_prefix_d_eq_e_add_one_and_s3_nonneg` (Theorem P3(1))
4. `proportional_prefix_padic_and_odd_k_mod4` & `proportional_prefix_sharp_k_bounds` (Theorem P3(3)–(4))
5. `proportional_prefix_even_e_false` (Theorem P3(2))
6. `p19_prime` & `proportional_prefix_e_le_20_false` (Theorem P4)

Zero `sorry`, zero `admit`, zero `native_decide`, standard Lean axioms only.
-/

namespace ConcatConjecture

/-! ### Private Arithmetic Helpers for Proportional Prefix -/

private lemma pp_oddPart_odd {n : ℕ} (hn : n ≠ 0) : (n / 2 ^ n.factorization 2) % 2 = 1 := by
  have hdv : 2 ^ n.factorization 2 ∣ n := Nat.ordProj_dvd n 2
  have hndv : ¬ 2 ^ (n.factorization 2 + 1) ∣ n := by
    intro h
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp h
    omega
  by_contra h
  have h2 : 2 ∣ n / 2 ^ n.factorization 2 := by omega
  rcases h2 with ⟨q, hq⟩
  apply hndv
  refine ⟨q, ?_⟩
  have hmul : 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) = n := Nat.mul_div_cancel' hdv
  rw [pow_succ, mul_assoc, ← hq, hmul]

private lemma concat2_eq (x y : ℕ) : concat2 x y = x * 10 ^ numDigits y + y := rfl

private lemma ten_pow_pred_le_of_pos : ∀ {n : ℕ}, 0 < n → 10 ^ (numDigits n - 1) ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h10 : n < 10
    · have h1 : numDigits n = 1 := by
        unfold numDigits; rw [Nat.digits_of_lt 10 n (Nat.ne_of_gt hn) h10]; rfl
      rw [h1]; omega
    · have hdiv_pos : 0 < n / 10 := by omega
      have hdiv_lt : n / 10 < n := Nat.div_lt_self hn (by decide)
      have hlen : numDigits n = numDigits (n / 10) + 1 := by
        unfold numDigits; rw [Nat.digits_def' (by decide) hn]; simp
      have hih := ih (n / 10) hdiv_lt hdiv_pos
      have h1 : 1 ≤ numDigits (n / 10) := one_le_numDigits hdiv_pos
      rw [hlen, Nat.add_sub_cancel]
      have hp : 10 ^ numDigits (n / 10) = 10 * 10 ^ (numDigits (n / 10) - 1) := by
        conv_lhs => rw [show numDigits (n / 10) = (numDigits (n / 10) - 1) + 1 by omega, pow_succ, mul_comm]
      rw [hp]; omega

private lemma pp_fact_ten_pow_two (k : ℕ) : (10 ^ k).factorization 2 = k := by
  rw [show (10 : ℕ) = 2 * 5 by decide, mul_pow,
    Nat.factorization_mul (by positivity) (by positivity)]
  simp [Nat.Prime.factorization_pow Nat.prime_two,
    Nat.Prime.factorization_pow (by decide : Nat.Prime 5)]

private lemma pp_fact_ten_pow_five (k : ℕ) : (10 ^ k).factorization 5 = k := by
  rw [show (10 : ℕ) = 2 * 5 by decide, mul_pow,
    Nat.factorization_mul (by positivity) (by positivity)]
  simp [Nat.Prime.factorization_pow Nat.prime_two,
    Nat.Prime.factorization_pow (by decide : Nat.Prime 5)]

private lemma pp_fact_add_of_lt {p x y : ℕ} (hp : p.Prime) (hx : x ≠ 0)
    (hlt : x.factorization p < y.factorization p) :
    (x + y).factorization p = x.factorization p := by
  by_cases hy : y = 0
  · subst hy; simp at hlt
  · have hxy : x + y ≠ 0 := by omega
    have hge : x.factorization p ≤ (x + y).factorization p := by
      apply (hp.pow_dvd_iff_le_factorization hxy).mp
      exact dvd_add (Nat.ordProj_dvd x p)
        (dvd_trans (Nat.pow_dvd_pow p (le_of_lt hlt)) (Nat.ordProj_dvd y p))
    have hle : (x + y).factorization p ≤ x.factorization p := by
      by_contra hgt
      have h1 : p ^ (x.factorization p + 1) ∣ x + y :=
        (hp.pow_dvd_iff_le_factorization hxy).mpr (by omega)
      have h2 : p ^ (x.factorization p + 1) ∣ y :=
        (hp.pow_dvd_iff_le_factorization hy).mpr (by omega)
      have h3 : p ^ (x.factorization p + 1) ∣ x := (Nat.dvd_add_left h2).mp h1
      have := (hp.pow_dvd_iff_le_factorization hx).mp h3
      omega
    omega

private lemma pp_five_pow_mod4 (k : ℕ) : 5 ^ k % 4 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma pp_ten_pow_add_one_mod4 {e : ℕ} (he : 2 ≤ e) : (10 ^ e + 1) % 4 = 1 := by
  obtain ⟨r, hr⟩ : ∃ r, e = r + 2 := ⟨e - 2, by omega⟩
  rw [hr, pow_add]
  have : 10 ^ 2 = 4 * 25 := by decide
  rw [this]; omega

private lemma pp_exists_prime_mod4_eq3 :
    ∀ n : ℕ, n % 4 = 3 → ∃ ℓ : ℕ, Nat.Prime ℓ ∧ ℓ ∣ n ∧ ℓ % 4 = 3 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hmod
    by_cases hp : Nat.Prime n
    · exact ⟨n, hp, dvd_refl n, hmod⟩
    · have hne1 : n ≠ 1 := by omega
      let q := n.minFac
      have hq_prime : Nat.Prime q := Nat.minFac_prime hne1
      have hq_dvd : q ∣ n := Nat.minFac_dvd n
      have hq_odd : q % 2 = 1 := by
        by_contra hev
        have : 2 ∣ n := dvd_trans (by omega : 2 ∣ q) hq_dvd
        omega
      by_cases hq3 : q % 4 = 3
      · exact ⟨q, hq_prime, hq_dvd, hq3⟩
      · have hq1 : q % 4 = 1 := by omega
        obtain ⟨m, hm⟩ := hq_dvd
        have hm_pos : 0 < m := by
          by_contra hm0; have hm_zero : m = 0 := by omega
          rw [hm_zero, mul_zero] at hm; omega
        have hm_lt : m < n := by have := hq_prime.one_lt; nlinarith
        have hm_mod : m % 4 = 3 := by
          have : (q * m) % 4 = 3 := by rw [← hm]; exact hmod
          rw [Nat.mul_mod, hq1] at this; omega
        obtain ⟨ℓ, hℓp, hℓm, hℓ3⟩ := ih m hm_lt hm_mod
        exact ⟨ℓ, hℓp, dvd_trans hℓm ⟨q, by rw [hm, mul_comm]⟩, hℓ3⟩

private lemma pp_no_sq_add_one_dvd_prime_mod4_eq3
    (ℓ X : ℕ) (hℓ : Nat.Prime ℓ) (h3 : ℓ % 4 = 3) (hdvd : ℓ ∣ X ^ 2 + 1) : False := by
  have : Fact (Nat.Prime ℓ) := ⟨hℓ⟩
  have hz : ((X ^ 2 + 1 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff (X ^ 2 + 1) ℓ).mpr hdvd
  have hiff := (ZMod.exists_sq_eq_neg_one_iff (p := ℓ)).mp ⟨(X : ZMod ℓ), by
    push_cast at hz; linear_combination -hz⟩
  exact hiff h3

/-! ### Theorem P1: Universal All-Base `b ∣ b₃` Divisibility Theorem -/

/-- **Theorem P1 (All-Base Version)**: In ANY integer base `β ≥ 2`, a coprime proportional-prefix
solution `(a, a, a₃) / (b, b, b₃)` unconditionally forces `b ∣ b₃` and
`(b₃ / b) ∣ (β^e + 1) * β^m₃`. -/
theorem proportional_prefix_b_dvd_b3_base
    {β a b a₃ b₃ d e n₃ m₃ : ℕ}
    (hβ : 2 ≤ β) (ha : 0 < a) (hb : 0 < b) (ha₃ : 0 < a₃) (hb₃ : 0 < b₃)
    (hcop : Nat.Coprime a b) (hcop₃ : Nat.Coprime a₃ b₃)
    (heq : ((a : ℚ) / b) ^ 2 + ((a : ℚ) / b) ^ 2 + ((a₃ : ℚ) / b₃) ^ 2 =
      ((MuseSparkAudit.concat3Base β a a a₃ d n₃ : ℚ) /
       (MuseSparkAudit.concat3Base β b b b₃ e m₃ : ℚ)) ^ 2) :
    b ∣ b₃ ∧ (b₃ / b) ∣ (β ^ e + 1) * β ^ m₃ := by
  set A := MuseSparkAudit.concat3Base β a a a₃ d n₃
  set B := MuseSparkAudit.concat3Base β b b b₃ e m₃
  have hB_eq : B = b * (β ^ e + 1) * β ^ m₃ + b₃ := by
    dsimp [B, MuseSparkAudit.concat3Base]; rw [pow_add]; ring
  have hA_pos : 0 < A := by
    dsimp [A, MuseSparkAudit.concat3Base]; positivity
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
  -- Clear denominators in ℚ to get B^2 * (2 * (b₃' * a)^2 + (b' * a₃)^2) = (L * A)^2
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
  -- Hence B ∣ L * A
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
  -- Cancel g from B * H = L * A
  have hBH_red : (b' * (β ^ e + 1) * β ^ m₃ + b₃') * H = b' * b₃' * A := by
    have h1 : g * ((b' * (β ^ e + 1) * β ^ m₃ + b₃') * H) = g * (b' * b₃' * A) := by
      calc g * ((b' * (β ^ e + 1) * β ^ m₃ + b₃') * H)
          = (g * b' * (β ^ e + 1) * β ^ m₃ + g * b₃') * H := by ring
        _ = B * H := by rw [hb_eq, hb₃_eq, hB_eq]
        _ = L * A := hBH
        _ = g * (b' * b₃' * A) := by dsimp [L]; ring
    exact mul_left_cancel₀ (Nat.ne_of_gt hg_pos) h1
  -- b' ∣ H
  have hb'_cop_fac : Nat.Coprime b' (b' * (β ^ e + 1) * β ^ m₃ + b₃') := by
    rw [show b' * (β ^ e + 1) * β ^ m₃ + b₃' = b₃' + ((β ^ e + 1) * β ^ m₃) * b' by ring]
    exact (Nat.coprime_add_mul_right_right b' b₃' ((β ^ e + 1) * β ^ m₃)).mpr hcop_b'
  have hb'_dvd_H : b' ∣ H := by
    have hd : b' ∣ (b' * (β ^ e + 1) * β ^ m₃ + b₃') * H := by
      rw [hBH_red]; exact ⟨b₃' * A, by ring⟩
    exact hb'_cop_fac.dvd_of_dvd_mul_left hd
  -- (b')^2 ∣ 2 * (b₃' * a)^2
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
  -- Part 2: k = b₃ / b = b₃', prove k ∣ (β^e + 1) * β^m₃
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
For any Base-10 coprime solution `IsSolution a a a₃ b b b₃`, we have `b ∣ b₃`,
`(b₃ / b) ∣ (10 ^ numDigits b + 1) * 10 ^ numDigits b₃`, and
`Nat.Coprime (b₃ / b) (sphereH a a a₃ b b b₃)`. -/
theorem proportional_prefix_b_dvd_b3 (h : IsSolution a a a₃ b b b₃) :
    b ∣ b₃ ∧
    (b₃ / b) ∣ (10 ^ numDigits b + 1) * 10 ^ numDigits b₃ ∧
    Nat.Coprime (b₃ / b) (sphereH a a a₃ b b b₃) := by
  have heq : ((a : ℚ) / b) ^ 2 + ((a : ℚ) / b) ^ 2 + ((a₃ : ℚ) / b₃) ^ 2 =
      ((MuseSparkAudit.concat3Base 10 a a a₃ (numDigits a) (numDigits a₃) : ℚ) /
       (MuseSparkAudit.concat3Base 10 b b b₃ (numDigits b) (numDigits b₃) : ℚ)) ^ 2 := by
    have h1 := h.eq_rat
    rw [concat3_eq, concat3_eq] at h1
    exact h1
  obtain ⟨hdvd, hkdvd⟩ := proportional_prefix_b_dvd_b3_base (by decide : 2 ≤ 10)
    h.a₁_pos h.b₁_pos h.a₃_pos h.b₃_pos h.coprime₁ h.coprime₃ heq
  refine ⟨hdvd, hkdvd, ?_⟩
  set k := b₃ / b
  have hb3_eq : b * k = b₃ := Nat.mul_div_cancel' hdvd
  have hL_eq : qLcm b b b₃ = b₃ := by
    unfold qLcm
    rw [Nat.lcm_eq_right hdvd, Nat.lcm_eq_right hdvd]
  have hy1 : sphereY₁ a b b b₃ = k * a := by
    unfold sphereY₁; rw [hL_eq, ← hb3_eq, Nat.mul_div_cancel_left k h.b₁_pos]
  have hy2 : sphereY₂ a b b b₃ = k * a := by
    unfold sphereY₂; rw [hL_eq, ← hb3_eq, Nat.mul_div_cancel_left k h.b₁_pos]
  have hy3 : sphereY₃ a₃ b b b₃ = a₃ := by
    unfold sphereY₃; rw [hL_eq, Nat.div_self h.b₃_pos, one_mul]
  have hsph := h.sphere_eq
  rw [hy1, hy2, hy3] at hsph
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  let p := (Nat.gcd k (sphereH a a a₃ b b b₃)).minFac
  have hp : Nat.Prime p := Nat.minFac_prime hne
  have hpg : p ∣ Nat.gcd k (sphereH a a a₃ b b b₃) := Nat.minFac_dvd _
  have hpk : p ∣ k := dvd_trans hpg (Nat.gcd_dvd_left _ _)
  have hpH : p ∣ sphereH a a a₃ b b b₃ := dvd_trans hpg (Nat.gcd_dvd_right _ _)
  have hpa3_sq : p ∣ a₃ ^ 2 := by
    have hpH2 : p ∣ sphereH a a a₃ b b b₃ ^ 2 := dvd_trans hpH (dvd_pow_self _ (by decide))
    have hpk2 : p ∣ (k * a) ^ 2 + (k * a) ^ 2 := by
      have : p ∣ (k * a) ^ 2 := dvd_trans (dvd_mul_of_dvd_left hpk a) (dvd_pow_self _ (by decide))
      exact dvd_add this this
    exact (Nat.dvd_add_right hpk2).mp (hsph ▸ hpH2)
  have hpa3 : p ∣ a₃ := hp.dvd_of_dvd_pow hpa3_sq
  have hpb3 : p ∣ b₃ := dvd_trans hpk ⟨b, by rw [mul_comm, hb3_eq]⟩
  exact hp.not_dvd_one (h.coprime₃.gcd_eq_one ▸ Nat.dvd_gcd hpa3 hpb3)

/-! ### Theorem P2: Universal All-Base `d < e` Impossibility Theorem -/

/-- **Theorem P2 (All-Base Version)**: In ANY integer base `β ≥ 2` (without even assuming
coprimality), no proportional-prefix solution has `d < e`. -/
theorem proportional_prefix_d_lt_e_false_base
    {β a b a₃ b₃ d e n₃ m₃ : ℕ}
    (hβ : 2 ≤ β) (ha : 0 < a) (hb : 0 < b) (ha₃ : 0 < a₃) (hb₃ : 0 < b₃)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hn₃ : 1 ≤ n₃) (hm₃ : 1 ≤ m₃)
    (ha_hi : a < β ^ d) (hb_lo : β ^ (e - 1) ≤ b)
    (ha₃_lo : β ^ (n₃ - 1) ≤ a₃) (hb₃_hi : b₃ < β ^ m₃)
    (hdlt : d < e)
    (heq : ((a : ℚ) / b) ^ 2 + ((a : ℚ) / b) ^ 2 + ((a₃ : ℚ) / b₃) ^ 2 =
      ((MuseSparkAudit.concat3Base β a a a₃ d n₃ : ℚ) /
       (MuseSparkAudit.concat3Base β b b b₃ e m₃ : ℚ)) ^ 2) : False := by
  set A := MuseSparkAudit.concat3Base β a a a₃ d n₃
  set B := MuseSparkAudit.concat3Base β b b b₃ e m₃
  have hA_eq : A = a * (β ^ d + 1) * β ^ n₃ + a₃ := by
    dsimp [A, MuseSparkAudit.concat3Base]; rw [pow_add]; ring
  have hB_eq : B = b * (β ^ e + 1) * β ^ m₃ + b₃ := by
    dsimp [B, MuseSparkAudit.concat3Base]; rw [pow_add]; ring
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
  -- From A = Y * B and a₃ = X * b₃ < Y * b₃, get Y * b * (β^e + 1) * β^m₃ < a * (β^d + 1) * β^n₃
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
  -- Since X < Y, we have X * b * (β^e + 1) * β^m₃ < a * (β^d + 1) * β^n₃
  have hX_ub : X * (b : ℚ) * ((β : ℚ) ^ e + 1) * (β : ℚ) ^ m₃ <
      (a : ℚ) * ((β : ℚ) ^ d + 1) * (β : ℚ) ^ n₃ := by
    have hfac : (0 : ℚ) < (b : ℚ) * ((β : ℚ) ^ e + 1) * (β : ℚ) ^ m₃ := by positivity
    nlinarith
  -- Multiply by b₃ > 0: a₃ * b * (β^e + 1) * β^m₃ < a * b₃ * (β^d + 1) * β^n₃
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
  -- Bound LHS from below and RHS from above in ℕ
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
  -- Cancel β^(n₃ - 1) * β^m₃: β^(e - 1) * (β^e + 1) < (β^d - 1) * (β^d + 1) * β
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
  -- Yet e ≥ d + 1 ⇒ β^(e - 1) ≥ β^d and β^e ≥ β^(d + 1) = β^d * β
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

/-- **Theorem P2 (Base-10 Specialization)**: No Base-10 solution `IsSolution a a a₃ b b b₃`
has `numDigits a < numDigits b`. -/
theorem proportional_prefix_d_lt_e_false (h : IsSolution a a a₃ b b b₃)
    (hdlt : numDigits a < numDigits b) : False := by
  have heq : ((a : ℚ) / b) ^ 2 + ((a : ℚ) / b) ^ 2 + ((a₃ : ℚ) / b₃) ^ 2 =
      ((MuseSparkAudit.concat3Base 10 a a a₃ (numDigits a) (numDigits a₃) : ℚ) /
       (MuseSparkAudit.concat3Base 10 b b b₃ (numDigits b) (numDigits b₃) : ℚ)) ^ 2 := by
    have h1 := h.eq_rat; rw [concat3_eq, concat3_eq] at h1; exact h1
  exact proportional_prefix_d_lt_e_false_base (by decide : 2 ≤ 10)
    h.a₁_pos h.b₁_pos h.a₃_pos h.b₃_pos
    (one_le_numDigits h.a₁_pos) (one_le_numDigits h.b₁_pos)
    (one_le_numDigits h.a₃_pos) (one_le_numDigits h.b₃_pos)
    (lt_ten_pow_numDigits a) (ten_pow_pred_le_of_pos h.b₁_pos)
    (ten_pow_pred_le_of_pos h.a₃_pos) (lt_ten_pow_numDigits b₃) hdlt heq

/-! ### Theorem P3(1): Exact Digit-Gap Lock `d = e + 1 ∧ m₃ ≤ n₃` -/

/-- **Theorem P3(1)**: Every Base-10 proportional-prefix solution `IsSolution a a a₃ b b b₃`
satisfies `numDigits a = numDigits b + 1` and `numDigits b₃ ≤ numDigits a₃` (`s₃ ≥ 0`). -/
theorem proportional_prefix_d_eq_e_add_one_and_s3_nonneg (h : IsSolution a a a₃ b b b₃) :
    numDigits a = numDigits b + 1 ∧ numDigits b₃ ≤ numDigits a₃ := by
  set d := numDigits a
  set e := numDigits b
  set n₃ := numDigits a₃
  set m₃ := numDigits b₃
  have hd_pos : 1 ≤ d := one_le_numDigits h.a₁_pos
  have he_pos : 1 ≤ e := one_le_numDigits h.b₁_pos
  have hn₃_pos : 1 ≤ n₃ := one_le_numDigits h.a₃_pos
  have hm₃_pos : 1 ≤ m₃ := one_le_numDigits h.b₃_pos
  have hd_gt_e : e < d := by
    by_contra hle; push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact proportional_prefix_d_lt_e_false h hlt
    · exact MuseSparkAudit.same_prefix_equal_digits_impossible a b a₃ b₃ h heq
  set A := concat3 a a a₃
  set B := concat3 b b b₃
  have hA_eq : A = a * (10 ^ d + 1) * 10 ^ n₃ + a₃ := by
    dsimp [A]; rw [concat3_eq, pow_add]; ring
  have hB_eq : B = b * (10 ^ e + 1) * 10 ^ m₃ + b₃ := by
    dsimp [B]; rw [concat3_eq, pow_add]; ring
  set x : ℚ := (a : ℚ) / b
  set X : ℚ := (a₃ : ℚ) / b₃
  set Y : ℚ := (A : ℚ) / B
  have hx_pos : 0 < x := by have := h.a₁_pos; have := h.b₁_pos; positivity
  have hX_pos : 0 < X := by have := h.a₃_pos; have := h.b₃_pos; positivity
  have hY_pos : 0 < Y := by have := h.concat_a_pos; have := h.concat_b_pos; positivity
  have hYsq : (Y / x) ^ 2 = 2 + (X / x) ^ 2 := by
    have h1 : Y ^ 2 = 2 * x ^ 2 + X ^ 2 := by have := h.eq_rat; linarith
    field_simp; linarith
  -- Universal lower bound on Y / x: Y / x > (5/6) * 10^(d + n₃ - e - m₃) (when d + n₃ ≥ e + m₃)
  have hB_lt : (B : ℚ) < (b : ℚ) * ((12 : ℚ) / 10) * (10 : ℚ) ^ (e + m₃) := by
    have hb_ge1 : (1 : ℚ) ≤ (b : ℚ) := by exact_mod_cast h.b₁_pos
    have hb₃_lt : (b₃ : ℚ) < (10 : ℚ) ^ m₃ := by exact_mod_cast lt_ten_pow_numDigits b₃
    have h10e : (10 : ℚ) ≤ (10 : ℚ) ^ e := by
      exact_mod_cast (show 10 ^ 1 ≤ 10 ^ e from Nat.pow_le_pow_right (by decide) he_pos)
    have hB_q : (B : ℚ) = (b : ℚ) * ((10 : ℚ) ^ e + 1) * (10 : ℚ) ^ m₃ + (b₃ : ℚ) := by
      exact_mod_cast hB_eq
    have h10m : (0 : ℚ) < (10 : ℚ) ^ m₃ := by positivity
    have h2 : (b : ℚ) * (10 : ℚ) ^ m₃ + (b₃ : ℚ) < (b : ℚ) * ((2 : ℚ) / 10 * (10 : ℚ) ^ e) * (10 : ℚ) ^ m₃ := by
      have h2a : (2 : ℚ) * (b : ℚ) ≤ (b : ℚ) * ((2 : ℚ) / 10 * (10 : ℚ) ^ e) := by nlinarith
      have h2b : (2 : ℚ) * (b : ℚ) * (10 : ℚ) ^ m₃ ≤ (b : ℚ) * ((2 : ℚ) / 10 * (10 : ℚ) ^ e) * (10 : ℚ) ^ m₃ :=
        mul_le_mul_of_nonneg_right h2a (le_of_lt h10m)
      nlinarith
    rw [hB_q, pow_add]; linarith
  have hA_gt : (a : ℚ) * (10 : ℚ) ^ (d + n₃) < (A : ℚ) := by
    have hA_q : (A : ℚ) = (a : ℚ) * ((10 : ℚ) ^ d + 1) * (10 : ℚ) ^ n₃ + (a₃ : ℚ) := by
      exact_mod_cast hA_eq
    have ha_q : (0 : ℚ) < a := by exact_mod_cast h.a₁_pos
    have ha₃_q : (0 : ℚ) < a₃ := by exact_mod_cast h.a₃_pos
    have h10n : (0 : ℚ) < (10 : ℚ) ^ n₃ := by positivity
    rw [hA_q, pow_add]; nlinarith
  have hYx_lb : ∀ K : ℕ, e + m₃ + K = d + n₃ → ((5 : ℚ) / 6) * (10 : ℚ) ^ K < Y / x := by
    intro K hK
    have hB_qpos : (0 : ℚ) < B := by exact_mod_cast h.concat_b_pos
    have ha_qpos : (0 : ℚ) < a := by exact_mod_cast h.a₁_pos
    have hb_qpos : (0 : ℚ) < b := by exact_mod_cast h.b₁_pos
    have hpow : (10 : ℚ) ^ (d + n₃) = (10 : ℚ) ^ (e + m₃) * (10 : ℚ) ^ K := by
      rw [← pow_add, hK]
    have hYx_eq : Y / x = (A : ℚ) * (b : ℚ) / ((B : ℚ) * (a : ℚ)) := by
      dsimp [Y, x]; field_simp
    rw [hYx_eq, lt_div_iff₀ (mul_pos hB_qpos ha_qpos)]
    have h10em : (0 : ℚ) < (10 : ℚ) ^ (e + m₃) := by positivity
    have h10K : (0 : ℚ) < (10 : ℚ) ^ K := by positivity
    calc ((5 : ℚ) / 6) * (10 : ℚ) ^ K * ((B : ℚ) * (a : ℚ))
        < ((5 : ℚ) / 6) * (10 : ℚ) ^ K * (((b : ℚ) * ((12 : ℚ) / 10) * (10 : ℚ) ^ (e + m₃)) * (a : ℚ)) := by
          gcongr
      _ = ((a : ℚ) * (10 : ℚ) ^ (d + n₃)) * (b : ℚ) := by rw [hpow]; ring
      _ < (A : ℚ) * (b : ℚ) := by gcongr
  -- Step 1a: Rule out n₃ < m₃ (s₃ ≤ -1)
  have hm₃_le_n₃ : m₃ ≤ n₃ := by
    by_contra hlt; push Not at hlt
    have htri := h.carrier_trichotomy
    have hsum : m₃ + e < n₃ + d := by
      rcases htri with hA2 | hDD | hA1
      · unfold IsBranchA2 digitShift at hA2; omega
      · unfold IsBranchDD digitShift at hDD; omega
      · unfold IsBranchA1 digitShift at hA1; omega
    set g := m₃ - n₃
    have hg_pos : 1 ≤ g := by omega
    set K := (d + n₃) - (e + m₃)
    have hK_pos : 1 ≤ K := by omega
    have hYx_gt : (25 : ℚ) / 3 < Y / x := by
      have h1 := hYx_lb K (by omega)
      have h10K : (10 : ℚ) ≤ (10 : ℚ) ^ K := by
        exact_mod_cast (show 10 ^ 1 ≤ 10 ^ K from Nat.pow_le_pow_right (by decide) hK_pos)
      linarith
    -- X / x < 1 / 10
    have hXx_lt : X / x < (1 : ℚ) / 10 := by
      have ha_lo : (10 : ℚ) ^ (d - 1) ≤ a := by exact_mod_cast ten_pow_pred_le_of_pos h.a₁_pos
      have hb_hi : (b : ℚ) < (10 : ℚ) ^ e := by exact_mod_cast lt_ten_pow_numDigits b
      have ha₃_hi : (a₃ : ℚ) < (10 : ℚ) ^ n₃ := by exact_mod_cast lt_ten_pow_numDigits a₃
      have hb₃_lo : (10 : ℚ) ^ (m₃ - 1) ≤ b₃ := by exact_mod_cast ten_pow_pred_le_of_pos h.b₃_pos
      have hXx_eq : X / x = (a₃ : ℚ) * (b : ℚ) / ((b₃ : ℚ) * (a : ℚ)) := by
        dsimp [X, x]; field_simp
      have ha_q : (0 : ℚ) < a := by exact_mod_cast h.a₁_pos
      have hb₃_q : (0 : ℚ) < b₃ := by exact_mod_cast h.b₃_pos
      rw [hXx_eq, div_lt_iff₀ (mul_pos hb₃_q ha_q)]
      have hnum : (a₃ : ℚ) * (b : ℚ) < (10 : ℚ) ^ (n₃ + e) := by
        rw [pow_add]; exact mul_lt_mul'' ha₃_hi hb_hi (by positivity) (by positivity)
      have hden : (10 : ℚ) ^ (m₃ - 1 + (d - 1)) ≤ (b₃ : ℚ) * (a : ℚ) := by
        rw [pow_add]; exact mul_le_mul hb₃_lo ha_lo (by positivity) (by positivity)
      have hexp : n₃ + e + 1 ≤ m₃ - 1 + (d - 1) := by omega
      have hpow_le : (10 : ℚ) ^ (n₃ + e + 1) ≤ (10 : ℚ) ^ (m₃ - 1 + (d - 1)) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide) hexp
      rw [pow_succ] at hpow_le
      nlinarith
    have hXx_pos : 0 < X / x := div_pos hX_pos hx_pos
    nlinarith
  -- Step 1b: Rule out d ≥ e + 2
  have hd_eq : d = e + 1 := by
    by_contra hne
    have hd_ge : e + 2 ≤ d := by omega
    set K := (d + n₃) - (e + m₃)
    have hK_ge2 : 2 ≤ K := by omega
    have hYx_gt := hYx_lb K (by omega)
    -- X / x < (1 / 100) * 10^K
    have hXx_lt : X / x < ((1 : ℚ) / 100) * (10 : ℚ) ^ K := by
      have ha_lo : (10 : ℚ) ^ (d - 1) ≤ a := by exact_mod_cast ten_pow_pred_le_of_pos h.a₁_pos
      have hb_hi : (b : ℚ) < (10 : ℚ) ^ e := by exact_mod_cast lt_ten_pow_numDigits b
      have ha₃_hi : (a₃ : ℚ) < (10 : ℚ) ^ n₃ := by exact_mod_cast lt_ten_pow_numDigits a₃
      have hb₃_lo : (10 : ℚ) ^ (m₃ - 1) ≤ b₃ := by exact_mod_cast ten_pow_pred_le_of_pos h.b₃_pos
      have hXx_eq : X / x = (a₃ : ℚ) * (b : ℚ) / ((b₃ : ℚ) * (a : ℚ)) := by
        dsimp [X, x]; field_simp
      have ha_q : (0 : ℚ) < a := by exact_mod_cast h.a₁_pos
      have hb₃_q : (0 : ℚ) < b₃ := by exact_mod_cast h.b₃_pos
      rw [hXx_eq, div_lt_iff₀ (mul_pos hb₃_q ha_q)]
      have hnum : (a₃ : ℚ) * (b : ℚ) < (10 : ℚ) ^ (n₃ + e) := by
        rw [pow_add]; exact mul_lt_mul'' ha₃_hi hb_hi (by positivity) (by positivity)
      have hden : (10 : ℚ) ^ (m₃ - 1 + (d - 1)) ≤ (b₃ : ℚ) * (a : ℚ) := by
        rw [pow_add]; exact mul_le_mul hb₃_lo ha_lo (by positivity) (by positivity)
      have hexp : (n₃ + e) + 2 ≤ (m₃ - 1 + (d - 1)) + K := by omega
      have hpow_le : (10 : ℚ) ^ (n₃ + e) * 100 ≤ (10 : ℚ) ^ (m₃ - 1 + (d - 1)) * (10 : ℚ) ^ K := by
        have h1 : (10 : ℚ) ^ ((n₃ + e) + 2) ≤ (10 : ℚ) ^ ((m₃ - 1 + (d - 1)) + K) := by
          exact_mod_cast Nat.pow_le_pow_right (by decide) hexp
        rw [pow_add (10 : ℚ) (n₃ + e) 2, pow_add (10 : ℚ) (m₃ - 1 + (d - 1)) K] at h1
        norm_num at h1
        exact h1
      calc (a₃ : ℚ) * (b : ℚ) < (10 : ℚ) ^ (n₃ + e) := hnum
        _ ≤ ((1 : ℚ) / 100) * (10 : ℚ) ^ K * (10 : ℚ) ^ (m₃ - 1 + (d - 1)) := by linarith
        _ ≤ ((1 : ℚ) / 100) * (10 : ℚ) ^ K * ((b₃ : ℚ) * (a : ℚ)) := by gcongr
    have h10K_ge : (100 : ℚ) ≤ (10 : ℚ) ^ K := by
      exact_mod_cast (show 10 ^ 2 ≤ 10 ^ K from Nat.pow_le_pow_right (by decide) hK_ge2)
    have hXx_pos : 0 < X / x := div_pos hX_pos hx_pos
    have h1 : (X / x) ^ 2 < ((1 : ℚ) / 10000) * ((10 : ℚ) ^ K) ^ 2 := by nlinarith
    have h2 : (2 : ℚ) ≤ ((2 : ℚ) / 10000) * ((10 : ℚ) ^ K) ^ 2 := by nlinarith
    have h3 : ((25 : ℚ) / 36) * ((10 : ℚ) ^ K) ^ 2 < (Y / x) ^ 2 := by nlinarith
    nlinarith
  exact ⟨hd_eq, hm₃_le_n₃⟩

/-! ### Self-Contained Elimination of `e = 1` (Zero Dependency on `Thm 22`) -/

set_option maxHeartbeats 600000 in
private lemma pp_five_adic_not_m3 (h : IsSolution a a a₃ b b b₃)
    (he_ge : 1 ≤ numDigits b)
    (hd_eq : numDigits a = numDigits b + 1)
    (hm₃_le : numDigits b₃ ≤ numDigits a₃)
    (hk_lo : 10 ^ (numDigits b₃ - 1 - numDigits b) < b₃ / b)
    (hk_hi : 10 * (b₃ / b) < 12 * 10 ^ (numDigits b₃ - 1 - numDigits b))
    (hm₃_ge : numDigits b + 2 ≤ numDigits b₃) :
    (b₃ / b).factorization 5 ≠ numDigits b₃ := by
  intro hv5_eq
  obtain ⟨hb_dvd, hk_dvd, _⟩ := proportional_prefix_b_dvd_b3 h
  set e := numDigits b
  set m₃ := numDigits b₃
  set n₃ := numDigits a₃
  set k := b₃ / b
  have hk_pos : 0 < k := by omega
  have hb₃_eq : b * k = b₃ := Nat.mul_div_cancel' hb_dvd
  have hC_eq : prefixQ b b = b * (10 ^ e + 1) := by
    unfold prefixQ; rw [concat2_eq]; ring
  have h5_not_10e1 : ¬ 5 ∣ 10 ^ e + 1 := by
    have h5_10e : 5 ∣ 10 ^ e := by
      obtain ⟨r, hr⟩ : ∃ r, e = r + 1 := ⟨e - 1, by omega⟩
      rw [hr, pow_succ]; exact dvd_mul_of_dvd_right (by decide) _
    intro h5; have := (Nat.dvd_add_right h5_10e).mp h5; norm_num at this
  have hv5C : (prefixQ b b).factorization 5 = b.factorization 5 := by
    rw [hC_eq, Nat.factorization_mul (Nat.ne_of_gt h.b₁_pos) (by positivity)]
    simp [Nat.factorization_eq_zero_of_not_dvd h5_not_10e1]
  have hv5b3 : b₃.factorization 5 = b.factorization 5 + m₃ := by
    rw [← hb₃_eq, Nat.factorization_mul (Nat.ne_of_gt h.b₁_pos) (Nat.ne_of_gt hk_pos)]
    simp [hv5_eq]
  have hdom : max (b.factorization 5) (b.factorization 5) < b₃.factorization 5 := by omega
  have hf4 := h.f4_five_adic_dichotomy hdom
  dsimp only at hf4
  rw [hv5C, hv5b3] at hf4
  have hbr_plus : min (b.factorization 5 + m₃ + n₃) (3 * (b.factorization 5 + m₃) - 2 * max (b.factorization 5) (b.factorization 5)) ≤
      (concat3 b b b₃ + b₃).factorization 5 := by
    rcases hf4 with hneg | ⟨_, hpos⟩
    · omega
    · exact hpos
  -- So 5^m₃ ∣ t + 2 where t = (10^e + 1) * 10^m₃ / k
  set t := (10 ^ e + 1) * 10 ^ m₃ / k
  have ht_mul : k * t = (10 ^ e + 1) * 10 ^ m₃ := Nat.mul_div_cancel' hk_dvd
  have hB_add : concat3 b b b₃ + b₃ = b₃ * (t + 2) := by
    rw [concat3_eq]
    have h1 : b * 10 ^ (e + m₃) + b * 10 ^ m₃ = b * ((10 ^ e + 1) * 10 ^ m₃) := by
      rw [pow_add]; ring
    calc b * 10 ^ (e + m₃) + b * 10 ^ m₃ + b₃ + b₃
        = b * (k * t) + 2 * b₃ := by rw [h1, ← ht_mul]; ring
      _ = b₃ * (t + 2) := by rw [← mul_assoc, hb₃_eq]; ring
  have ht2_pos : 0 < t + 2 := Nat.succ_pos _
  have hv5_t2 : m₃ ≤ (t + 2).factorization 5 := by
    rw [hB_add, Nat.factorization_mul (Nat.ne_of_gt h.b₃_pos) (Nat.ne_of_gt ht2_pos)] at hbr_plus
    simp only [Finsupp.coe_add, Pi.add_apply, hv5b3] at hbr_plus
    omega
  have h5m_dvd_t2 : 5 ^ m₃ ∣ t + 2 :=
    ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization (Nat.ne_of_gt ht2_pos)).mpr hv5_t2
  have h5m_le_t2 : 5 ^ m₃ ≤ t + 2 := Nat.le_of_dvd ht2_pos h5m_dvd_t2
  -- Bound t + 2 < 12 * 10^(2*e)
  have ht2_lt : t + 2 < 12 * 10 ^ (2 * e) := by
    have hpow : 10 ^ m₃ = 10 ^ (m₃ - 1 - e) * 10 ^ (e + 1) := by
      rw [← pow_add]; congr 1; omega
    have hkt_lt : k * t < k * ((10 ^ e + 1) * 10 ^ (e + 1)) := by
      rw [ht_mul, hpow]
      have hpos : 0 < (10 ^ e + 1) * 10 ^ (e + 1) := by positivity
      calc (10 ^ e + 1) * (10 ^ (m₃ - 1 - e) * 10 ^ (e + 1))
          = 10 ^ (m₃ - 1 - e) * ((10 ^ e + 1) * 10 ^ (e + 1)) := by ring
        _ < k * ((10 ^ e + 1) * 10 ^ (e + 1)) := Nat.mul_lt_mul_of_pos_right hk_lo hpos
    have ht_lt : t < (10 ^ e + 1) * 10 ^ (e + 1) := Nat.lt_of_mul_lt_mul_left hkt_lt
    have h10e : 10 ≤ 10 ^ e := le_trans (by decide : 10 ≤ 10 ^ 1) (Nat.pow_le_pow_right (by decide) he_ge)
    have h2e : 10 ^ (2 * e) = 10 ^ e * 10 ^ e := by rw [two_mul, pow_add]
    have he1 : 10 ^ (e + 1) = 10 * 10 ^ e := by rw [pow_succ]; ring
    rw [he1] at ht_lt
    nlinarith
  -- Meanwhile 5^m₃ ≤ k ⇒ 10 * 5^m₃ < 12 * 10^(m₃ - 1 - e) ⇒ 10^(e + 2) < 12 * 2^m₃
  have h5m_le_k : 5 ^ m₃ ≤ k := by
    have h5d : 5 ^ m₃ ∣ k :=
      ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization (Nat.ne_of_gt hk_pos)).mpr (le_of_eq hv5_eq.symm)
    exact Nat.le_of_dvd hk_pos h5d
  have h2m_lb : 10 ^ (e + 2) < 12 * 2 ^ m₃ := by
    have h1 : 10 * 5 ^ m₃ < 12 * 10 ^ (m₃ - 1 - e) := lt_of_le_of_lt (Nat.mul_le_mul_left 10 h5m_le_k) hk_hi
    have hmul : 5 ^ m₃ * 10 ^ (e + 2) < 5 ^ m₃ * (12 * 2 ^ m₃) := by
      have hpow : 10 ^ (m₃ - 1 - e) * 10 ^ (e + 1) = 10 ^ m₃ := by
        rw [← pow_add]; congr 1; omega
      have h10m : 10 ^ m₃ = 2 ^ m₃ * 5 ^ m₃ := by rw [← mul_pow]; norm_num
      calc 5 ^ m₃ * 10 ^ (e + 2)
          = (10 * 5 ^ m₃) * 10 ^ (e + 1) := by rw [pow_succ]; ring
        _ < (12 * 10 ^ (m₃ - 1 - e)) * 10 ^ (e + 1) := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
        _ = 12 * (10 ^ (m₃ - 1 - e) * 10 ^ (e + 1)) := by ring
        _ = 5 ^ m₃ * (12 * 2 ^ m₃) := by rw [hpow, h10m]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Square h2m_lb and use 4^m₃ < 5^m₃ < 12 * 10^(2*e)
  have h4m_lt_5m : 4 ^ m₃ < 5 ^ m₃ := Nat.pow_lt_pow_left (by decide) (by omega)
  have hsq : 10 ^ (2 * e + 4) < 144 * 4 ^ m₃ := by
    have h1 : (10 ^ (e + 2)) ^ 2 < (12 * 2 ^ m₃) ^ 2 := Nat.pow_lt_pow_left h2m_lb (by decide)
    have h2 : (10 ^ (e + 2)) ^ 2 = 10 ^ (2 * e + 4) := by rw [← pow_mul]; congr 1; omega
    have h3 : (12 * 2 ^ m₃) ^ 2 = 144 * 4 ^ m₃ := by
      rw [mul_pow, ← pow_mul, show (2 : ℕ) ^ (m₃ * 2) = (2 ^ 2) ^ m₃ by rw [← pow_mul, mul_comm]]
      norm_num
    linarith
  have h5m_lt : 5 ^ m₃ < 12 * 10 ^ (2 * e) := lt_of_le_of_lt h5m_le_t2 ht2_lt
  have hfinal : 10 ^ (2 * e + 4) < 1728 * 10 ^ (2 * e) := by nlinarith
  have h10_4 : 10 ^ (2 * e + 4) = 10000 * 10 ^ (2 * e) := by rw [pow_add]; ring
  have hpos : 0 < 10 ^ (2 * e) := by positivity
  nlinarith

private lemma pp_five_adic_pin (h : IsSolution a a a₃ b b b₃)
    (hm₃_le : numDigits b₃ ≤ numDigits a₃)
    (hv5_ne : (b₃ / b).factorization 5 ≠ numDigits b₃)
    (hv5_pos : 1 ≤ (b₃ / b).factorization 5) :
    numDigits b₃ = 3 * (b₃ / b).factorization 5 + 2 * a.factorization 5 := by
  obtain ⟨hb_dvd, hk_dvd, _⟩ := proportional_prefix_b_dvd_b3 h
  set e := numDigits b
  set m₃ := numDigits b₃
  set n₃ := numDigits a₃
  set k := b₃ / b
  have hk_pos : 0 < k := Nat.pos_of_ne_zero (by intro h0; rw [h0] at hv5_pos; simp at hv5_pos)
  have hb₃_eq : b * k = b₃ := Nat.mul_div_cancel' hb_dvd
  have hC_eq : prefixQ b b = b * (10 ^ e + 1) := by unfold prefixQ; rw [concat2_eq]; ring
  have h5_not_10e1 : ¬ 5 ∣ 10 ^ e + 1 := by
    have he1 : 1 ≤ e := one_le_numDigits h.b₁_pos
    have h5_10e : 5 ∣ 10 ^ e := by
      obtain ⟨r, hr⟩ : ∃ r, e = r + 1 := ⟨e - 1, by omega⟩
      rw [hr, pow_succ]; exact dvd_mul_of_dvd_right (by decide) _
    intro h5; have := (Nat.dvd_add_right h5_10e).mp h5; norm_num at this
  have hv5C : (prefixQ b b).factorization 5 = b.factorization 5 := by
    rw [hC_eq, Nat.factorization_mul (Nat.ne_of_gt h.b₁_pos) (by positivity)]
    simp [Nat.factorization_eq_zero_of_not_dvd h5_not_10e1]
  have hv5b3 : b₃.factorization 5 = b.factorization 5 + k.factorization 5 := by
    rw [← hb₃_eq, Nat.factorization_mul (Nat.ne_of_gt h.b₁_pos) (Nat.ne_of_gt hk_pos)]
    simp
  have hv5k_le : k.factorization 5 ≤ m₃ := by
    have h1 := Nat.factorization_le_iff_dvd (Nat.ne_of_gt hk_pos) (by positivity) |>.mpr hk_dvd 5
    rw [Nat.factorization_mul (by positivity) (by positivity)] at h1
    simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd h5_not_10e1,
      pp_fact_ten_pow_five, zero_add] at h1
    exact h1
  have hv5k_lt : k.factorization 5 < m₃ := by omega
  have hdom : max (b.factorization 5) (b.factorization 5) < b₃.factorization 5 := by omega
  have h5p : Nat.Prime 5 := by decide
  have hv5B : (concat3 b b b₃).factorization 5 = b₃.factorization 5 :=
    h.f1_exact_B_valuation (Or.inr rfl) hdom
  have hL_eq : qLcm b b b₃ = b₃ := by
    unfold qLcm; rw [Nat.lcm_eq_right hb_dvd, Nat.lcm_eq_right hb_dvd]
  have hy1 : sphereY₁ a b b b₃ = k * a := by
    unfold sphereY₁; rw [hL_eq, ← hb₃_eq, Nat.mul_div_cancel_left k h.b₁_pos]
  have hy2 : sphereY₂ a b b b₃ = k * a := by
    unfold sphereY₂; rw [hL_eq, ← hb₃_eq, Nat.mul_div_cancel_left k h.b₁_pos]
  have hy3 : sphereY₃ a₃ b b b₃ = a₃ := by
    unfold sphereY₃; rw [hL_eq, Nat.div_self h.b₃_pos, one_mul]
  have h5_ndvd_a3 : ¬ 5 ∣ a₃ := by
    have h5b3 : 5 ∣ b₃ := Nat.dvd_of_factorization_pos (by omega)
    intro h5a3; exact h5p.not_dvd_one (h.coprime₃.gcd_eq_one ▸ Nat.dvd_gcd h5a3 h5b3)
  have hv5_a3 : a₃.factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd h5_ndvd_a3
  -- From tail_id_sub: B * (H - y₃) + C * 10^m₃ * y₃ = L * concat2 a a * 10^n₃
  have hid : concat3 b b b₃ * (sphereH a a a₃ b b b₃ - a₃) + prefixQ b b * 10 ^ m₃ * a₃ =
      b₃ * concat2 a a * 10 ^ n₃ := by
    have hsub := h.tail_id_sub
    rw [hL_eq, hy3] at hsub
    have hrhs : a * 10 ^ (numDigits a + n₃) + a * 10 ^ n₃ = concat2 a a * 10 ^ n₃ := by
      rw [concat2_eq, pow_add]; ring
    calc concat3 b b b₃ * (sphereH a a a₃ b b b₃ - a₃) + prefixQ b b * 10 ^ m₃ * a₃
        = b₃ * (a * 10 ^ (numDigits a + n₃) + a * 10 ^ n₃) := hsub
      _ = b₃ * concat2 a a * 10 ^ n₃ := by rw [hrhs]; ring
  have hT1_ne : concat3 b b b₃ * (sphereH a a a₃ b b b₃ - a₃) ≠ 0 := by
    have hlt := h.sphereY₃_lt_sphereH; rw [hy3] at hlt
    exact mul_ne_zero (Nat.ne_of_gt h.concat_b_pos) (by omega)
  have hC_pos : 0 < prefixQ b b := by unfold prefixQ; rw [concat2_eq]; have := h.b₁_pos; positivity
  have hA2_pos : 0 < concat2 a a := by rw [concat2_eq]; have := h.a₁_pos; positivity
  have hT2_ne : prefixQ b b * 10 ^ m₃ * a₃ ≠ 0 := by
    have := h.a₃_pos; positivity
  have hv5_T2 : (prefixQ b b * 10 ^ m₃ * a₃).factorization 5 = b.factorization 5 + m₃ := by
    rw [Nat.factorization_mul (mul_ne_zero (Nat.ne_of_gt hC_pos) (by positivity))
      (Nat.ne_of_gt h.a₃_pos),
      Nat.factorization_mul (Nat.ne_of_gt hC_pos) (by positivity)]
    simp only [Finsupp.coe_add, Pi.add_apply, hv5C, pp_fact_ten_pow_five, hv5_a3, add_zero]
  have hv5_T3_ge : b.factorization 5 + k.factorization 5 + n₃ ≤
      (b₃ * concat2 a a * 10 ^ n₃).factorization 5 := by
    rw [Nat.factorization_mul (mul_ne_zero (Nat.ne_of_gt h.b₃_pos) (Nat.ne_of_gt hA2_pos))
      (by positivity),
      Nat.factorization_mul (Nat.ne_of_gt h.b₃_pos) (Nat.ne_of_gt hA2_pos)]
    simp only [Finsupp.coe_add, Pi.add_apply, hv5b3, pp_fact_ten_pow_five]
    omega
  -- Since v₅(T3) ≥ k₅ + v₅(k) + n₃ > k₅ + m₃ = v₅(T2), we must have v₅(T1) = v₅(T2)
  have hv5_T1 : (concat3 b b b₃ * (sphereH a a a₃ b b b₃ - a₃)).factorization 5 = b.factorization 5 + m₃ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := pp_fact_add_of_lt h5p hT1_ne (by omega :
        (concat3 b b b₃ * (sphereH a a a₃ b b b₃ - a₃)).factorization 5 < (prefixQ b b * 10 ^ m₃ * a₃).factorization 5)
      rw [hid] at this; omega
    · have := pp_fact_add_of_lt h5p hT2_ne (by omega :
        (prefixQ b b * 10 ^ m₃ * a₃).factorization 5 < (concat3 b b b₃ * (sphereH a a a₃ b b b₃ - a₃)).factorization 5)
      rw [add_comm, hid] at this; omega
  have hv5_sub : (sphereH a a a₃ b b b₃ - a₃).factorization 5 = m₃ - k.factorization 5 := by
    have hlt := h.sphereY₃_lt_sphereH; rw [hy3] at hlt
    rw [Nat.factorization_mul (Nat.ne_of_gt h.concat_b_pos) (by omega)] at hv5_T1
    simp only [Finsupp.coe_add, Pi.add_apply, hv5B, hv5b3] at hv5_T1
    omega
  -- v₅(H + a₃) = 0 because 5 ∣ H - a₃ and 5 ∤ 2 * a₃
  have hv5_sum : (sphereH a a a₃ b b b₃ + a₃).factorization 5 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h5sum
    have h5sub : 5 ∣ sphereH a a a₃ b b b₃ - a₃ := Nat.dvd_of_factorization_pos (by omega)
    have hlt := h.sphereY₃_lt_sphereH; rw [hy3] at hlt
    have h2a3 : 5 ∣ 2 * a₃ := by
      have : (sphereH a a a₃ b b b₃ - a₃) + 2 * a₃ = sphereH a a a₃ b b b₃ + a₃ := by omega
      exact (Nat.dvd_add_right h5sub).mp (this.symm ▸ h5sum)
    rcases h5p.dvd_mul.mp h2a3 with h52 | h5a3
    · norm_num at h52
    · exact h5_ndvd_a3 h5a3
  -- Equate v₅((H - a₃)(H + a₃)) = v₅(2 * k^2 * a^2)
  have hdiff := h.sphere_diff_mul_sum
  rw [hy1, hy2, hy3] at hdiff
  have h2ka : (k * a) ^ 2 + (k * a) ^ 2 = 2 * k ^ 2 * a ^ 2 := by ring
  rw [h2ka] at hdiff
  have hf := congrArg (fun n => n.factorization 5) hdiff
  have hlt := h.sphereY₃_lt_sphereH; rw [hy3] at hlt
  rw [Nat.factorization_mul (by omega) (by omega),
      Nat.factorization_mul (mul_ne_zero (by decide) (pow_ne_zero 2 (Nat.ne_of_gt hk_pos))) (pow_ne_zero 2 (Nat.ne_of_gt h.a₁_pos)),
      Nat.factorization_mul (by decide) (pow_ne_zero 2 (Nat.ne_of_gt hk_pos))] at hf
  simp only [Finsupp.coe_add, Pi.add_apply, hv5_sub, hv5_sum, add_zero,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2), zero_add,
    Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hf
  omega

set_option maxHeartbeats 600000 in
private lemma pp_e_ge_two (h : IsSolution a a a₃ b b b₃)
    (hd_eq : numDigits a = numDigits b + 1)
    (hm₃_le : numDigits b₃ ≤ numDigits a₃) :
    2 ≤ numDigits b := by
  by_contra hlt
  have he1 : numDigits b = 1 := by have := one_le_numDigits h.b₁_pos; omega
  have hd2 : numDigits a = 2 := by omega
  set m₃ := numDigits b₃
  set n₃ := numDigits a₃
  set s₃ := n₃ - m₃
  have ha_lo : 10 ≤ a := by
    have := ten_pow_pred_le_of_pos h.a₁_pos; rw [hd2] at this; exact this
  have hb_le9 : b ≤ 9 := by
    have := lt_ten_pow_numDigits b; rw [he1] at this; omega
  have hA_eq : concat3 a a a₃ = a * 101 * 10 ^ n₃ + a₃ := by
    rw [concat3_eq, hd2, pow_add]; ring
  have hB_eq : concat3 b b b₃ = b * 11 * 10 ^ m₃ + b₃ := by
    rw [concat3_eq, he1, pow_add]; ring
  set x : ℚ := (a : ℚ) / b
  set X : ℚ := (a₃ : ℚ) / b₃
  set Y : ℚ := (concat3 a a a₃ : ℚ) / concat3 b b b₃
  have hx_pos : 0 < x := by have := h.a₁_pos; have := h.b₁_pos; positivity
  have hX_pos : 0 < X := by have := h.a₃_pos; have := h.b₃_pos; positivity
  have hYsq : (Y / x) ^ 2 = 2 + (X / x) ^ 2 := by
    have h1 : Y ^ 2 = 2 * x ^ 2 + X ^ 2 := by have := h.eq_rat; linarith
    field_simp; linarith
  -- Y / x > (101 / 12) * 10^s₃
  have hYx_lb1 : ((101 : ℚ) / 12) * (10 : ℚ) ^ s₃ < Y / x := by
    have hB_lt : (concat3 b b b₃ : ℚ) < (b : ℚ) * 12 * (10 : ℚ) ^ m₃ := by
      have hB_q : (concat3 b b b₃ : ℚ) = (b : ℚ) * 11 * (10 : ℚ) ^ m₃ + (b₃ : ℚ) := by
        exact_mod_cast hB_eq
      have hb₃_lt : (b₃ : ℚ) < (10 : ℚ) ^ m₃ := by exact_mod_cast lt_ten_pow_numDigits b₃
      have hb1 : (1 : ℚ) ≤ b := by exact_mod_cast h.b₁_pos
      have h10m : (0 : ℚ) < (10 : ℚ) ^ m₃ := by positivity
      nlinarith
    have hA_gt : (a : ℚ) * 101 * (10 : ℚ) ^ n₃ < (concat3 a a a₃ : ℚ) := by
      have hA_q : (concat3 a a a₃ : ℚ) = (a : ℚ) * 101 * (10 : ℚ) ^ n₃ + (a₃ : ℚ) := by
        exact_mod_cast hA_eq
      have ha₃_q : (0 : ℚ) < a₃ := by exact_mod_cast h.a₃_pos
      linarith
    have hpow : (10 : ℚ) ^ n₃ = (10 : ℚ) ^ m₃ * (10 : ℚ) ^ s₃ := by
      rw [← pow_add]; congr 1; omega
    have hYx_eq : Y / x = (concat3 a a a₃ : ℚ) * (b : ℚ) / ((concat3 b b b₃ : ℚ) * (a : ℚ)) := by
      dsimp [Y, x]; field_simp
    have hB_q : (0 : ℚ) < concat3 b b b₃ := by exact_mod_cast h.concat_b_pos
    have ha_q : (0 : ℚ) < a := by exact_mod_cast h.a₁_pos
    have hb_q : (0 : ℚ) < b := by exact_mod_cast h.b₁_pos
    rw [hYx_eq, lt_div_iff₀ (mul_pos hB_q ha_q)]
    have h10s : (0 : ℚ) < (10 : ℚ) ^ s₃ := by positivity
    calc ((101 : ℚ) / 12) * (10 : ℚ) ^ s₃ * ((concat3 b b b₃ : ℚ) * (a : ℚ))
        < ((101 : ℚ) / 12) * (10 : ℚ) ^ s₃ * (((b : ℚ) * 12 * (10 : ℚ) ^ m₃) * (a : ℚ)) := by gcongr
      _ = ((a : ℚ) * 101 * (10 : ℚ) ^ n₃) * (b : ℚ) := by rw [hpow]; ring
      _ < (concat3 a a a₃ : ℚ) * (b : ℚ) := by gcongr
  -- Hence X / x > 8 * 10^s₃, while X / x < b * 10^s₃ ⇒ b = 9!
  have h10s_ge1 : (1 : ℚ) ≤ (10 : ℚ) ^ s₃ := by
    exact_mod_cast (Nat.one_le_pow s₃ 10 (by decide))
  have hXx_gt8 : (8 : ℚ) * (10 : ℚ) ^ s₃ < X / x := by
    have h1 : ((101 : ℚ) / 12 * (10 : ℚ) ^ s₃) ^ 2 < (Y / x) ^ 2 := by nlinarith
    have h2 : (8 * (10 : ℚ) ^ s₃) ^ 2 < (X / x) ^ 2 := by nlinarith
    nlinarith [div_pos hX_pos hx_pos]
  have hXx_lt_b : X / x < (b : ℚ) * (10 : ℚ) ^ s₃ := by
    have hXx_eq : X / x = (a₃ : ℚ) * (b : ℚ) / ((b₃ : ℚ) * (a : ℚ)) := by
      dsimp [X, x]; field_simp
    have ha_q : (0 : ℚ) < a := by exact_mod_cast h.a₁_pos
    have hb₃_q : (0 : ℚ) < b₃ := by exact_mod_cast h.b₃_pos
    have ha₃_hi : (a₃ : ℚ) < (10 : ℚ) ^ n₃ := by exact_mod_cast lt_ten_pow_numDigits a₃
    have hb₃_lo : (10 : ℚ) ^ (m₃ - 1) ≤ b₃ := by exact_mod_cast ten_pow_pred_le_of_pos h.b₃_pos
    have ha_qlo : (10 : ℚ) ≤ a := by exact_mod_cast ha_lo
    have hpow : (10 : ℚ) ^ n₃ = (10 : ℚ) ^ (m₃ - 1) * 10 * (10 : ℚ) ^ s₃ := by
      have hm1 : 1 ≤ m₃ := one_le_numDigits h.b₃_pos
      calc (10 : ℚ) ^ n₃ = (10 : ℚ) ^ ((m₃ - 1) + 1 + s₃) := by congr 1; omega
        _ = (10 : ℚ) ^ (m₃ - 1) * 10 * (10 : ℚ) ^ s₃ := by rw [pow_add, pow_add, pow_one]
    rw [hXx_eq, div_lt_iff₀ (mul_pos hb₃_q ha_q)]
    have hb_q : (0 : ℚ) < b := by exact_mod_cast h.b₁_pos
    have h10s_pos : (0 : ℚ) < (10 : ℚ) ^ s₃ := by positivity
    have h1 : (a₃ : ℚ) * (b : ℚ) < (10 : ℚ) ^ n₃ * (b : ℚ) := by nlinarith
    have h2 : (10 : ℚ) ^ (m₃ - 1) * 10 ≤ (b₃ : ℚ) * (a : ℚ) := by nlinarith
    calc (a₃ : ℚ) * (b : ℚ) < (10 : ℚ) ^ n₃ * (b : ℚ) := h1
      _ = (b : ℚ) * (10 : ℚ) ^ s₃ * ((10 : ℚ) ^ (m₃ - 1) * 10) := by rw [hpow]; ring
      _ ≤ (b : ℚ) * (10 : ℚ) ^ s₃ * ((b₃ : ℚ) * (a : ℚ)) := by gcongr
  have hb9 : b = 9 := by
    have : (8 : ℚ) < (b : ℚ) := by nlinarith
    have : 8 < b := by exact_mod_cast this
    omega
  -- Now with b = 9, Y / x > (909 / 100) * 10^s₃
  have hYx_lb2 : ((909 : ℚ) / 100) * (10 : ℚ) ^ s₃ < Y / x := by
    have hB_lt : (concat3 b b b₃ : ℚ) < (100 : ℚ) * (10 : ℚ) ^ m₃ := by
      have hB_q : (concat3 b b b₃ : ℚ) = (99 : ℚ) * (10 : ℚ) ^ m₃ + (b₃ : ℚ) := by
        rw [hB_eq, hb9]; push_cast; ring
      have hb₃_lt : (b₃ : ℚ) < (10 : ℚ) ^ m₃ := by exact_mod_cast lt_ten_pow_numDigits b₃
      linarith
    have hA_gt : (a : ℚ) * 101 * (10 : ℚ) ^ n₃ < (concat3 a a a₃ : ℚ) := by
      have hA_q : (concat3 a a a₃ : ℚ) = (a : ℚ) * 101 * (10 : ℚ) ^ n₃ + (a₃ : ℚ) := by
        exact_mod_cast hA_eq
      have ha₃_q : (0 : ℚ) < a₃ := by exact_mod_cast h.a₃_pos
      linarith
    have hpow : (10 : ℚ) ^ n₃ = (10 : ℚ) ^ m₃ * (10 : ℚ) ^ s₃ := by
      rw [← pow_add]; congr 1; omega
    have hYx_eq : Y / x = (concat3 a a a₃ : ℚ) * 9 / ((concat3 b b b₃ : ℚ) * (a : ℚ)) := by
      dsimp [Y, x]; rw [hb9]; push_cast; field_simp
    have hB_q : (0 : ℚ) < concat3 b b b₃ := by exact_mod_cast h.concat_b_pos
    have ha_q : (0 : ℚ) < a := by exact_mod_cast h.a₁_pos
    rw [hYx_eq, lt_div_iff₀ (mul_pos hB_q ha_q)]
    have h10s : (0 : ℚ) < (10 : ℚ) ^ s₃ := by positivity
    calc ((909 : ℚ) / 100) * (10 : ℚ) ^ s₃ * ((concat3 b b b₃ : ℚ) * (a : ℚ))
        < ((909 : ℚ) / 100) * (10 : ℚ) ^ s₃ * ((100 * (10 : ℚ) ^ m₃) * (a : ℚ)) := by gcongr
      _ = ((a : ℚ) * 101 * (10 : ℚ) ^ n₃) * 9 := by rw [hpow]; ring
      _ < (concat3 a a a₃ : ℚ) * 9 := by gcongr
  -- Rule out s₃ ≥ 1: (909/100)^2 - 9^2 = 1.6281 > 2/100
  have hs3_zero : s₃ = 0 := by
    by_contra hs_ne
    have h10s : (10 : ℚ) ≤ (10 : ℚ) ^ s₃ := by
      exact_mod_cast (show 10 ^ 1 ≤ 10 ^ s₃ from Nat.pow_le_pow_right (by decide) (by omega))
    have h1 : ((909 : ℚ) / 100 * (10 : ℚ) ^ s₃) ^ 2 < (Y / x) ^ 2 := by nlinarith
    have h2 : (X / x) ^ 2 < (9 * (10 : ℚ) ^ s₃) ^ 2 := by
      rw [hb9] at hXx_lt_b; push_cast at hXx_lt_b; nlinarith [div_pos hX_pos hx_pos]
    nlinarith
  -- At s₃ = 0: X / x > 897 / 100, forcing a = 10
  have hXx_gt897 : (897 : ℚ) / 100 < X / x := by
    rw [hs3_zero, pow_zero, mul_one] at hYx_lb2
    have h1 : ((909 : ℚ) / 100) ^ 2 < (Y / x) ^ 2 := by nlinarith
    nlinarith [div_pos hX_pos hx_pos]
  have ha10 : a = 10 := by
    by_contra hne
    have ha11 : (11 : ℚ) ≤ a := by exact_mod_cast (show 11 ≤ a by omega)
    have hXx_eq : X / x = (a₃ : ℚ) * 9 / ((b₃ : ℚ) * (a : ℚ)) := by
      dsimp [X, x]; rw [hb9]; push_cast; field_simp
    have ha_q : (0 : ℚ) < a := by exact_mod_cast h.a₁_pos
    have hb₃_q : (0 : ℚ) < b₃ := by exact_mod_cast h.b₃_pos
    have ha₃_hi : (a₃ : ℚ) < (10 : ℚ) ^ m₃ := by
      have : n₃ = m₃ := by omega
      rw [← this]; exact_mod_cast lt_ten_pow_numDigits a₃
    have hb₃_lo : (10 : ℚ) ^ (m₃ - 1) ≤ b₃ := by exact_mod_cast ten_pow_pred_le_of_pos h.b₃_pos
    have h10m : (10 : ℚ) ^ m₃ = (10 : ℚ) ^ (m₃ - 1) * 10 := by
      have hm1 : 1 ≤ m₃ := one_le_numDigits h.b₃_pos
      conv_lhs => rw [show m₃ = (m₃ - 1) + 1 by omega, pow_succ]
    have hlt11 : X / x < (90 : ℚ) / 11 := by
      rw [hXx_eq, div_lt_iff₀ (mul_pos hb₃_q ha_q)]
      nlinarith
    linarith
  -- Now b = 9, a = 10, s₃ = 0, b₃ = 9 * k, k ∣ 11 * 10^m₃
  obtain ⟨hb_dvd, hk_dvd, _⟩ := proportional_prefix_b_dvd_b3 h
  set k := b₃ / b
  have hb₃_eq : 9 * k = b₃ := by rw [← hb9]; exact Nat.mul_div_cancel' hb_dvd
  have hk_dvd11 : k ∣ 11 * 10 ^ m₃ := by simpa [he1] using hk_dvd
  have hk_pos : 0 < k := by have := h.b₃_pos; omega
  -- If m₃ = 1: b₃ = 9 * k < 10 ⇒ k = 1 ⇒ b₁ = b₂ = b₃ = 9, impossible by not_all_denoms_eq
  by_cases hm1 : m₃ = 1
  · have hb3_lt : b₃ < 10 := by
      have hlt' : b₃ < 10 ^ m₃ := lt_ten_pow_numDigits b₃
      rw [hm1] at hlt'; exact hlt'
    have hk1 : k = 1 := by omega
    have hb3_9 : b₃ = 9 := by omega
    exact h.not_all_denoms_eq ⟨rfl, by omega⟩
  -- For m₃ ≥ 2: 10^(m₃ - 2) < k and 897 * k < 1000 * 10^(m₃ - 2) (so 10 * k < 12 * 10^(m₃ - 2))
  have hm_ge2 : 2 ≤ m₃ := by have := one_le_numDigits h.b₃_pos; omega
  have hk_lo : 10 ^ (m₃ - 2) < k := by
    have hb3_lo : 10 ^ (m₃ - 1) ≤ 9 * k := by rw [hb₃_eq]; exact ten_pow_pred_le_of_pos h.b₃_pos
    have hpow : 10 ^ (m₃ - 1) = 10 * 10 ^ (m₃ - 2) := by
      conv_lhs => rw [show m₃ - 1 = (m₃ - 2) + 1 by omega, pow_succ, mul_comm]
    rw [hpow] at hb3_lo; omega
  have hk_hi_897 : 897 * k < 1000 * 10 ^ (m₃ - 2) := by
    have hXx_eq : X / x = (a₃ : ℚ) / (10 * (k : ℚ)) := by
      dsimp [X, x]; rw [hb9, ha10, ← hb₃_eq]; push_cast; field_simp
    have ha₃_hi : (a₃ : ℚ) < (10 : ℚ) ^ m₃ := by
      have : n₃ = m₃ := by omega
      rw [← this]; exact_mod_cast lt_ten_pow_numDigits a₃
    have hpow : (10 : ℚ) ^ m₃ = 100 * (10 : ℚ) ^ (m₃ - 2) := by
      calc (10 : ℚ) ^ m₃ = (10 : ℚ) ^ ((m₃ - 2) + 2) := by congr 1; omega
        _ = 100 * (10 : ℚ) ^ (m₃ - 2) := by rw [pow_add]; norm_num; ring
    have hq : (897 : ℚ) * (k : ℚ) < 1000 * (10 : ℚ) ^ (m₃ - 2) := by
      rw [hXx_eq, lt_div_iff₀ (by positivity : (0 : ℚ) < 10 * k)] at hXx_gt897
      nlinarith
    exact_mod_cast hq
  by_cases hm2 : m₃ = 2
  · rw [hm2] at hk_lo hk_hi_897; omega
  by_cases hm3 : m₃ = 3
  · rw [hm3] at hk_lo hk_hi_897
    have hk11 : k = 11 := by omega
    have hb3_99 : b₃ = 99 := by omega
    have hf2 := h.f2_odd_tail_universal (by rw [hb3_99]; exact ⟨49, by norm_num⟩)
    have hpart4 := hf2.2.2.2.1 (by omega) (by omega)
    have hodd3 : Odd m₃ := by rw [hm3]; exact ⟨1, by norm_num⟩
    have hne := (hpart4.2.2 hodd3).1
    exact hne rfl
  -- Now m₃ ≥ 4: v₅(k) ≠ m₃ by pp_five_adic_not_m3
  have hm_ge4 : 4 ≤ m₃ := by omega
  have hv5_ne : k.factorization 5 ≠ m₃ := by
    have hlo' : 10 ^ (numDigits b₃ - 1 - numDigits b) < b₃ / b := by
      change 10 ^ (m₃ - 1 - numDigits b) < k
      rw [he1, show m₃ - 1 - 1 = m₃ - 2 by omega]; exact hk_lo
    have hhi' : 10 * (b₃ / b) < 12 * 10 ^ (numDigits b₃ - 1 - numDigits b) := by
      change 10 * k < 12 * 10 ^ (m₃ - 1 - numDigits b)
      rw [he1, show m₃ - 1 - 1 = m₃ - 2 by omega]; omega
    exact pp_five_adic_not_m3 h (by omega) hd_eq hm₃_le hlo' hhi' (by omega)
  have hv5_le : 3 * k.factorization 5 ≤ m₃ := by
    by_cases hv0 : k.factorization 5 = 0
    · omega
    · have hpin := pp_five_adic_pin h hm₃_le hv5_ne (by change 1 ≤ k.factorization 5; omega)
      change m₃ = 3 * k.factorization 5 + 2 * a.factorization 5 at hpin
      omega
  -- Also v₂(k) ≤ m₃ - 1 by F1a (or 0 if v₂(k) = 0)
  have hv2_le : k.factorization 2 ≤ m₃ - 1 := by
    by_cases hv0 : k.factorization 2 = 0
    · omega
    · have hdom2 : max (b.factorization 2) (b.factorization 2) < b₃.factorization 2 := by
        rw [← hb₃_eq, hb9, Nat.factorization_mul (by decide) (Nat.ne_of_gt hk_pos)]
        simp; omega
      have hf1a := h.f1a_dyadic_shift_bound hdom2
      have hC_odd : (prefixQ b b).factorization 2 = 0 := by
        unfold prefixQ; rw [concat2_eq, he1, hb9]
        exact Nat.factorization_eq_zero_of_not_dvd (by decide)
      rw [hC_odd, ← hb₃_eq, Nat.factorization_mul (by decide) (Nat.ne_of_gt hk_pos)] at hf1a
      simp only [Finsupp.coe_add, Pi.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 9), zero_add] at hf1a
      have hm3_eq : numDigits (9 * k) = m₃ := by rw [hb₃_eq]
      omega
  -- Since k ∣ 11 * 10^m₃, k ≤ 11 * 2^(m₃ - 1) * 5^(m₃ / 3)
  have hk_le : k ≤ 11 * 2 ^ (m₃ - 1) * 5 ^ (m₃ / 3) := by
    have hd_all : k ∣ 11 * 2 ^ (m₃ - 1) * 5 ^ (m₃ / 3) := by
      rw [← Nat.factorization_le_iff_dvd (Nat.ne_of_gt hk_pos) (by positivity)]
      intro p
      have hkp := (Nat.factorization_le_iff_dvd (Nat.ne_of_gt hk_pos) (by positivity)).mpr hk_dvd11 p
      rw [Nat.factorization_mul (by decide) (by positivity),
          show (10 : ℕ) ^ m₃ = 2 ^ m₃ * 5 ^ m₃ by rw [← mul_pow]; norm_num,
          Nat.factorization_mul (by positivity) (by positivity)] at hkp
      rw [Nat.factorization_mul (by positivity) (by positivity),
          Nat.factorization_mul (by decide) (by positivity)]
      simp only [Finsupp.coe_add, Pi.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two,
        Nat.Prime.factorization_pow (by decide : Nat.Prime 5),
        Finsupp.single_apply] at hkp ⊢
      by_cases hp2 : p = 2
      · subst hp2; simp only [ite_true, show (5 : ℕ) ≠ 2 by decide, ite_false]; omega
      · by_cases hp5 : p = 5
        · subst hp5; simp only [ite_true, show (2 : ℕ) ≠ 5 by decide, ite_false]; omega
        · simp only [Ne.symm hp2, Ne.symm hp5, ite_false, add_zero] at hkp ⊢
          exact hkp
    exact Nat.le_of_dvd (by positivity) hd_all
  -- 10^(m₃ - 2) < 11 * 2^(m₃ - 1) * 5^(m₃ / 3) ⇒ m₃ ≤ 5
  have hm_le5 : m₃ ≤ 5 := by
    by_contra hgt
    have h6 : 6 ≤ m₃ := by omega
    have hlt1 : 10 ^ (m₃ - 2) < 11 * 2 ^ (m₃ - 1) * 5 ^ (m₃ / 3) := lt_of_lt_of_le hk_lo hk_le
    have h10 : 10 ^ (m₃ - 2) = 2 ^ (m₃ - 2) * 5 ^ (m₃ - 2) := by rw [← mul_pow]; norm_num
    have h2 : 2 ^ (m₃ - 1) = 2 ^ (m₃ - 2) * 2 := by
      conv_lhs => rw [show m₃ - 1 = (m₃ - 2) + 1 by omega, pow_succ]
    rw [h10, h2] at hlt1
    have h5lt : 5 ^ (m₃ - 2) < 22 * 5 ^ (m₃ / 3) := by
      have : 2 ^ (m₃ - 2) * 5 ^ (m₃ - 2) < 2 ^ (m₃ - 2) * (22 * 5 ^ (m₃ / 3)) := by linarith
      exact Nat.lt_of_mul_lt_mul_left this
    have hcube : (5 ^ (m₃ - 2)) ^ 3 < (22 * 5 ^ (m₃ / 3)) ^ 3 := Nat.pow_lt_pow_left h5lt (by decide)
    have h3m : 3 * (m₃ / 3) ≤ m₃ := Nat.mul_div_le m₃ 3
    have h5_ge : 5 ^ (2 * m₃ - 6) * 5 ^ m₃ = (5 ^ (m₃ - 2)) ^ 3 := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have h5_le : (5 ^ (m₃ / 3)) ^ 3 ≤ 5 ^ m₃ := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [mul_pow] at hcube
    have h5_lt_223 : 5 ^ (2 * m₃ - 6) < 22 ^ 3 := by
      have : 5 ^ (2 * m₃ - 6) * 5 ^ m₃ < 22 ^ 3 * 5 ^ m₃ := by nlinarith
      exact Nat.lt_of_mul_lt_mul_right this
    have h5_6 : 5 ^ 6 ≤ 5 ^ (2 * m₃ - 6) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  -- Check m₃ ∈ {4, 5}
  rcases (show m₃ = 4 ∨ m₃ = 5 by omega) with hm4 | hm5
  · rw [hm4] at hk_lo hk_hi_897 hk_dvd11
    have hk_lo1 : 100 < k := by omega
    have hk_hi1 : k ≤ 111 := by omega
    have hk110 : k = 110 := by
      have hd : k ∣ 110000 := hk_dvd11
      interval_cases k <;> first | rfl | norm_num at hd
    have hv5_1 : k.factorization 5 = 1 := by
      rw [hk110, show (110 : ℕ) = 5 * 22 by decide, Nat.factorization_mul (by decide) (by decide)]
      simp [Nat.Prime.factorization_self (by decide : Nat.Prime 5),
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 22)]
    have hpin := pp_five_adic_pin h hm₃_le hv5_ne (by change 1 ≤ k.factorization 5; omega)
    change m₃ = 3 * k.factorization 5 + 2 * a.factorization 5 at hpin
    have hva_1 : a.factorization 5 = 1 := by
      rw [ha10, show (10 : ℕ) = 5 * 2 by decide, Nat.factorization_mul (by decide) (by decide)]
      simp [Nat.Prime.factorization_self (by decide : Nat.Prime 5),
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2)]
    omega
  · rw [hm5] at hk_lo hk_hi_897 hk_dvd11
    have hk_range : 1000 < k ∧ k ≤ 1114 := by omega
    have hk1100 : k = 1100 := by
      have h11 : 11 ∣ k := by
        by_contra h11n
        have hcop11 : Nat.Coprime k 11 := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h11n |>.symm
        have hd10 : k ∣ 10 ^ 5 := hcop11.dvd_of_dvd_mul_left hk_dvd11
        rcases hd10 with ⟨q, hq⟩
        have hq_lo : 90 ≤ q := by nlinarith
        have hq_hi : q ≤ 99 := by nlinarith
        interval_cases q <;> omega
      rcases h11 with ⟨q, hq⟩
      have hq_lo1 : 91 ≤ q := by omega
      have hq_hi1 : q ≤ 101 := by omega
      have hq_dvd : q ∣ 100000 := by
        rw [hq] at hk_dvd11; exact (mul_dvd_mul_iff_left (by decide : 11 ≠ 0)).mp hk_dvd11
      have hq100 : q = 100 := by
        interval_cases q <;> first | rfl | norm_num at hq_dvd
      omega
    have hv5_2 : k.factorization 5 = 2 := by
      rw [hk1100, show (1100 : ℕ) = 5 * (5 * 44) by decide,
        Nat.factorization_mul (by decide) (by decide),
        Nat.factorization_mul (by decide) (by decide)]
      simp [Nat.Prime.factorization_self (by decide : Nat.Prime 5),
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 44)]
    omega

private lemma pp_deltaDec_red (b k e m₃ s₃ : ℕ) :
    ((b : ℤ) * (10 : ℤ) ^ (e + 1 + (m₃ + s₃))) ^ 2 +
      ((b : ℤ) * (10 : ℤ) ^ (m₃ + s₃)) ^ 2 + ((b : ℤ) * (k : ℤ)) ^ 2 -
      ((b : ℤ) * (10 : ℤ) ^ (e + m₃) + (b : ℤ) * (10 : ℤ) ^ m₃ + (b : ℤ) * (k : ℤ)) ^ 2 =
    (b : ℤ) ^ 2 *
      ((10 : ℤ) ^ (2 * m₃) * ((10 : ℤ) ^ (2 * s₃) * ((10 : ℤ) ^ (2 * e + 2) + 1) - ((10 : ℤ) ^ e + 1) ^ 2) -
        2 * (k : ℤ) * ((10 : ℤ) ^ e + 1) * (10 : ℤ) ^ m₃) := by
  have hp1 : (10 : ℤ) ^ (e + 1 + (m₃ + s₃)) = (10 : ℤ) ^ (e + 1) * (10 : ℤ) ^ m₃ * (10 : ℤ) ^ s₃ := by
    rw [pow_add, pow_add]; ring
  have hp2 : (10 : ℤ) ^ (m₃ + s₃) = (10 : ℤ) ^ m₃ * (10 : ℤ) ^ s₃ := by rw [pow_add]
  have hp3 : (10 : ℤ) ^ (e + m₃) = (10 : ℤ) ^ e * (10 : ℤ) ^ m₃ := by rw [pow_add]
  have hp4 : (10 : ℤ) ^ (2 * m₃) = ((10 : ℤ) ^ m₃) ^ 2 := by rw [← pow_mul, mul_comm]
  have hp5 : (10 : ℤ) ^ (2 * s₃) = ((10 : ℤ) ^ s₃) ^ 2 := by rw [← pow_mul, mul_comm]
  have hp6 : (10 : ℤ) ^ (2 * e + 2) = ((10 : ℤ) ^ (e + 1)) ^ 2 := by
    rw [← pow_mul]; congr 1; omega
  rw [hp1, hp2, hp3, hp4, hp5, hp6]; ring

/-! ### Theorem P3(3)–(4): Full Structural Collapse, `p`-adic/Mod-9 Locks, & Unconditional `odd(k) % 4 = 3` -/

private lemma pp_odd_k_mod4_eq3 {a a₃ b b₃ : ℕ} (h : IsSolution a a a₃ b b b₃)
    (hd_eq : numDigits a = numDigits b + 1)
    (hm₃_le : numDigits b₃ ≤ numDigits a₃)
    (he_ge2 : 2 ≤ numDigits b)
    (hm₃_ge : numDigits b + 3 ≤ numDigits b₃)
    (hb_dvd : b ∣ b₃)
    (hk_dvd : (b₃ / b) ∣ (10 ^ numDigits b + 1) * 10 ^ numDigits b₃)
    (h2_trich :
      ((b₃ / b).factorization 2 = 0 ∧ Odd b ∧ Even (numDigits b₃)) ∨
      (1 ≤ (b₃ / b).factorization 2 ∧ (b₃ / b).factorization 2 ≤ numDigits b₃ / 3 ∧
        numDigits b₃ = 3 * (b₃ / b).factorization 2 + 2 * a.factorization 2) ∨
      ((b₃ / b).factorization 2 = numDigits b₃ - 1 ∧
        numDigits b₃ + (numDigits a₃ - numDigits b₃) ≤
          ((10 ^ numDigits b + 1) * 10 ^ numDigits b₃ / (b₃ / b) + 2).factorization 2)) :
    ((b₃ / b) / 2 ^ (b₃ / b).factorization 2) % 4 = 3 := by
  set e := numDigits b
  set m₃ := numDigits b₃
  set n₃ := numDigits a₃
  set s₃ := n₃ - m₃
  set k := b₃ / b
  have hb₃_eq : b * k = b₃ := Nat.mul_div_cancel' hb_dvd
  have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd h.b₃_pos hb_dvd) h.b₁_pos
  by_cases hvm1 : k.factorization 2 = m₃ - 1
  · have hv2_t2 : m₃ + s₃ ≤ ((10 ^ e + 1) * 10 ^ m₃ / k + 2).factorization 2 := by
      rcases h2_trich with ⟨h0, _, _⟩ | ⟨_, hle, _⟩ | ⟨_, hge⟩
      · omega
      · omega
      · exact hge
    set k_odd := k / 2 ^ (m₃ - 1)
    have hk_eq_odd : k = 2 ^ (m₃ - 1) * k_odd := by
      have hd : 2 ^ (m₃ - 1) ∣ k := by rw [← hvm1]; exact Nat.ordProj_dvd k 2
      exact (Nat.mul_div_cancel' hd).symm
    set t := (10 ^ e + 1) * 10 ^ m₃ / k
    have ht_mul : k * t = (10 ^ e + 1) * 10 ^ m₃ := Nat.mul_div_cancel' hk_dvd
    have hkt_red : k_odd * (t + 2) = 2 * ((10 ^ e + 1) * 5 ^ m₃ + k_odd) := by
      have h1 : 2 ^ (m₃ - 1) * (k_odd * t) = 2 ^ (m₃ - 1) * (2 * ((10 ^ e + 1) * 5 ^ m₃)) := by
        have h2m : 2 ^ m₃ = 2 ^ (m₃ - 1) * 2 := by
          conv_lhs => rw [show m₃ = (m₃ - 1) + 1 by omega, pow_succ]
        calc 2 ^ (m₃ - 1) * (k_odd * t) = k * t := by rw [hk_eq_odd]; ring
          _ = (10 ^ e + 1) * (2 ^ m₃ * 5 ^ m₃) := by rw [ht_mul, ← mul_pow]; norm_num
          _ = 2 ^ (m₃ - 1) * (2 * ((10 ^ e + 1) * 5 ^ m₃)) := by rw [h2m]; ring
      have h2 : k_odd * t = 2 * ((10 ^ e + 1) * 5 ^ m₃) :=
        mul_left_cancel₀ (by positivity) h1
      linarith
    have h8_dvd_t2 : 8 ∣ t + 2 := by
      have ht2_ne : t + 2 ≠ 0 := by positivity
      have h23 : 2 ^ 3 ∣ t + 2 := (Nat.prime_two.pow_dvd_iff_le_factorization ht2_ne).mpr (by omega)
      simpa using h23
    have h8_dvd_rhs : 8 ∣ 2 * ((10 ^ e + 1) * 5 ^ m₃ + k_odd) := by
      rw [← hkt_red]; exact dvd_mul_of_dvd_right h8_dvd_t2 k_odd
    have h4_dvd : 4 ∣ (10 ^ e + 1) * 5 ^ m₃ + k_odd := by
      rcases h8_dvd_rhs with ⟨q, hq⟩; exact ⟨q, by omega⟩
    have hmod0 : ((10 ^ e + 1) * 5 ^ m₃ + k_odd) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4_dvd
    rw [Nat.add_mod, Nat.mul_mod, pp_ten_pow_add_one_mod4 he_ge2, pp_five_pow_mod4] at hmod0
    rw [hvm1]; omega
  · have hv2_le3 : k.factorization 2 ≤ m₃ - 3 := by
      rcases h2_trich with ⟨h0, _, _⟩ | ⟨_, hle, _⟩ | ⟨heq, _⟩
      · omega
      · omega
      · exact absurd heq hvm1
    set v := k.factorization 2
    set k_odd := k / 2 ^ v
    have hk_eq_odd : k = 2 ^ v * k_odd := (Nat.mul_div_cancel' (Nat.ordProj_dvd k 2)).symm
    have hk_odd_odd : k_odd % 2 = 1 := pp_oddPart_odd (Nat.ne_of_gt hk_pos)
    set D_red : ℤ :=
      (10 : ℤ) ^ (2 * m₃) * ((10 : ℤ) ^ (2 * s₃) * ((10 : ℤ) ^ (2 * e + 2) + 1) - ((10 : ℤ) ^ e + 1) ^ 2) -
      2 * (k : ℤ) * ((10 : ℤ) ^ e + 1) * (10 : ℤ) ^ m₃
    have hdd_eq : deltaDec a a₃ b b b₃ = (b : ℤ) ^ 2 * D_red := by
      unfold deltaDec
      rw [concat3_eq, hd_eq]
      change ((b * 10 ^ (e + 1 + n₃) : ℕ) : ℤ) ^ 2 + ((b * 10 ^ n₃ : ℕ) : ℤ) ^ 2 + (b₃ : ℤ) ^ 2 -
          ((b * 10 ^ (e + m₃) + b * 10 ^ m₃ + b₃ : ℕ) : ℤ) ^ 2 = (b : ℤ) ^ 2 * D_red
      rw [show n₃ = m₃ + s₃ by omega, ← hb₃_eq]
      push_cast
      exact pp_deltaDec_red b k e m₃ s₃
    have hD_nonneg : 0 ≤ D_red := by
      have hnn := h.deltaDec_nonneg
      rw [hdd_eq] at hnn
      have hb2 : (0 : ℤ) < (b : ℤ) ^ 2 := by have := h.b₁_pos; positivity
      exact nonneg_of_mul_nonneg_right hnn hb2
    have hD_factor : D_red = (2 : ℤ) ^ (m₃ + 1 + v) *
        ((2 : ℤ) ^ (m₃ - 1 - v) * (5 : ℤ) ^ (2 * m₃) *
          ((10 : ℤ) ^ (2 * s₃) * ((10 : ℤ) ^ (2 * e + 2) + 1) - ((10 : ℤ) ^ e + 1) ^ 2) -
         (k_odd : ℤ) * ((10 : ℤ) ^ e + 1) * (5 : ℤ) ^ m₃) := by
      have h10_2m : (10 : ℤ) ^ (2 * m₃) = (2 : ℤ) ^ (m₃ + 1 + v) * (2 : ℤ) ^ (m₃ - 1 - v) * (5 : ℤ) ^ (2 * m₃) := by
        rw [← pow_add, show (m₃ + 1 + v) + (m₃ - 1 - v) = 2 * m₃ by omega, ← mul_pow]; norm_num
      have h2k10 : 2 * (k : ℤ) * (10 : ℤ) ^ m₃ = (2 : ℤ) ^ (m₃ + 1 + v) * (k_odd : ℤ) * (5 : ℤ) ^ m₃ := by
        have hk_z : (k : ℤ) = (2 : ℤ) ^ v * (k_odd : ℤ) := by exact_mod_cast hk_eq_odd
        have h10m : (10 : ℤ) ^ m₃ = (2 : ℤ) ^ m₃ * (5 : ℤ) ^ m₃ := by rw [← mul_pow]; norm_num
        rw [hk_z, h10m, show (2 : ℤ) ^ (m₃ + 1 + v) = 2 * (2 : ℤ) ^ v * (2 : ℤ) ^ m₃ by
          rw [← pow_succ', ← pow_add]; congr 1; omega]
        ring
      dsimp [D_red]
      calc (10 : ℤ) ^ (2 * m₃) * ((10 : ℤ) ^ (2 * s₃) * ((10 : ℤ) ^ (2 * e + 2) + 1) - ((10 : ℤ) ^ e + 1) ^ 2) -
            2 * (k : ℤ) * ((10 : ℤ) ^ e + 1) * (10 : ℤ) ^ m₃
          = (10 : ℤ) ^ (2 * m₃) * ((10 : ℤ) ^ (2 * s₃) * ((10 : ℤ) ^ (2 * e + 2) + 1) - ((10 : ℤ) ^ e + 1) ^ 2) -
            (2 * (k : ℤ) * (10 : ℤ) ^ m₃) * ((10 : ℤ) ^ e + 1) := by ring
        _ = _ := by rw [h10_2m, h2k10]; ring
    set M_odd : ℤ :=
      (2 : ℤ) ^ (m₃ - 1 - v) * (5 : ℤ) ^ (2 * m₃) *
        ((10 : ℤ) ^ (2 * s₃) * ((10 : ℤ) ^ (2 * e + 2) + 1) - ((10 : ℤ) ^ e + 1) ^ 2) -
      (k_odd : ℤ) * ((10 : ℤ) ^ e + 1) * (5 : ℤ) ^ m₃
    have hM_nonneg : 0 ≤ M_odd := by
      have h2pos : (0 : ℤ) < (2 : ℤ) ^ (m₃ + 1 + v) := by positivity
      rw [hD_factor] at hD_nonneg
      exact nonneg_of_mul_nonneg_right hD_nonneg h2pos
    have h4_dvd_first : (4 : ℤ) ∣ (2 : ℤ) ^ (m₃ - 1 - v) := by
      obtain ⟨r, hr⟩ : ∃ r, m₃ - 1 - v = r + 2 := ⟨m₃ - 3 - v, by omega⟩
      rw [hr, pow_add]; exact dvd_mul_of_dvd_right (by norm_num) _
    have hM_mod4 : M_odd % 4 = (-(k_odd : ℤ)) % 4 := by
      dsimp [M_odd]
      have h1 : ((2 : ℤ) ^ (m₃ - 1 - v) * (5 : ℤ) ^ (2 * m₃) *
          ((10 : ℤ) ^ (2 * s₃) * ((10 : ℤ) ^ (2 * e + 2) + 1) - ((10 : ℤ) ^ e + 1) ^ 2)) % 4 = 0 :=
        Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h4_dvd_first _) _)
      have h2 : (((10 : ℤ) ^ e + 1) * (5 : ℤ) ^ m₃) % 4 = 1 := by
        have hnat : ((10 ^ e + 1) * 5 ^ m₃) % 4 = 1 := by
          rw [Nat.mul_mod, pp_ten_pow_add_one_mod4 he_ge2, pp_five_pow_mod4]
        exact_mod_cast hnat
      have h3 : ((k_odd : ℤ) * ((10 : ℤ) ^ e + 1) * (5 : ℤ) ^ m₃) % 4 = (k_odd : ℤ) % 4 := by
        rw [mul_assoc, Int.mul_emod, h2, mul_one, Int.emod_emod]
      omega
    have hM_pos : 0 < M_odd := by
      have hodd_M : M_odd % 2 = 1 := by omega
      omega
    set Mn : ℕ := M_odd.toNat
    have hMn_cast : (Mn : ℤ) = M_odd := Int.toNat_of_nonneg (le_of_lt hM_pos)
    have hdd_ne : deltaDec a a₃ b b b₃ ≠ 0 := by
      rw [hdd_eq, hD_factor]; have := h.b₁_pos; positivity
    have hMn_mod4_eq1 : Mn % 4 = 1 := by
      have hdd_nat : (deltaDec a a₃ b b b₃).natAbs = b ^ 2 * 2 ^ (m₃ + 1 + v) * Mn := by
        apply Nat.cast_injective (R := ℤ)
        rw [Int.natAbs_of_nonneg h.deltaDec_nonneg, hdd_eq, hD_factor]
        push_cast; rw [hMn_cast]; ring
      have hMn_odd : Mn % 2 = 1 := by omega
      have hMn_ev : ∀ ℓ : ℕ, ℓ.Prime → ℓ % 4 = 3 → Even (Mn.factorization ℓ) := by
        intro ℓ hℓ hℓ3
        have hev := h.even_factorization_deltaDec hℓ hℓ3 hdd_ne
        rw [hdd_nat, Nat.factorization_mul (mul_ne_zero (pow_ne_zero 2 (Nat.ne_of_gt h.b₁_pos)) (by positivity)) (by omega),
            Nat.factorization_mul (pow_ne_zero 2 (Nat.ne_of_gt h.b₁_pos)) (by positivity)] at hev
        have hℓ_ne2 : ℓ ≠ 2 := by intro h2; omega
        simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_apply, if_neg (Ne.symm hℓ_ne2), add_zero] at hev
        rcases hev with ⟨r, hr⟩
        exact ⟨r - b.factorization ℓ, by omega⟩
      have hgen : ∀ n : ℕ, n % 2 = 1 → (∀ p : ℕ, p.Prime → p % 4 = 3 → Even (n.factorization p)) → n % 4 = 1 := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          intro hodd hev
          by_cases h1 : n = 1
          · subst h1; rfl
          · set p := n.minFac
            have hp : p.Prime := Nat.minFac_prime (by omega)
            have hp_dvd : p ∣ n := Nat.minFac_dvd n
            have hp_ne2 : p ≠ 2 := by intro h2; rw [h2] at hp_dvd; omega
            have hp_odd : p % 2 = 1 := by
              rcases Nat.mod_two_eq_zero_or_one p with h0 | h1'
              · exfalso
                exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
              · exact h1'
            rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with hp1 | hp3
            · set m := n / p
              have hpm : p * m = n := Nat.mul_div_cancel' hp_dvd
              have hm_lt : m < n := Nat.div_lt_self (by omega) hp.one_lt
              have hm_odd : m % 2 = 1 := by
                have : (p * m) % 2 = 1 := by rw [hpm]; exact hodd
                rw [Nat.mul_mod, hp_odd] at this; omega
              have hm_ev : ∀ q : ℕ, q.Prime → q % 4 = 3 → Even (m.factorization q) := by
                intro q hq hq3
                have hqp : q ≠ p := by omega
                have hfn := hev q hq hq3
                rw [← hpm, Nat.factorization_mul hp.ne_zero (by omega)] at hfn
                simp only [Finsupp.coe_add, Pi.add_apply, hp.factorization, Finsupp.single_apply,
                  if_neg (Ne.symm hqp), zero_add] at hfn
                exact hfn
              have hm1 := ih m hm_lt hm_odd hm_ev
              rw [← hpm, Nat.mul_mod, hp1, hm1]
            · have hv_pos : 1 ≤ n.factorization p :=
                (hp.dvd_iff_one_le_factorization (by omega)).mp hp_dvd
              have hv_ev := hev p hp hp3
              have hv_ge2 : 2 ≤ n.factorization p := by
                rcases hv_ev with ⟨r, hr⟩; omega
              have hp2_dvd : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization (by omega)).mpr hv_ge2
              set m := n / p ^ 2
              have hp2m : p ^ 2 * m = n := Nat.mul_div_cancel' hp2_dvd
              have hm_lt : m < n := Nat.div_lt_self (by omega) (by have := hp.one_lt; nlinarith)
              have hm_odd : m % 2 = 1 := by
                have : (p * (p * m)) % 2 = 1 := by rw [← mul_assoc, ← pow_two, hp2m]; exact hodd
                simp [Nat.mul_mod, hp_odd] at this; omega
              have hm_ev : ∀ q : ℕ, q.Prime → q % 4 = 3 → Even (m.factorization q) := by
                intro q hq hq3
                have hfn := hev q hq hq3
                rw [← hp2m, Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) (by omega)] at hfn
                simp only [Finsupp.coe_add, Pi.add_apply, hp.factorization_pow, Finsupp.single_apply] at hfn
                by_cases hqp : p = q
                · rw [if_pos hqp] at hfn
                  rcases hfn with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
                · rw [if_neg hqp, zero_add] at hfn; exact hfn
              have hm1 := ih m hm_lt hm_odd hm_ev
              have hp2_mod4 : p ^ 2 % 4 = 1 := by rw [pow_two, Nat.mul_mod, hp3]
              rw [← hp2m, Nat.mul_mod, hp2_mod4, hm1]
      exact hgen Mn hMn_odd hMn_ev
    omega

set_option maxHeartbeats 1200000 in
/-- **Theorem P3(3)–(4)**: Every Base-10 proportional-prefix solution `IsSolution a a a₃ b b b₃`
satisfies ALL of the following unconditional bounds and modular locks:
- `2 ≤ e`, `e + 3 ≤ m₃`, `2 * s₃ < e`, `97 * 10 ^ e < 100 * b`,
- `10 ^ (m₃ - 1 - e) < k` and `97 * k < 100 * 10 ^ (m₃ - 1 - e)`,
- `k.factorization 5 ≠ m₃`, `3 * k.factorization 5 ≤ m₃`, and `1 ≤ k.factorization 5 → m₃ = 3 * k.factorization 5 + 2 * a.factorization 5`,
- 2-adic trichotomy (`v₂(k) = 0 ⇒ Odd b ∧ Even m₃`, or `1 ≤ v₂(k) ≤ m₃ / 3 ∧ m₃ = 3 * v₂(k) + 2 * v₂(a)`,
  or `v₂(k) = m₃ - 1 ∧ m₃ + s₃ ≤ ((10 ^ e + 1) * 10 ^ m₃ / k + 2).factorization 2`),
- `10 * m₃ ≤ 43 * e + 17` and (`v₂(k) ≠ m₃ - 1 → m₃ ≤ 3 * e + 1`),
- `k % 9 ≠ 1 ∧ k % 9 ≠ 7`,
- **Unconditional Mod-4 lock**: `(k / 2 ^ k.factorization 2) % 4 = 3` ALWAYS! -/
theorem proportional_prefix_padic_and_odd_k_mod4 (h : IsSolution a a a₃ b b b₃) :
    let e := numDigits b
    let m₃ := numDigits b₃
    let n₃ := numDigits a₃
    let s₃ := n₃ - m₃
    let k := b₃ / b
    2 ≤ e ∧
    e + 3 ≤ m₃ ∧
    2 * s₃ < e ∧
    97 * 10 ^ e < 100 * b ∧
    10 ^ (m₃ - 1 - e) < k ∧
    97 * k < 100 * 10 ^ (m₃ - 1 - e) ∧
    (k.factorization 5 ≠ m₃ ∧ 3 * k.factorization 5 ≤ m₃ ∧
      (1 ≤ k.factorization 5 → m₃ = 3 * k.factorization 5 + 2 * a.factorization 5)) ∧
    ((k.factorization 2 = 0 ∧ Odd b ∧ Even m₃) ∨
     (1 ≤ k.factorization 2 ∧ k.factorization 2 ≤ m₃ / 3 ∧
        m₃ = 3 * k.factorization 2 + 2 * a.factorization 2) ∨
     (k.factorization 2 = m₃ - 1 ∧
        m₃ + s₃ ≤ ((10 ^ e + 1) * 10 ^ m₃ / k + 2).factorization 2)) ∧
    10 * m₃ ≤ 43 * e + 17 ∧
    (k.factorization 2 ≠ m₃ - 1 → m₃ ≤ 3 * e + 1) ∧
    (k % 9 ≠ 1 ∧ k % 9 ≠ 7) ∧
    (k / 2 ^ k.factorization 2) % 4 = 3 := by
  intro e m₃ n₃ s₃ k
  obtain ⟨hd_eq, hm₃_le⟩ := proportional_prefix_d_eq_e_add_one_and_s3_nonneg h
  obtain ⟨hb_dvd, hk_dvd, _⟩ := proportional_prefix_b_dvd_b3 h
  have he_ge2 : 2 ≤ e := pp_e_ge_two h hd_eq hm₃_le
  have hb₃_eq : b * k = b₃ := Nat.mul_div_cancel' hb_dvd
  have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd h.b₃_pos hb_dvd) h.b₁_pos
  have hm₃_pos : 1 ≤ m₃ := one_le_numDigits h.b₃_pos
  set A := concat3 a a a₃
  set B := concat3 b b b₃
  have hA_eq : A = a * (10 ^ (e + 1) + 1) * 10 ^ n₃ + a₃ := by
    dsimp [A]; rw [concat3_eq, hd_eq, pow_add]; ring
  have hB_eq : B = b * (10 ^ e + 1) * 10 ^ m₃ + b₃ := by
    dsimp [B]; rw [concat3_eq, pow_add]; ring
  set x : ℚ := (a : ℚ) / b
  set X : ℚ := (a₃ : ℚ) / b₃
  set Y : ℚ := (A : ℚ) / B
  have hx_pos : 0 < x := by have := h.a₁_pos; have := h.b₁_pos; positivity
  have hX_pos : 0 < X := by have := h.a₃_pos; have := h.b₃_pos; positivity
  have hYsq : (Y / x) ^ 2 = 2 + (X / x) ^ 2 := by
    have h1 : Y ^ 2 = 2 * x ^ 2 + X ^ 2 := by have := h.eq_rat; linarith
    field_simp; linarith
  -- Step 2: Y / x > (99 / 10) * 10^s₃ (since b ≥ 10^(e-1) ≥ 10 and e ≥ 2)
  have h10e_ge100 : (100 : ℚ) ≤ (10 : ℚ) ^ e := by
    exact_mod_cast (show 10 ^ 2 ≤ 10 ^ e from Nat.pow_le_pow_right (by decide) he_ge2)
  have hYx_99 : ((99 : ℚ) / 10) * (10 : ℚ) ^ s₃ < Y / x := by
    have hb_ge10 : (10 : ℚ) ≤ b := by
      have := ten_pow_pred_le_of_pos h.b₁_pos
      have h10 : 10 ≤ 10 ^ (e - 1) := le_trans (by decide : 10 ≤ 10 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
      exact_mod_cast le_trans h10 this
    have hb₃_lt : (b₃ : ℚ) < (10 : ℚ) ^ m₃ := by exact_mod_cast lt_ten_pow_numDigits b₃
    have hB_lt : (B : ℚ) < (b : ℚ) * ((10 : ℚ) ^ e + (11 : ℚ) / 10) * (10 : ℚ) ^ m₃ := by
      have hB_q : (B : ℚ) = (b : ℚ) * ((10 : ℚ) ^ e + 1) * (10 : ℚ) ^ m₃ + (b₃ : ℚ) := by exact_mod_cast hB_eq
      have h10m : (0 : ℚ) < (10 : ℚ) ^ m₃ := by positivity
      nlinarith
    have hA_gt : (a : ℚ) * ((10 : ℚ) ^ (e + 1) + 1) * (10 : ℚ) ^ n₃ < (A : ℚ) := by
      have hA_q : (A : ℚ) = (a : ℚ) * ((10 : ℚ) ^ (e + 1) + 1) * (10 : ℚ) ^ n₃ + (a₃ : ℚ) := by exact_mod_cast hA_eq
      have ha₃_q : (0 : ℚ) < a₃ := by exact_mod_cast h.a₃_pos
      linarith
    have hpow : (10 : ℚ) ^ n₃ = (10 : ℚ) ^ m₃ * (10 : ℚ) ^ s₃ := by rw [← pow_add]; congr 1; omega
    have hYx_eq : Y / x = (A : ℚ) * (b : ℚ) / ((B : ℚ) * (a : ℚ)) := by dsimp [Y, x]; field_simp
    have hB_q : (0 : ℚ) < B := by exact_mod_cast h.concat_b_pos
    have ha_q : (0 : ℚ) < a := by exact_mod_cast h.a₁_pos
    have hb_q : (0 : ℚ) < b := by exact_mod_cast h.b₁_pos
    have h10s : (0 : ℚ) < (10 : ℚ) ^ s₃ := by positivity
    have h10m : (0 : ℚ) < (10 : ℚ) ^ m₃ := by positivity
    have hratio : ((99 : ℚ) / 10) * ((10 : ℚ) ^ e + (11 : ℚ) / 10) < (10 : ℚ) ^ (e + 1) + 1 := by
      rw [pow_succ]; nlinarith
    rw [hYx_eq, lt_div_iff₀ (mul_pos hB_q ha_q)]
    calc ((99 : ℚ) / 10) * (10 : ℚ) ^ s₃ * ((B : ℚ) * (a : ℚ))
        < ((99 : ℚ) / 10) * (10 : ℚ) ^ s₃ * (((b : ℚ) * ((10 : ℚ) ^ e + (11 : ℚ) / 10) * (10 : ℚ) ^ m₃) * (a : ℚ)) := by gcongr
      _ < ((a : ℚ) * ((10 : ℚ) ^ (e + 1) + 1) * (10 : ℚ) ^ n₃) * (b : ℚ) := by
          rw [hpow]
          have hpos : (0 : ℚ) < (a : ℚ) * (b : ℚ) * (10 : ℚ) ^ m₃ * (10 : ℚ) ^ s₃ := by positivity
          nlinarith
      _ < (A : ℚ) * (b : ℚ) := by gcongr
  -- Hence X / x > (97 / 10) * 10^s₃
  have h10s_ge1 : (1 : ℚ) ≤ (10 : ℚ) ^ s₃ := by exact_mod_cast Nat.one_le_pow s₃ 10 (by decide)
  have hXx_97 : ((97 : ℚ) / 10) * (10 : ℚ) ^ s₃ < X / x := by
    have h1 : (((99 : ℚ) / 10) * (10 : ℚ) ^ s₃) ^ 2 < (Y / x) ^ 2 := by nlinarith
    have h2 : (((97 : ℚ) / 10) * (10 : ℚ) ^ s₃) ^ 2 < (X / x) ^ 2 := by nlinarith
    nlinarith [div_pos hX_pos hx_pos]
  -- Hence 97 * 10^e < 100 * b
  have hb_gt97 : 97 * 10 ^ e < 100 * b := by
    have hXx_lt : X / x < (10 : ℚ) ^ (s₃ + 1) * ((b : ℚ) / (10 : ℚ) ^ e) := by
      have hXx_eq : X / x = (a₃ : ℚ) * (b : ℚ) / ((b₃ : ℚ) * (a : ℚ)) := by dsimp [X, x]; field_simp
      have ha_lo : (10 : ℚ) ^ e ≤ a := by
        have := ten_pow_pred_le_of_pos h.a₁_pos; rw [hd_eq] at this; exact_mod_cast this
      have ha₃_hi : (a₃ : ℚ) < (10 : ℚ) ^ n₃ := by exact_mod_cast lt_ten_pow_numDigits a₃
      have hb₃_lo : (10 : ℚ) ^ (m₃ - 1) ≤ b₃ := by exact_mod_cast ten_pow_pred_le_of_pos h.b₃_pos
      have hpow : (10 : ℚ) ^ n₃ = (10 : ℚ) ^ (m₃ - 1) * (10 : ℚ) ^ (s₃ + 1) := by
        rw [← pow_add]; congr 1; omega
      have ha_q : (0 : ℚ) < a := by exact_mod_cast h.a₁_pos
      have hb₃_q : (0 : ℚ) < b₃ := by exact_mod_cast h.b₃_pos
      have hb_q : (0 : ℚ) < b := by exact_mod_cast h.b₁_pos
      rw [hXx_eq, div_lt_iff₀ (mul_pos hb₃_q ha_q)]
      have h1 : (a₃ : ℚ) * (b : ℚ) < (10 : ℚ) ^ (m₃ - 1) * (10 : ℚ) ^ (s₃ + 1) * (b : ℚ) := by
        rw [← hpow]; nlinarith
      have h2 : (10 : ℚ) ^ (m₃ - 1) * (10 : ℚ) ^ e ≤ (b₃ : ℚ) * (a : ℚ) := by nlinarith
      have h3 : (10 : ℚ) ^ (s₃ + 1) * ((b : ℚ) / (10 : ℚ) ^ e) * ((10 : ℚ) ^ (m₃ - 1) * (10 : ℚ) ^ e) =
          (10 : ℚ) ^ (m₃ - 1) * (10 : ℚ) ^ (s₃ + 1) * (b : ℚ) := by field_simp
      have hpos : (0 : ℚ) < (10 : ℚ) ^ (s₃ + 1) * ((b : ℚ) / (10 : ℚ) ^ e) := by positivity
      nlinarith
    have hq : (97 : ℚ) * (10 : ℚ) ^ e < 100 * (b : ℚ) := by
      rw [pow_succ] at hXx_lt
      have h10s : (0 : ℚ) < (10 : ℚ) ^ s₃ := by positivity
      have h10e : (0 : ℚ) < (10 : ℚ) ^ e := by positivity
      have h1 : (97 : ℚ) / 10 < 10 * ((b : ℚ) / (10 : ℚ) ^ e) := by nlinarith
      have h2 := mul_lt_mul_of_pos_right h1 h10e
      field_simp at h2
      linarith
    exact_mod_cast hq
  -- Upper bound on k: 97 * k * 10^(e + 1) < 100 * 10^m₃
  have hk_ub_raw : 97 * k * 10 ^ (e + 1) < 100 * 10 ^ m₃ := by
    have hXx_eq : X / x = (a₃ : ℚ) / ((k : ℚ) * (a : ℚ)) := by
      dsimp [X, x]; rw [← hb₃_eq]; push_cast
      have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.b₁_pos
      field_simp
    have ha_lo : (10 : ℚ) ^ e ≤ a := by
      have := ten_pow_pred_le_of_pos h.a₁_pos; rw [hd_eq] at this; exact_mod_cast this
    have ha₃_hi : (a₃ : ℚ) < (10 : ℚ) ^ n₃ := by exact_mod_cast lt_ten_pow_numDigits a₃
    have hpow : (10 : ℚ) ^ n₃ = (10 : ℚ) ^ m₃ * (10 : ℚ) ^ s₃ := by rw [← pow_add]; congr 1; omega
    have hq : (97 : ℚ) * (k : ℚ) * (10 : ℚ) ^ (e + 1) < 100 * (10 : ℚ) ^ m₃ := by
      have ha_q : (0 : ℚ) < a := by exact_mod_cast h.a₁_pos
      have hk_q : (0 : ℚ) < k := by exact_mod_cast hk_pos
      rw [hXx_eq, lt_div_iff₀ (mul_pos hk_q ha_q)] at hXx_97
      have h1 : ((97 : ℚ) / 10) * (10 : ℚ) ^ s₃ * ((k : ℚ) * (10 : ℚ) ^ e) < (10 : ℚ) ^ m₃ * (10 : ℚ) ^ s₃ := by
        rw [← hpow]; nlinarith
      have h10s : (0 : ℚ) < (10 : ℚ) ^ s₃ := by positivity
      have h2 : ((97 : ℚ) / 10) * ((k : ℚ) * (10 : ℚ) ^ e) < (10 : ℚ) ^ m₃ := by nlinarith
      rw [pow_succ]; linarith
    exact_mod_cast hq
  -- Lower bound on k: 10^(m₃ - 1) < k * 10^e
  have hk_lb_raw : 10 ^ (m₃ - 1) < k * 10 ^ e := by
    have hb₃_lo : 10 ^ (m₃ - 1) ≤ b * k := by rw [hb₃_eq]; exact ten_pow_pred_le_of_pos h.b₃_pos
    have hb_hi : b < 10 ^ e := lt_ten_pow_numDigits b
    calc 10 ^ (m₃ - 1) ≤ b * k := hb₃_lo
      _ < 10 ^ e * k := Nat.mul_lt_mul_of_pos_right hb_hi hk_pos
      _ = k * 10 ^ e := by ring
  -- Eliminate m₃ ≤ e + 2
  have hm₃_ge : e + 3 ≤ m₃ := by
    by_contra hlt
    by_cases hle : m₃ ≤ e
    · have h1 : 10 ^ m₃ ≤ 10 ^ e := Nat.pow_le_pow_right (by decide) hle
      have h2 : 10 ^ (e + 1) = 10 * 10 ^ e := by rw [pow_succ]; ring
      rw [h2] at hk_ub_raw
      have hpos : 0 < 10 ^ e := by positivity
      nlinarith
    · by_cases he1 : m₃ = e + 1
      · rw [he1] at hk_lb_raw hk_ub_raw
        have hpos : 0 < 10 ^ e := by positivity
        have h1 : 1 < k := by
          have : 1 * 10 ^ e < k * 10 ^ e := by simpa using hk_lb_raw
          exact Nat.lt_of_mul_lt_mul_right this
        have h2 : 97 * k < 100 := by
          have : 97 * k * 10 ^ (e + 1) < 100 * 10 ^ (e + 1) := hk_ub_raw
          exact Nat.lt_of_mul_lt_mul_right this
        omega
      · have he2 : m₃ = e + 2 := by omega
        rw [he2] at hk_lb_raw hk_ub_raw
        have h1 : 10 < k := by
          have : 10 * 10 ^ e < k * 10 ^ e := by
            simpa [show e + 2 - 1 = e + 1 by omega, pow_succ, mul_comm] using hk_lb_raw
          exact Nat.lt_of_mul_lt_mul_right this
        have h2 : 97 * k < 1000 := by
          have h1000 : 100 * 10 ^ (e + 2) = 1000 * 10 ^ (e + 1) := by
            rw [show e + 2 = (e + 1) + 1 by omega, pow_succ]; ring
          rw [h1000] at hk_ub_raw
          exact Nat.lt_of_mul_lt_mul_right hk_ub_raw
        omega
  have hk_lo : 10 ^ (m₃ - 1 - e) < k := by
    have hpow : 10 ^ (m₃ - 1) = 10 ^ (m₃ - 1 - e) * 10 ^ e := by rw [← pow_add]; congr 1; omega
    rw [hpow] at hk_lb_raw
    exact Nat.lt_of_mul_lt_mul_right hk_lb_raw
  have hk_hi : 97 * k < 100 * 10 ^ (m₃ - 1 - e) := by
    have hpow : 10 ^ m₃ = 10 ^ (m₃ - 1 - e) * 10 ^ (e + 1) := by rw [← pow_add]; congr 1; omega
    rw [hpow] at hk_ub_raw
    have : (97 * k) * 10 ^ (e + 1) < (100 * 10 ^ (m₃ - 1 - e)) * 10 ^ (e + 1) := by
      calc (97 * k) * 10 ^ (e + 1) = 97 * k * 10 ^ (e + 1) := by ring
        _ < 100 * (10 ^ (m₃ - 1 - e) * 10 ^ (e + 1)) := hk_ub_raw
        _ = (100 * 10 ^ (m₃ - 1 - e)) * 10 ^ (e + 1) := by ring
    exact Nat.lt_of_mul_lt_mul_right this
  -- Step 3: 2 * s₃ < e
  have hs3_lt : 2 * s₃ < e := by
    by_cases hs0 : s₃ = 0
    · omega
    · set T : ℚ := (10 : ℚ) ^ e
      have hT_pos : 0 < T := by positivity
      have hb_q97 : ((97 : ℚ) / 100) * T < b := by
        have : (97 : ℚ) * T < 100 * (b : ℚ) := by dsimp [T]; exact_mod_cast hb_gt97
        linarith
      -- X / x < 10^(s₃ + 1) * (T - 1) / T
      have hXx_ub : X / x < (10 : ℚ) ^ (s₃ + 1) * ((T - 1) / T) := by
        have hXx_eq : X / x = (a₃ : ℚ) * (b : ℚ) / ((b₃ : ℚ) * (a : ℚ)) := by dsimp [X, x]; field_simp
        have ha_lo : T ≤ a := by
          have := ten_pow_pred_le_of_pos h.a₁_pos; rw [hd_eq] at this; dsimp [T]; exact_mod_cast this
        have hb_hi : (b : ℚ) ≤ T - 1 := by
          have : b < 10 ^ e := lt_ten_pow_numDigits b
          have : b + 1 ≤ 10 ^ e := by omega
          have : (b : ℚ) + 1 ≤ T := by dsimp [T]; exact_mod_cast this
          linarith
        have ha₃_hi : (a₃ : ℚ) < (10 : ℚ) ^ n₃ := by exact_mod_cast lt_ten_pow_numDigits a₃
        have hb₃_lo : (10 : ℚ) ^ (m₃ - 1) ≤ b₃ := by exact_mod_cast ten_pow_pred_le_of_pos h.b₃_pos
        have hpow : (10 : ℚ) ^ n₃ = (10 : ℚ) ^ (m₃ - 1) * (10 : ℚ) ^ (s₃ + 1) := by
          rw [← pow_add]; congr 1; omega
        have ha_q : (0 : ℚ) < a := by exact_mod_cast h.a₁_pos
        have hb₃_q : (0 : ℚ) < b₃ := by exact_mod_cast h.b₃_pos
        have hb_q : (0 : ℚ) < b := by exact_mod_cast h.b₁_pos
        rw [hXx_eq, div_lt_iff₀ (mul_pos hb₃_q ha_q)]
        have h1 : (a₃ : ℚ) * (b : ℚ) < (10 : ℚ) ^ (m₃ - 1) * (10 : ℚ) ^ (s₃ + 1) * (T - 1) := by
          rw [← hpow]; nlinarith
        have h2 : (10 : ℚ) ^ (m₃ - 1) * T ≤ (b₃ : ℚ) * (a : ℚ) := by nlinarith
        have h3 : (10 : ℚ) ^ (s₃ + 1) * ((T - 1) / T) * ((10 : ℚ) ^ (m₃ - 1) * T) =
            (10 : ℚ) ^ (m₃ - 1) * (10 : ℚ) ^ (s₃ + 1) * (T - 1) := by field_simp
        have hpos : (0 : ℚ) < (10 : ℚ) ^ (s₃ + 1) * ((T - 1) / T) := by
          have : 1 < T := by linarith
          positivity
        nlinarith
      -- Y / x > 10^s₃ * (10 * T + 1) / (T + 1 + 2 / T)
      have hYx_lb : (10 : ℚ) ^ s₃ * ((10 * T + 1) / (T + 1 + 2 / T)) < Y / x := by
        have hb₃_lt : (b₃ : ℚ) < (10 : ℚ) ^ m₃ := by exact_mod_cast lt_ten_pow_numDigits b₃
        have h10m : (0 : ℚ) < (10 : ℚ) ^ m₃ := by positivity
        have hB_lt : (B : ℚ) < (b : ℚ) * (T + 1 + 2 / T) * (10 : ℚ) ^ m₃ := by
          have hB_q : (B : ℚ) = (b : ℚ) * (T + 1) * (10 : ℚ) ^ m₃ + (b₃ : ℚ) := by dsimp [T]; exact_mod_cast hB_eq
          have hb_fac : (1 : ℚ) < (b : ℚ) * (2 / T) := by
            have : T < (b : ℚ) * 2 := by nlinarith
            rw [show (b : ℚ) * (2 / T) = (b : ℚ) * 2 / T by ring, one_lt_div hT_pos]
            exact this
          nlinarith
        have hA_gt : (a : ℚ) * (10 * T + 1) * (10 : ℚ) ^ n₃ < (A : ℚ) := by
          have hA_q : (A : ℚ) = (a : ℚ) * (10 * T + 1) * (10 : ℚ) ^ n₃ + (a₃ : ℚ) := by
            rw [hA_eq, pow_succ]; push_cast; dsimp [T]; ring
          have ha₃_q : (0 : ℚ) < a₃ := by exact_mod_cast h.a₃_pos
          linarith
        have hpow : (10 : ℚ) ^ n₃ = (10 : ℚ) ^ m₃ * (10 : ℚ) ^ s₃ := by rw [← pow_add]; congr 1; omega
        have hYx_eq : Y / x = (A : ℚ) * (b : ℚ) / ((B : ℚ) * (a : ℚ)) := by dsimp [Y, x]; field_simp
        have hB_q : (0 : ℚ) < B := by exact_mod_cast h.concat_b_pos
        have ha_q : (0 : ℚ) < a := by exact_mod_cast h.a₁_pos
        have hb_q : (0 : ℚ) < b := by exact_mod_cast h.b₁_pos
        have hden_pos : 0 < T + 1 + 2 / T := by positivity
        rw [hYx_eq, lt_div_iff₀ (mul_pos hB_q ha_q)]
        have hpos : (0 : ℚ) < (10 : ℚ) ^ s₃ * ((10 * T + 1) / (T + 1 + 2 / T)) := by positivity
        calc (10 : ℚ) ^ s₃ * ((10 * T + 1) / (T + 1 + 2 / T)) * ((B : ℚ) * (a : ℚ))
            < (10 : ℚ) ^ s₃ * ((10 * T + 1) / (T + 1 + 2 / T)) *
                (((b : ℚ) * (T + 1 + 2 / T) * (10 : ℚ) ^ m₃) * (a : ℚ)) := by gcongr
          _ = ((a : ℚ) * (10 * T + 1) * (10 : ℚ) ^ n₃) * (b : ℚ) := by rw [hpow]; field_simp
          _ < (A : ℚ) * (b : ℚ) := by gcongr
      -- Check e = 2 vs e ≥ 3
      by_cases he2 : e = 2
      · have hT100 : T = 100 := by dsimp [T]; rw [he2]; norm_num
        rw [hT100] at hYx_lb hXx_ub
        have h10s : (10 : ℚ) ≤ (10 : ℚ) ^ s₃ := by
          exact_mod_cast (show 10 ^ 1 ≤ 10 ^ s₃ from Nat.pow_le_pow_right (by decide) (by omega))
        have hdiff_gt : (10 : ℚ) ^ s₃ * ((1001 : ℚ) / (101 + 2 / 100) - 99 / 10) < Y / x - X / x := by
          rw [pow_succ] at hXx_ub; linarith
        have hsum_gt : (19 : ℚ) * (10 : ℚ) ^ s₃ < Y / x + X / x := by linarith
        have hprod : (Y / x - X / x) * (Y / x + X / x) = 2 := by linarith
        nlinarith
      · have hT1000 : (1000 : ℚ) ≤ T := by
          dsimp [T]; exact_mod_cast (show 10 ^ 3 ≤ 10 ^ e from Nat.pow_le_pow_right (by decide) (by omega))
        have hgap : (9 : ℚ) / (10 * T) < (10 * T + 1) / (T + 1 + 2 / T) - 10 * ((T - 1) / T) := by
          have hden : 0 < T + 1 + 2 / T := by positivity
          have hden2 : 0 < T ^ 2 + T + 2 := by positivity
          have hid : (10 * T + 1) / (T + 1 + 2 / T) - 10 * ((T - 1) / T) =
              (T ^ 2 - 10 * T + 20) / (T * (T ^ 2 + T + 2)) := by
            field_simp; ring
          rw [hid, div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have hdiff_gt : (10 : ℚ) ^ s₃ * ((9 : ℚ) / (10 * T)) < Y / x - X / x := by
          rw [pow_succ] at hXx_ub
          have h10s : (0 : ℚ) < (10 : ℚ) ^ s₃ := by positivity
          nlinarith
        have hsum_gt : ((97 : ℚ) / 5) * (10 : ℚ) ^ s₃ < Y / x + X / x := by linarith
        have hprod : (Y / x - X / x) * (Y / x + X / x) = 2 := by linarith
        by_contra hge
        have h2s_ge : T ≤ ((10 : ℚ) ^ s₃) ^ 2 := by
          dsimp [T]; rw [← pow_mul, mul_comm]
          exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega : e ≤ 2 * s₃)
        have hpos_d : (0 : ℚ) < (10 : ℚ) ^ s₃ * ((9 : ℚ) / (10 * T)) := by positivity
        have hmul : (((10 : ℚ) ^ s₃) ^ 2 / T) * ((97 : ℚ) / 5 * (9 / 10)) < 2 := by
          have : ((10 : ℚ) ^ s₃ * ((9 : ℚ) / (10 * T))) * (((97 : ℚ) / 5) * (10 : ℚ) ^ s₃) < 2 := by nlinarith
          have heq_lhs : (((10 : ℚ) ^ s₃) ^ 2 / T) * ((97 : ℚ) / 5 * (9 / 10)) =
              ((10 : ℚ) ^ s₃ * ((9 : ℚ) / (10 * T))) * (((97 : ℚ) / 5) * (10 : ℚ) ^ s₃) := by ring
          linarith
        have hge1 : (1 : ℚ) ≤ ((10 : ℚ) ^ s₃) ^ 2 / T := (one_le_div hT_pos).mpr h2s_ge
        nlinarith
  -- Step 4(1)–(2): 5-adic locks
  have hv5_ne : k.factorization 5 ≠ m₃ :=
    pp_five_adic_not_m3 h (by omega) hd_eq hm₃_le hk_lo (by change 10 * k < 12 * 10 ^ (m₃ - 1 - e); omega) (by omega)
  have hv5_pin : 1 ≤ k.factorization 5 → m₃ = 3 * k.factorization 5 + 2 * a.factorization 5 :=
    pp_five_adic_pin h hm₃_le hv5_ne
  have hv5_le : 3 * k.factorization 5 ≤ m₃ := by
    by_cases hv0 : k.factorization 5 = 0
    · omega
    · have := hv5_pin (by omega); omega
  -- Step 4(3): 2-adic trichotomy
  have hC_eq : prefixQ b b = b * (10 ^ e + 1) := by unfold prefixQ; rw [concat2_eq]; ring
  have h2_not_10e1 : ¬ 2 ∣ 10 ^ e + 1 := by
    have h2_10e : 2 ∣ 10 ^ e := by
      obtain ⟨r, hr⟩ : ∃ r, e = r + 1 := ⟨e - 1, by omega⟩
      rw [hr, pow_succ]; exact dvd_mul_of_dvd_right (by decide) _
    intro h2; have := (Nat.dvd_add_right h2_10e).mp h2; norm_num at this
  have hv2C : (prefixQ b b).factorization 2 = b.factorization 2 := by
    rw [hC_eq, Nat.factorization_mul (Nat.ne_of_gt h.b₁_pos) (by positivity)]
    simp [Nat.factorization_eq_zero_of_not_dvd h2_not_10e1]
  have hv2b3 : b₃.factorization 2 = b.factorization 2 + k.factorization 2 := by
    rw [← hb₃_eq, Nat.factorization_mul (Nat.ne_of_gt h.b₁_pos) (Nat.ne_of_gt hk_pos)]
    simp
  have hv2_le_m3sub1 : k.factorization 2 ≤ m₃ - 1 := by
    by_cases hv0 : k.factorization 2 = 0
    · omega
    · have hdom2 : max (b.factorization 2) (b.factorization 2) < b₃.factorization 2 := by omega
      have hf1a := h.f1a_dyadic_shift_bound hdom2
      rw [hv2C, hv2b3] at hf1a; omega
  have hL_eq : qLcm b b b₃ = b₃ := by
    unfold qLcm; rw [Nat.lcm_eq_right hb_dvd, Nat.lcm_eq_right hb_dvd]
  have hy1 : sphereY₁ a b b b₃ = k * a := by
    unfold sphereY₁; rw [hL_eq, ← hb₃_eq, Nat.mul_div_cancel_left k h.b₁_pos]
  have hy2 : sphereY₂ a b b b₃ = k * a := by
    unfold sphereY₂; rw [hL_eq, ← hb₃_eq, Nat.mul_div_cancel_left k h.b₁_pos]
  have h2_trich :
      (k.factorization 2 = 0 ∧ Odd b ∧ Even m₃) ∨
      (1 ≤ k.factorization 2 ∧ k.factorization 2 ≤ m₃ / 3 ∧
        m₃ = 3 * k.factorization 2 + 2 * a.factorization 2) ∨
      (k.factorization 2 = m₃ - 1 ∧
        m₃ + s₃ ≤ ((10 ^ e + 1) * 10 ^ m₃ / k + 2).factorization 2) := by
    by_cases hv0 : k.factorization 2 = 0
    · left
      have hb_odd : Odd b := by
        by_contra hnot
        have hb_even : 2 ∣ b := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
        have ha_odd : a % 2 = 1 := by
          by_contra h0; have : 2 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
          have := Nat.dvd_gcd this hb_even; rw [h.2.2.2.2.2.2.1] at this; omega
        have ha₃_odd : a₃ % 2 = 1 := by
          by_contra h0; have : 2 ∣ a₃ := Nat.dvd_of_mod_eq_zero (by omega)
          have := Nat.dvd_gcd this (dvd_trans hb_even hb_dvd); rw [h.2.2.2.2.2.2.2.2.1] at this; omega
        have hk_odd : k % 2 = 1 := by
          by_contra h0; have : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
          have := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.ne_of_gt hk_pos)).mp this; omega
        have hsph := h.sphere_eq
        have hy3 : sphereY₃ a₃ b b b₃ = a₃ := by
          unfold sphereY₃; rw [hL_eq, Nat.div_self h.b₃_pos, one_mul]
        rw [hy1, hy2, hy3] at hsph
        have hmod4 : ((k * a) ^ 2 + (k * a) ^ 2 + a₃ ^ 2) % 4 = 3 := by
          have hka : (k * a) % 2 = 1 := by rw [Nat.mul_mod, hk_odd, ha_odd]
          have hka2 : (k * a) ^ 2 % 4 = 1 := by
            rcases (by omega : (k * a) % 4 = 1 ∨ (k * a) % 4 = 3) with h1 | h3
            · simp [pow_two, Nat.mul_mod, h1]
            · simp [pow_two, Nat.mul_mod, h3]
          have ha32 : a₃ ^ 2 % 4 = 1 := by
            rcases (by omega : a₃ % 4 = 1 ∨ a₃ % 4 = 3) with h1 | h3
            · simp [pow_two, Nat.mul_mod, h1]
            · simp [pow_two, Nat.mul_mod, h3]
          omega
        have hsq : sphereH a a a₃ b b b₃ ^ 2 % 4 = 0 ∨ sphereH a a a₃ b b b₃ ^ 2 % 4 = 1 := by
          rcases (by omega : sphereH a a a₃ b b b₃ % 4 = 0 ∨ sphereH a a a₃ b b b₃ % 4 = 1 ∨
              sphereH a a a₃ b b b₃ % 4 = 2 ∨ sphereH a a a₃ b b b₃ % 4 = 3) with h0 | h1 | h2 | h3
          · left; simp [pow_two, Nat.mul_mod, h0]
          · right; simp [pow_two, Nat.mul_mod, h1]
          · left; simp [pow_two, Nat.mul_mod, h2]
          · right; simp [pow_two, Nat.mul_mod, h3]
        rw [← hsph] at hsq; omega
      have hb3_odd : Odd b₃ := by
        have hk_odd : Odd k := by
          have : ¬ 2 ∣ k := fun hd => by
            have := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.ne_of_gt hk_pos)).mp hd; omega
          exact Nat.odd_iff.mpr (by omega)
        rw [← hb₃_eq]; exact hb_odd.mul hk_odd
      have hf2 := h.f2_odd_tail_universal hb3_odd
      have hpart4 := hf2.2.2.2.1 hm₃_le (by omega)
      have hm_even : Even m₃ := by
        by_contra hnot
        have hodd : Odd m₃ := Nat.not_even_iff_odd.mp hnot
        exact (hpart4.2.2 hodd).1 rfl
      exact ⟨hv0, hb_odd, hm_even⟩
    · by_cases hvm1 : k.factorization 2 = m₃ - 1
      · right; right
        refine ⟨hvm1, ?_⟩
        have hdom2 : max (b.factorization 2) (b.factorization 2) < b₃.factorization 2 := by omega
        have hf5 := h.f5_two_adic_dichotomy hdom2
        dsimp only at hf5
        rw [hv2C, hv2b3, hvm1] at hf5
        have hbr_plus : min (b.factorization 2 + (m₃ - 1) + n₃)
            (max (b.factorization 2 + (m₃ - 1) + 2)
              (3 * (b.factorization 2 + (m₃ - 1)) - 2 * max (b.factorization 2) (b.factorization 2) - 1)) ≤
            (concat3 b b b₃ + b₃).factorization 2 := by
          rcases hf5 with hneg | ⟨_, hpos⟩
          · omega
          · exact hpos
        set t := (10 ^ e + 1) * 10 ^ m₃ / k
        have ht_mul : k * t = (10 ^ e + 1) * 10 ^ m₃ := Nat.mul_div_cancel' hk_dvd
        have hB_add : concat3 b b b₃ + b₃ = b₃ * (t + 2) := by
          rw [concat3_eq]
          have h1 : b * 10 ^ (e + m₃) + b * 10 ^ m₃ = b * ((10 ^ e + 1) * 10 ^ m₃) := by
            rw [pow_add]; ring
          calc b * 10 ^ (e + m₃) + b * 10 ^ m₃ + b₃ + b₃
              = b * (k * t) + 2 * b₃ := by rw [h1, ← ht_mul]; ring
            _ = b₃ * (t + 2) := by rw [← mul_assoc, hb₃_eq]; ring
        rw [hB_add, Nat.factorization_mul (Nat.ne_of_gt h.b₃_pos) (by positivity)] at hbr_plus
        simp only [Finsupp.coe_add, Pi.add_apply, hv2b3, hvm1] at hbr_plus
        omega
      · right; left
        have hdom2 : max (b.factorization 2) (b.factorization 2) < b₃.factorization 2 := by omega
        have hf3 := h.f3_exact_two_adic_pinning hdom2 (by rw [hv2C, hv2b3]; omega) (by rw [hv2C, hv2b3]; omega)
        have hf3_1 := hf3.1
        rw [hv2C, hv2b3, hy1, hy2] at hf3_1
        have h2ka : (k * a) ^ 2 + (k * a) ^ 2 = 2 * k ^ 2 * a ^ 2 := by ring
        rw [h2ka,
            Nat.factorization_mul (mul_ne_zero (by decide) (pow_ne_zero 2 (Nat.ne_of_gt hk_pos))) (pow_ne_zero 2 (Nat.ne_of_gt h.a₁_pos)),
            Nat.factorization_mul (by decide) (pow_ne_zero 2 (Nat.ne_of_gt hk_pos))] at hf3_1
        simp only [Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_self Nat.prime_two,
          Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hf3_1
        have hpin : m₃ = 3 * k.factorization 2 + 2 * a.factorization 2 := by omega
        exact ⟨by omega, by omega, hpin⟩
  -- Step 4(4): Upper bounds on m₃
  have hk_dvd_bound : ∀ v2_ub : ℕ, k.factorization 2 ≤ v2_ub →
      k ≤ 2 ^ v2_ub * 5 ^ (m₃ / 3) * (10 ^ e + 1) := by
    intro v2_ub hv2_ub
    have hd : k ∣ 2 ^ v2_ub * 5 ^ (m₃ / 3) * (10 ^ e + 1) := by
      rw [← Nat.factorization_le_iff_dvd (Nat.ne_of_gt hk_pos) (by positivity)]
      intro p
      have hkp := (Nat.factorization_le_iff_dvd (Nat.ne_of_gt hk_pos) (by positivity)).mpr hk_dvd p
      rw [show (10 : ℕ) ^ m₃ = 2 ^ m₃ * 5 ^ m₃ by rw [← mul_pow]; norm_num,
          Nat.factorization_mul (by positivity) (by positivity),
          Nat.factorization_mul (by positivity) (by positivity)] at hkp
      rw [Nat.factorization_mul (by positivity) (by positivity),
          Nat.factorization_mul (by positivity) (by positivity)]
      simp only [Finsupp.coe_add, Pi.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two,
        Nat.Prime.factorization_pow (by decide : Nat.Prime 5),
        Finsupp.single_apply] at hkp ⊢
      by_cases hp2 : p = 2
      · subst hp2; simp only [ite_true, show (5 : ℕ) ≠ 2 by decide, ite_false]; omega
      · by_cases hp5 : p = 5
        · subst hp5; simp only [ite_true, show (2 : ℕ) ≠ 5 by decide, ite_false]; omega
        · simp only [Ne.symm hp2, Ne.symm hp5, ite_false, add_zero, zero_add] at hkp ⊢
          exact hkp
    exact Nat.le_of_dvd (by positivity) hd
  have hm3_ub_43 : 10 * m₃ ≤ 43 * e + 17 := by
    have hk_le := hk_dvd_bound (m₃ - 1) hv2_le_m3sub1
    have hlt1 : 10 ^ (m₃ - 1 - e) < 2 ^ (m₃ - 1) * 5 ^ (m₃ / 3) * (10 ^ e + 1) :=
      lt_of_lt_of_le hk_lo hk_le
    -- Multiply by 10^(e+1): 10^m₃ < 2^(m₃-1) * 5^(m₃/3) * 10^(e+1) * (10^e + 1)
    have hlt2 : 5 ^ m₃ < 5 * 5 ^ (m₃ / 3) * 10 ^ e * (10 ^ e + 1) := by
      have hpow : 10 ^ (m₃ - 1 - e) * 10 ^ (e + 1) = 2 ^ (m₃ - 1) * 2 * 5 ^ m₃ := by
        calc 10 ^ (m₃ - 1 - e) * 10 ^ (e + 1) = 10 ^ m₃ := by rw [← pow_add]; congr 1; omega
          _ = 2 ^ m₃ * 5 ^ m₃ := by rw [← mul_pow]; norm_num
          _ = 2 ^ (m₃ - 1) * 2 * 5 ^ m₃ := by
              have h2m : 2 ^ m₃ = 2 ^ (m₃ - 1) * 2 := by
                conv_lhs => rw [show m₃ = (m₃ - 1) + 1 by omega, pow_succ]
              rw [h2m]
      have hmul : 2 ^ (m₃ - 1) * (2 * 5 ^ m₃) < 2 ^ (m₃ - 1) * (2 * (5 * 5 ^ (m₃ / 3) * 10 ^ e * (10 ^ e + 1))) := by
        calc 2 ^ (m₃ - 1) * (2 * 5 ^ m₃)
            = 10 ^ (m₃ - 1 - e) * 10 ^ (e + 1) := by rw [hpow]; ring
          _ < (2 ^ (m₃ - 1) * 5 ^ (m₃ / 3) * (10 ^ e + 1)) * 10 ^ (e + 1) :=
              Nat.mul_lt_mul_of_pos_right hlt1 (by positivity)
          _ = 2 ^ (m₃ - 1) * (2 * (5 * 5 ^ (m₃ / 3) * 10 ^ e * (10 ^ e + 1))) := by rw [pow_succ]; ring
      have h2 : 2 * 5 ^ m₃ < 2 * (5 * 5 ^ (m₃ / 3) * 10 ^ e * (10 ^ e + 1)) :=
        Nat.lt_of_mul_lt_mul_left hmul
      omega
    -- Cube: 5^(2 * m₃) < 250 * 10^(6 * e)
    have h5_2m : 5 ^ (2 * m₃) < 250 * 10 ^ (6 * e) := by
      have hcube : (5 ^ m₃) ^ 3 < (5 * 5 ^ (m₃ / 3) * 10 ^ e * (10 ^ e + 1)) ^ 3 :=
        Nat.pow_lt_pow_left hlt2 (by decide)
      have h5_le : (5 ^ (m₃ / 3)) ^ 3 ≤ 5 ^ m₃ := by
        rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have h10e1_cube : (10 ^ e + 1) ^ 3 < 2 * 10 ^ (3 * e) := by
        set T := 10 ^ e
        have h100 : 100 ≤ T := le_trans (by decide : 100 ≤ 10 ^ 2) (Nat.pow_le_pow_right (by decide) he_ge2)
        have h3e : 10 ^ (3 * e) = T ^ 3 := by dsimp [T]; rw [← pow_mul, mul_comm]
        have hT2 : 100 * T ≤ T ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right T h100
        have h1 : 3 * T ^ 2 + 3 * T + 1 < 100 * T ^ 2 := by omega
        have h2 : 100 * T ^ 2 ≤ T ^ 3 := by
          calc 100 * T ^ 2 = T ^ 2 * 100 := mul_comm _ _
            _ ≤ T ^ 2 * T := Nat.mul_le_mul_left _ h100
            _ = T ^ 3 := by ring
        have h3 : (T + 1) ^ 3 = T ^ 3 + 3 * T ^ 2 + 3 * T + 1 := by ring
        rw [h3e]; omega
      have h5m_eq : (5 ^ m₃) ^ 3 = 5 ^ (2 * m₃) * 5 ^ m₃ := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have h6e : (10 ^ e) ^ 3 * 10 ^ (3 * e) = 10 ^ (6 * e) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have hmul : 5 ^ (2 * m₃) * 5 ^ m₃ < (250 * 10 ^ (6 * e)) * 5 ^ m₃ := by
        calc 5 ^ (2 * m₃) * 5 ^ m₃ = (5 ^ m₃) ^ 3 := h5m_eq.symm
          _ < (5 * 5 ^ (m₃ / 3) * 10 ^ e * (10 ^ e + 1)) ^ 3 := hcube
          _ = 125 * (5 ^ (m₃ / 3)) ^ 3 * (10 ^ e) ^ 3 * (10 ^ e + 1) ^ 3 := by ring
          _ ≤ 125 * 5 ^ m₃ * (10 ^ e) ^ 3 * (10 ^ e + 1) ^ 3 := by gcongr
          _ < 125 * 5 ^ m₃ * (10 ^ e) ^ 3 * (2 * 10 ^ (3 * e)) := by gcongr
          _ = (250 * 10 ^ (6 * e)) * 5 ^ m₃ := by rw [← h6e]; ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    -- Raise to 43rd power: 10^(60 * m₃) < (5^86)^m₃ < 250^43 * 10^(258 * e) < 10^(258 * e + 104)
    have h43 : (5 ^ (2 * m₃)) ^ 43 < (250 * 10 ^ (6 * e)) ^ 43 := Nat.pow_lt_pow_left h5_2m (by decide)
    have h5_86 : 10 ^ 60 < 5 ^ 86 := by norm_num
    have h250_43 : 250 ^ 43 < 10 ^ 104 := by norm_num
    have hLHS : 10 ^ (60 * m₃) ≤ (5 ^ (2 * m₃)) ^ 43 := by
      rw [← pow_mul, show 2 * m₃ * 43 = 86 * m₃ by ring, show 60 * m₃ = 60 * m₃ from rfl,
          pow_mul, pow_mul]
      exact Nat.pow_le_pow_left (le_of_lt h5_86) m₃
    have hRHS : (250 * 10 ^ (6 * e)) ^ 43 < 10 ^ (258 * e + 104) := by
      rw [mul_pow, ← pow_mul, show 6 * e * 43 = 258 * e by ring, pow_add, mul_comm (10 ^ (258 * e))]
      exact Nat.mul_lt_mul_of_pos_right h250_43 (by positivity)
    have hpow_lt : 10 ^ (60 * m₃) < 10 ^ (258 * e + 104) := lt_of_le_of_lt hLHS (lt_trans h43 hRHS)
    have hexp_lt : 60 * m₃ < 258 * e + 104 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp hpow_lt
    omega
  have hm3_ub_3e : k.factorization 2 ≠ m₃ - 1 → m₃ ≤ 3 * e + 1 := by
    intro hne
    have hv2_le3 : k.factorization 2 ≤ m₃ / 3 := by
      rcases h2_trich with ⟨h0, _, _⟩ | ⟨_, hle, _⟩ | ⟨heq, _⟩
      · omega
      · exact hle
      · exact absurd heq hne
    have hk_le := hk_dvd_bound (m₃ / 3) hv2_le3
    have hlt1 : 10 ^ (m₃ - 1 - e) < 10 ^ (m₃ / 3) * (10 ^ e + 1) := by
      have : 2 ^ (m₃ / 3) * 5 ^ (m₃ / 3) = 10 ^ (m₃ / 3) := by rw [← mul_pow]; norm_num
      rw [this] at hk_le; exact lt_of_lt_of_le hk_lo hk_le
    have hcube : (10 ^ (m₃ - 1 - e)) ^ 3 < (10 ^ (m₃ / 3) * (10 ^ e + 1)) ^ 3 :=
      Nat.pow_lt_pow_left hlt1 (by decide)
    have h10_le : (10 ^ (m₃ / 3)) ^ 3 ≤ 10 ^ m₃ := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have h10e1_cube : (10 ^ e + 1) ^ 3 < 2 * 10 ^ (3 * e) := by
      set T := 10 ^ e
      have h100 : 100 ≤ T := le_trans (by decide : 100 ≤ 10 ^ 2) (Nat.pow_le_pow_right (by decide) he_ge2)
      have h3e : 10 ^ (3 * e) = T ^ 3 := by dsimp [T]; rw [← pow_mul, mul_comm]
      have hT2 : 100 * T ≤ T ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right T h100
      have h1 : 3 * T ^ 2 + 3 * T + 1 < 100 * T ^ 2 := by omega
      have h2 : 100 * T ^ 2 ≤ T ^ 3 := by
        calc 100 * T ^ 2 = T ^ 2 * 100 := mul_comm _ _
          _ ≤ T ^ 2 * T := Nat.mul_le_mul_left _ h100
          _ = T ^ 3 := by ring
      have h3 : (T + 1) ^ 3 = T ^ 3 + 3 * T ^ 2 + 3 * T + 1 := by ring
      rw [h3e]; omega
    have hLHS : 10 ^ (3 * (m₃ - 1 - e)) < 2 * 10 ^ (m₃ + 3 * e) := by
      calc 10 ^ (3 * (m₃ - 1 - e)) = (10 ^ (m₃ - 1 - e)) ^ 3 := by rw [← pow_mul, mul_comm]
        _ < (10 ^ (m₃ / 3) * (10 ^ e + 1)) ^ 3 := hcube
        _ = (10 ^ (m₃ / 3)) ^ 3 * (10 ^ e + 1) ^ 3 := by rw [mul_pow]
        _ ≤ 10 ^ m₃ * (10 ^ e + 1) ^ 3 := by gcongr
        _ < 10 ^ m₃ * (2 * 10 ^ (3 * e)) := by gcongr
        _ = 2 * 10 ^ (m₃ + 3 * e) := by rw [pow_add]; ring
    have h10_lt : 10 ^ (3 * (m₃ - 1 - e)) < 10 ^ (m₃ + 3 * e + 1) := by
      have hpos : 0 < 10 ^ (m₃ + 3 * e) := by positivity
      rw [pow_succ]; linarith
    have hexp : 3 * (m₃ - 1 - e) < m₃ + 3 * e + 1 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp h10_lt
    omega
  -- Step 4(5): Mod-9 lock
  have hmod9 : k % 9 ≠ 1 ∧ k % 9 ≠ 7 := by
    have hm9 := h.mod_nine_obstruction
    dsimp only at hm9
    set j := min (b.factorization 3) (min (b.factorization 3) (b₃.factorization 3))
    have hj_eq : j = b.factorization 3 := by
      have hle : b.factorization 3 ≤ b₃.factorization 3 :=
        (Nat.factorization_le_iff_dvd (Nat.ne_of_gt h.b₁_pos) (Nat.ne_of_gt h.b₃_pos)).mpr hb_dvd 3
      dsimp [j]; omega
    set c := b / 3 ^ j
    have hc_not3 : ¬ 3 ∣ c := by
      intro h3c
      have hd : 3 ^ j ∣ b := by rw [hj_eq]; exact Nat.ordProj_dvd b 3
      rcases h3c with ⟨q, hq⟩
      have h3j1 : 3 ^ (j + 1) ∣ b := ⟨q, by rw [pow_succ, mul_assoc, ← hq, Nat.mul_div_cancel' hd]⟩
      have := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.b₁_pos)).mp h3j1
      omega
    have hc3_eq : b₃ / 3 ^ j = c * k := by
      have hd : 3 ^ j ∣ b := by rw [hj_eq]; exact Nat.ordProj_dvd b 3
      rw [← hb₃_eq, mul_comm b k, Nat.mul_div_assoc k hd, mul_comm]
    have hsum_eq : c * c + c * (b₃ / 3 ^ j) + c * (b₃ / 3 ^ j) = c ^ 2 * (1 + 2 * k) := by
      rw [hc3_eq]; ring
    rw [hsum_eq] at hm9
    have hc_mod9 : c % 9 = 1 ∨ c % 9 = 2 ∨ c % 9 = 4 ∨ c % 9 = 5 ∨ c % 9 = 7 ∨ c % 9 = 8 := by omega
    have hk_mod9 : k % 9 = 0 ∨ k % 9 = 1 ∨ k % 9 = 2 ∨ k % 9 = 3 ∨ k % 9 = 4 ∨
        k % 9 = 5 ∨ k % 9 = 6 ∨ k % 9 = 7 ∨ k % 9 = 8 := by omega
    constructor <;> intro hk_bad
    · rcases hc_mod9 with hc | hc | hc | hc | hc | hc <;>
        simp [pow_two, Nat.mul_mod, Nat.add_mod, hc, hk_bad] at hm9
    · rcases hc_mod9 with hc | hc | hc | hc | hc | hc <;>
        simp [pow_two, Nat.mul_mod, Nat.add_mod, hc, hk_bad] at hm9
  -- Step 4(6): Unconditional odd(k) % 4 = 3!
  have hodd_k_mod4 : (k / 2 ^ k.factorization 2) % 4 = 3 :=
    pp_odd_k_mod4_eq3 h hd_eq hm₃_le he_ge2 hm₃_ge hb_dvd hk_dvd h2_trich
  exact ⟨he_ge2, hm₃_ge, hs3_lt, hb_gt97, hk_lo, hk_hi, ⟨hv5_ne, hv5_le, hv5_pin⟩,
    h2_trich, hm3_ub_43, hm3_ub_3e, hmod9, hodd_k_mod4⟩

/-- **Theorem P3(2) (Complete Zero-Computation Closure of ALL Even `e ≥ 2 → ∞`)**:
In Base 10, no coprime solution has `a₁ = a₂, b₁ = b₂` with `Even (numDigits b₁)` (or `numDigits b₁ = 1`).
Hence every surviving proportional-prefix solution must have `numDigits b₁ ≥ 3` ODD. -/
theorem proportional_prefix_even_e_false
    {a a₃ b b₃ : ℕ} (h : IsSolution a a a₃ b b b₃)
    (heven : Even (numDigits b)) : False := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, hodd_k_mod4⟩ := proportional_prefix_padic_and_odd_k_mod4 h
  have ⟨hb_dvd, hk_dvd, _⟩ := proportional_prefix_b_dvd_b3 h
  set e := numDigits b
  set m₃ := numDigits b₃
  set k := b₃ / b
  have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd h.b₃_pos hb_dvd) h.b₁_pos
  set k_odd := k / 2 ^ k.factorization 2
  have hk_odd_pos : 0 < k_odd := by
    have hd : 2 ^ k.factorization 2 ∣ k := Nat.ordProj_dvd k 2
    have hle : 2 ^ k.factorization 2 ≤ k := Nat.le_of_dvd hk_pos hd
    exact Nat.div_pos hle (by positivity)
  have hk_odd_dvd : k_odd ∣ (10 ^ e + 1) * 10 ^ m₃ :=
    dvd_trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd k 2)) hk_dvd
  have hk_odd_odd : k_odd % 2 = 1 := pp_oddPart_odd (Nat.ne_of_gt hk_pos)
  rcases heven with ⟨r, hr⟩
  have h10e : 10 ^ e + 1 = (10 ^ r) ^ 2 + 1 := by
    rw [hr, show r + r = 2 * r by omega, mul_comm, pow_mul]
  -- Every prime p ∣ k_odd satisfies p % 4 ≠ 3 (so p % 4 = 1)
  have hno3 : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ k_odd := by
    intro p hp hp3 hp_dvd
    have hp_prod : p ∣ (10 ^ e + 1) * 10 ^ m₃ := dvd_trans hp_dvd hk_odd_dvd
    rcases hp.dvd_mul.mp hp_prod with hp1 | hp2
    · rw [h10e] at hp1
      exact pp_no_sq_add_one_dvd_prime_mod4_eq3 p (10 ^ r) hp hp3 hp1
    · have hp10 : p ∣ 10 := hp.dvd_of_dvd_pow hp2
      have : p ≤ 10 := Nat.le_of_dvd (by decide) hp10
      have := hp.two_le
      interval_cases p <;> omega
  -- Product of primes ≡ 1 (mod 4) is ≡ 1 (mod 4)
  have hk_odd_mod1 : k_odd % 4 = 1 := by
    have hgen : ∀ n : ℕ, n % 2 = 1 → (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ n) → n % 4 = 1 := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro hodd hno
        by_cases h1 : n = 1
        · subst h1; rfl
        · set p := n.minFac
          have hp : p.Prime := Nat.minFac_prime (by omega)
          have hp_dvd : p ∣ n := Nat.minFac_dvd n
          have hp_ne2 : p ≠ 2 := by intro h2; rw [h2] at hp_dvd; omega
          have hp_odd : p % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one p with h0 | h1'
            · exfalso
              exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
            · exact h1'
          have hp1 : p % 4 = 1 := by
            rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1' | h3'
            · exact h1'
            · exact absurd hp_dvd (hno p hp h3')
          set m := n / p
          have hpm : p * m = n := Nat.mul_div_cancel' hp_dvd
          have hm_lt : m < n := Nat.div_lt_self (by omega) hp.one_lt
          have hm_odd : m % 2 = 1 := by
            have : (p * m) % 2 = 1 := by rw [hpm]; exact hodd
            rw [Nat.mul_mod, hp_odd] at this; omega
          have hm_no : ∀ q : ℕ, q.Prime → q % 4 = 3 → ¬ q ∣ m := fun q hq hq3 hd =>
            hno q hq hq3 (dvd_trans hd ⟨p, by rw [mul_comm, hpm]⟩)
          have hm1 := ih m hm_lt hm_odd hm_no
          rw [← hpm, Nat.mul_mod, hp1, hm1]
    exact hgen k_odd hk_odd_odd hno3
  omega

/-- **Corollary (Surviving proportional prefixes have `numDigits b ≥ 3` and `Odd (numDigits b)`)**. -/
theorem proportional_prefix_odd_e_ge_three
    {a a₃ b b₃ : ℕ} (h : IsSolution a a a₃ b b b₃) :
    3 ≤ numDigits b ∧ Odd (numDigits b) := by
  have ⟨he_ge2, _, _, _, _, _, _, _, _, _, _, _⟩ := proportional_prefix_padic_and_odd_k_mod4 h
  have hodd : Odd (numDigits b) := by
    by_contra hnot
    exact proportional_prefix_even_e_false h (Nat.not_odd_iff_even.mp hnot)
  refine ⟨?_, hodd⟩
  rcases hodd with ⟨r, hr⟩
  omega


end ConcatConjecture
