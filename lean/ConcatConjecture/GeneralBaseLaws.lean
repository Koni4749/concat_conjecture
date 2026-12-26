/-
  GeneralBaseLaws.lean
  Standalone Lean 4.36.0 proofs of general base-k algebraic obstructions for the
  three-term concatenation sum-of-squares equation:

  1. General base-k conic reduction (`conic_reduction_general_base`) and
     sum-of-two-squares parity obstructions (`even_factorization_of_sq_add_sq_mul`,
     `no_sq_add_sq_of_odd_mod_four_eq_three`).
  2. Discriminant negativity at base k = 1 (`thm1_disc_at_base_one_neg`).
  3. Symmetric A1 odd-base laws (`thm2_D_A1_formula`, `thm2_odd_base_1mod4_block`,
     `thm2_odd_base_3mod4_resonance`).
  4. Symmetric A1 even-base universal closure for 4 | k (`thm3_A1_even_base_4dvd_universal_closure`),
     infinite power-of-four family k = 4^r (`thm3_cor_pow4_infinite_family`), and
     explicit closure of 15 bases <= 100 (`thm3_fifteen_bases_le_100`).
  5. Symmetric DD lower-layer closure (`thm4_D_DD_formula`, `thm4_DD_lower_layer_closure`).

  Zero `sorry`, zero `admit`, zero `native_decide`, standard Lean axioms only.
-/
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

namespace ConcatConjecture.MultiBase

private theorem dvd_and_dvd_of_dvd_sq_add_sq_nat {p x y : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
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

private theorem dvd_and_dvd_of_dvd_sq_add_sq_int {p : ℕ} {x y : ℤ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (hdvd : (p : ℤ) ∣ x ^ 2 + y ^ 2) : (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  have hnat : p ∣ x.natAbs ^ 2 + y.natAbs ^ 2 := by
    rw [← Int.natCast_dvd_natCast]
    push_cast
    simpa [sq_abs] using hdvd
  obtain ⟨hx, hy⟩ := dvd_and_dvd_of_dvd_sq_add_sq_nat hp hp4 hnat
  exact ⟨Int.natCast_dvd.mpr hx, Int.natCast_dvd.mpr hy⟩

/-! ### 1. General Base-k Definitions & Conic Reduction -/

/-- Base-`k` concatenation with explicit digit widths `e₂`, `e₃`. -/
def concat3B (k x₁ x₂ x₃ e₂ e₃ : ℕ) : ℕ :=
  x₁ * k ^ (e₂ + e₃) + x₂ * k ^ e₃ + x₃

/-- Exact `d`-digit predicate in base `k`: `k^(d - 1) ≤ x < k^d`. -/
def hasDigitsB (k x d : ℕ) : Prop :=
  k ^ (d - 1) ≤ x ∧ x < k ^ d

/-- Cleared-denominator concatenation sum-of-squares equation in base `k`. -/
def isConcatSqSumB (k a₁ a₂ a₃ b₁ b₂ b₃ e₂a e₃a e₂b e₃b : ℕ) : Prop :=
  let A := concat3B k a₁ a₂ a₃ e₂a e₃a
  let B := concat3B k b₁ b₂ b₃ e₂b e₃b
  ((a₁ * b₂ * b₃) ^ 2 + (a₂ * b₁ * b₃) ^ 2 + (a₃ * b₁ * b₂) ^ 2) * B ^ 2
    = (A * b₁ * b₂ * b₃) ^ 2

/-- General discriminant `D = W - B₀²` where `W = (α₁ c₁)² + (α₂ c₂)² + (α₃ c₃)²`. -/
def discB (α₁ α₂ α₃ c₁ c₂ c₃ B₀ : ℤ) : ℤ :=
  (α₁ * c₁) ^ 2 + (α₂ * c₂) ^ 2 + (α₃ * c₃) ^ 2 - B₀ ^ 2

/-- General base-`k` Gaussian norm / conic reduction:
    any positive solution `(y₁, y₂, y₃, H)` to `y₁² + y₂² + y₃² = H²` and
    `t₁ y₁ + t₂ y₂ + t₃ y₃ = β H` yields integers `(u, v, s)` with `0 < s` and
    `u² + v² = (t₁² + t₂² + t₃² - β²) * s²`. -/
theorem conic_reduction_general_base (t₁ t₂ t₃ β y₁ y₂ y₃ H : ℤ)
    (hH : 0 < H) (hy₃ : 0 < y₃)
    (hsph : y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 = H ^ 2)
    (hlin : t₁ * y₁ + t₂ * y₂ + t₃ * y₃ = β * H) :
    ∃ u v s : ℤ, 0 < s ∧ u ^ 2 + v ^ 2 = (t₁ ^ 2 + t₂ ^ 2 + t₃ ^ 2 - β ^ 2) * s ^ 2 := by
  refine ⟨(β + t₃) * y₁ - t₁ * (H + y₃), (β + t₃) * y₂ - t₂ * (H + y₃), H + y₃, by linarith, ?_⟩
  have hid :
      ((β + t₃) * y₁ - t₁ * (H + y₃)) ^ 2 + ((β + t₃) * y₂ - t₂ * (H + y₃)) ^ 2
        - (t₁ ^ 2 + t₂ ^ 2 + t₃ ^ 2 - β ^ 2) * (H + y₃) ^ 2
      = -(β + t₃) ^ 2 * (H ^ 2 - y₁ ^ 2 - y₂ ^ 2 - y₃ ^ 2)
        + 2 * (β + t₃) * (H + y₃) * (β * H - t₁ * y₁ - t₂ * y₂ - t₃ * y₃) := by
    ring
  have h1 : H ^ 2 - y₁ ^ 2 - y₂ ^ 2 - y₃ ^ 2 = 0 := by linarith
  have h2 : β * H - t₁ * y₁ - t₂ * y₂ - t₃ * y₃ = 0 := by linarith
  rw [h1, h2] at hid
  linarith

/-! ### 2. Number-Theoretic Obstruction Lemmas (`u² + v² = D * s²`) -/

private theorem even_fact_sq_add_sq {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) :
    ∀ {m : ℕ} {a b : ℤ}, m ≠ 0 → (m : ℤ) = a ^ 2 + b ^ 2 → Even (m.factorization p) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a b hm heq
    by_cases hpm : p ∣ m
    · have hz : (p : ℤ) ∣ a ^ 2 + b ^ 2 := by
        rw [← heq]; exact Int.natCast_dvd_natCast.mpr hpm
      obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := dvd_and_dvd_of_dvd_sq_add_sq_int hp hp4 hz
      set m' := (a' ^ 2 + b' ^ 2).natAbs
      have hm'_nn : 0 ≤ a' ^ 2 + b' ^ 2 := by positivity
      have hm'_cast : (m' : ℤ) = a' ^ 2 + b' ^ 2 := Int.natAbs_of_nonneg hm'_nn
      have hmul_z : (m : ℤ) = ((p ^ 2 * m' : ℕ) : ℤ) := by
        push_cast; rw [hm'_cast, heq, ha', hb']; ring
      have hmul : m = p ^ 2 * m' := Int.ofNat.inj hmul_z
      have hm'_ne : m' ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; exact hm hmul
      have hp2_gt : 1 < p ^ 2 := by nlinarith [hp.two_le]
      have hm'_lt : m' < m := by
        rw [hmul]; exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm'_ne) hp2_gt
      have hfac : m.factorization p = 2 + m'.factorization p := by
        rw [hmul, Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) hm'_ne]
        simp [hp]
      rw [hfac]
      obtain ⟨k, hk⟩ := ih m' hm'_lt hm'_ne hm'_cast
      exact ⟨k + 1, by omega⟩
    · rw [Nat.factorization_eq_zero_of_not_dvd hpm]
      exact ⟨0, rfl⟩

/-- If `u² + v² = D * s²` with `D > 0` and `s ≠ 0`, then every prime `p ≡ 3 (mod 4)`
    divides `D` to an even power. -/
theorem even_factorization_of_sq_add_sq_mul {D : ℕ} {u v s : ℤ}
    (hD : 0 < D) (hs : s ≠ 0) (heq : u ^ 2 + v ^ 2 = (D : ℤ) * s ^ 2)
    {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) :
    Even (D.factorization p) := by
  set sn := s.natAbs
  have hsn : sn ≠ 0 := Int.natAbs_ne_zero.mpr hs
  have hs2 : (s ^ 2 : ℤ) = (sn : ℤ) ^ 2 := by
    simp only [sn]; exact (Int.natAbs_sq s).symm
  have hm_ne : D * sn ^ 2 ≠ 0 := mul_ne_zero (Nat.ne_of_gt hD) (pow_ne_zero 2 hsn)
  have hm_eq : ((D * sn ^ 2 : ℕ) : ℤ) = u ^ 2 + v ^ 2 := by
    push_cast; rw [← hs2, heq]
  have hev := even_fact_sq_add_sq hp hp4 hm_ne hm_eq
  rw [Nat.factorization_mul (Nat.ne_of_gt hD) (pow_ne_zero 2 hsn), Nat.factorization_pow] at hev
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hev
  obtain ⟨r, hr⟩ := hev
  exact ⟨r - sn.factorization p, by omega⟩

private theorem odd_mod_four_eq_one_of_even_3mod4 :
    ∀ {m : ℕ}, m % 2 = 1 → (∀ p : ℕ, p.Prime → p % 4 = 3 → Even (m.factorization p)) →
      m % 4 = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hodd heven
    by_cases hm1 : m = 1
    · subst hm1; decide
    · set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpm : p ∣ m := Nat.minFac_dvd m
      have hp_odd : p % 2 = 1 := by
        by_contra hne
        have : 2 ∣ m := dvd_trans (by omega : 2 ∣ p) hpm
        omega
      have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hp4 with hp1 | hp3
      · set m' := m / p
        have hm'eq : p * m' = m := Nat.mul_div_cancel' hpm
        have hm'ne : m' ≠ 0 := by intro h0; rw [h0, mul_zero] at hm'eq; omega
        have hm'lt : m' < m := Nat.div_lt_self (by omega) hp.one_lt
        have hm'odd : m' % 2 = 1 := by
          have : ¬ 2 ∣ m' := fun hd => by have := hm'eq ▸ dvd_mul_of_dvd_right hd p; omega
          omega
        have hm'even : ∀ r : ℕ, r.Prime → r % 4 = 3 → Even (m'.factorization r) := by
          intro r hr hr3
          have hpr : p ≠ r := by omega
          have hf := congrArg (fun n => n.factorization r) hm'eq
          rw [Nat.factorization_mul hp.ne_zero hm'ne] at hf
          have hpf : p.factorization r = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (fun h => hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp h).symm)
          simp only [Finsupp.coe_add, Pi.add_apply, hpf, zero_add] at hf
          have hr_ev := heven r hr hr3
          rw [← hf] at hr_ev
          exact hr_ev
        have hm'1 := ih m' hm'lt hm'odd hm'even
        rw [← hm'eq, Nat.mul_mod, hp1, hm'1]
      · have hvp_pos : 0 < m.factorization p := hp.factorization_pos_of_dvd (by omega) hpm
        obtain ⟨r, hr⟩ := heven p hp hp3
        have hvp2 : 2 ≤ m.factorization p := by omega
        have hp2m : p ^ 2 ∣ m := (hp.pow_dvd_iff_le_factorization (by omega)).mpr hvp2
        set m' := m / p ^ 2
        have hm'eq : p ^ 2 * m' = m := Nat.mul_div_cancel' hp2m
        have hm'ne : m' ≠ 0 := by intro h0; rw [h0, mul_zero] at hm'eq; omega
        have hp2_gt : 1 < p ^ 2 := by nlinarith [hp.two_le]
        have hm'lt : m' < m := Nat.div_lt_self (by omega) hp2_gt
        have hm'odd : m' % 2 = 1 := by
          have : ¬ 2 ∣ m' := fun hd => by have := hm'eq ▸ dvd_mul_of_dvd_right hd (p ^ 2); omega
          omega
        have hm'even : ∀ r : ℕ, r.Prime → r % 4 = 3 → Even (m'.factorization r) := by
          intro r hr hr3
          have hf := congrArg (fun n => n.factorization r) hm'eq
          rw [Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) hm'ne, Nat.factorization_pow] at hf
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hf
          obtain ⟨t, ht⟩ := heven r hr hr3
          rw [← hf] at ht
          exact ⟨t - p.factorization r, by omega⟩
        have hm'1 := ih m' hm'lt hm'odd hm'even
        have hp2mod : p ^ 2 % 4 = 1 := by rw [Nat.pow_mod, hp3]
        rw [← hm'eq, Nat.mul_mod, hp2mod, hm'1]

/-- If `D = 2^r * q` with `q % 4 = 3`, then `u² + v² = D * s²` has NO solution with `s ≠ 0`
    (regardless of the sign of `D`). -/
theorem no_sq_add_sq_of_odd_mod_four_eq_three {D : ℤ} {r : ℕ} {q : ℤ}
    (hdiv : D = ((2 ^ r : ℕ) : ℤ) * q) (hq : q % 4 = 3)
    {u v s : ℤ} (hs : s ≠ 0) (heq : u ^ 2 + v ^ 2 = D * s ^ 2) : False := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  have hD_nn : 0 ≤ D := by nlinarith [sq_nonneg u, sq_nonneg v]
  have hq_ne : q ≠ 0 := by omega
  have h2_pos : (0 : ℤ) < ((2 ^ r : ℕ) : ℤ) := by positivity
  have hq_pos : 0 < q := by
    have hD_nn' : 0 ≤ ((2 ^ r : ℕ) : ℤ) * q := hdiv ▸ hD_nn
    have hq_nn : 0 ≤ q := nonneg_of_mul_nonneg_right hD_nn' h2_pos
    exact lt_of_le_of_ne hq_nn (Ne.symm hq_ne)
  have hD_pos : 0 < D := by rw [hdiv]; exact mul_pos h2_pos hq_pos
  set qn := q.natAbs
  have hqn_cast : (qn : ℤ) = q := Int.natAbs_of_nonneg (le_of_lt hq_pos)
  have hqn_mod : qn % 4 = 3 := by omega
  have hqn_odd : qn % 2 = 1 := by omega
  set Dn := D.natAbs
  have hDn_cast : (Dn : ℤ) = D := Int.natAbs_of_nonneg hD_nn
  have hDn_pos : 0 < Dn := by omega
  have hDn_eq : Dn = 2 ^ r * qn := by
    have hz : (Dn : ℤ) = ((2 ^ r * qn : ℕ) : ℤ) := by
      rw [hDn_cast, hdiv]; push_cast; rw [hqn_cast]
    exact Int.ofNat.inj hz
  have heq_n : u ^ 2 + v ^ 2 = (Dn : ℤ) * s ^ 2 := by rw [hDn_cast]; exact heq
  have hqn_even : ∀ p : ℕ, p.Prime → p % 4 = 3 → Even (qn.factorization p) := by
    intro p hp hp4
    have hD_ev := even_factorization_of_sq_add_sq_mul hDn_pos hs heq_n hp hp4
    rw [hDn_eq, Nat.factorization_mul (pow_ne_zero r (by decide)) (by omega)] at hD_ev
    have h2p : (2 ^ r).factorization p = 0 := by
      rw [Nat.factorization_pow]
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      have : (2 : ℕ).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (fun h => by
          have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h; omega)
      rw [this, mul_zero]
    simp only [Finsupp.coe_add, Pi.add_apply, h2p, zero_add] at hD_ev
    exact hD_ev
  have hmod1 := odd_mod_four_eq_one_of_even_3mod4 hqn_odd hqn_even
  omega

/-! ### 3. Theorem 1: Universal Rational-Function Family Exclusion (`D(1) < 0`) -/

/-- **Theorem 1 (`D(1) < 0`)**: At base `k = 1`, all digit weights equal `1`, so
    `D(1) = W(1) - B(1)² = -2(c₁c₂ + c₁c₃ + c₂c₃) < 0` for any positive `c₁, c₂, c₃`. -/
theorem thm1_disc_at_base_one_neg (c₁ c₂ c₃ : ℤ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    discB 1 1 1 c₁ c₂ c₃ (c₁ + c₂ + c₃) = -2 * (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) ∧
    discB 1 1 1 c₁ c₂ c₃ (c₁ + c₂ + c₃) < 0 := by
  have hid : discB 1 1 1 c₁ c₂ c₃ (c₁ + c₂ + c₃) = -2 * (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) := by
    unfold discB; ring
  exact ⟨hid, by nlinarith⟩

/-! ### 4. Theorem 2: A1 Symmetric Family (`b = m(1, 1, c₃)`, `s = (0, 1, 0)`) & Odd-Base Laws -/

/-- Discriminant of the A1 symmetric family `b = m(1, 1, c₃)`, `e = (1, 1, e₃)`, `d = (1, 2, e₃)`. -/
def D_A1 (k : ℤ) (e₃ : ℕ) (c₃ : ℤ) : ℤ :=
  discB (k ^ (e₃ + 2)) (k ^ e₃) 1 1 1 c₃ ((k + 1) * k ^ e₃ + c₃)

/-- Exact factored identity for `D_A1`. -/
theorem thm2_D_A1_formula (k : ℤ) (e₃ : ℕ) (c₃ : ℤ) :
    D_A1 k e₃ c₃ = k ^ e₃ * (k ^ (e₃ + 1) * (k ^ 3 - k - 2) - 2 * (k + 1) * c₃) := by
  unfold D_A1 discB
  rw [show k ^ (e₃ + 2) = k ^ e₃ * k ^ 2 by rw [pow_add]]
  rw [show k ^ (e₃ + 1) = k ^ e₃ * k by rw [pow_succ]]
  ring

/-- **Theorem 2(1) (`k ≡ 1 mod 4`, even `c₃` block)**:
    If `k % 4 = 1` and `2 ∣ c₃`, then `D_A1 k e₃ c₃ = 2 * q` with `q % 4 = 3`,
    so `u² + v² = D_A1 * s²` has NO nontrivial integer solution. -/
theorem thm2_odd_base_1mod4_block (k : ℤ) (e₃ : ℕ) (c₃ : ℤ)
    (hk : k % 4 = 1) (hc₃ : 2 ∣ c₃)
    {u v s : ℤ} (hs : s ≠ 0) (heq : u ^ 2 + v ^ 2 = D_A1 k e₃ c₃ * s ^ 2) : False := by
  obtain ⟨c', rfl⟩ := hc₃
  -- Write k = 4*a + 1
  have hk_eq : k = 4 * (k / 4) + 1 := by omega
  set a := k / 4
  -- Show k^3 - k - 2 = 2 * (32*a^3 + 24*a^2 + 4*a - 1) ≡ 2 * 3 (mod 8)
  have hpoly : k ^ 3 - k - 2 = 2 * (32 * a ^ 3 + 24 * a ^ 2 + 4 * a - 1) := by
    rw [hk_eq]; ring
  set q : ℤ := k ^ e₃ * (k ^ (e₃ + 1) * (32 * a ^ 3 + 24 * a ^ 2 + 4 * a - 1) - 2 * (k + 1) * c')
  have hdiv : D_A1 k e₃ (2 * c') = ((2 ^ 1 : ℕ) : ℤ) * q := by
    rw [thm2_D_A1_formula, hpoly]
    push_cast
    simp only [q]
    ring
  have hkp : ∀ n : ℕ, k ^ n % 4 = 1 := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ, Int.mul_emod, ih, hk]; norm_num
  have hq_mod : q % 4 = 3 := by
    simp only [q]
    have h1 : (32 * a ^ 3 + 24 * a ^ 2 + 4 * a - 1) % 4 = 3 := by omega
    have h2 : (2 * (k + 1) * c') % 4 = 0 := by
      have : 4 ∣ 2 * (k + 1) * c' := ⟨(2 * a + 1) * c', by rw [hk_eq]; ring⟩
      exact Int.emod_eq_zero_of_dvd this
    have hprod : (k ^ (e₃ + 1) * (32 * a ^ 3 + 24 * a ^ 2 + 4 * a - 1)) % 4 = 3 := by
      rw [Int.mul_emod, hkp (e₃ + 1), h1]; norm_num
    rw [Int.mul_emod, hkp e₃, Int.sub_emod, hprod, h2]
    norm_num
  exact no_sq_add_sq_of_odd_mod_four_eq_three hdiv hq_mod hs heq

/-- **Theorem 2(2) (`k ≡ 3 mod 4` resonance at `e₃ = 3`, `c₃ = d * k`)**:
    `D_A1 k 3 (d * k) = 2 * k⁴ * M` with `M % 4 = 1` unconditionally. -/
theorem thm2_odd_base_3mod4_resonance (k d : ℤ) (hk : k % 4 = 3) :
    ∃ M : ℤ, D_A1 k 3 (d * k) = 2 * k ^ 4 * M ∧ M % 4 = 1 := by
  have hk_eq : k = 4 * (k / 4) + 3 := by omega
  set a := k / 4
  have hpoly : k ^ 3 - k - 2 = 2 * (32 * a ^ 3 + 72 * a ^ 2 + 52 * a + 11) := by
    rw [hk_eq]; ring
  set M : ℤ := k ^ 3 * (32 * a ^ 3 + 72 * a ^ 2 + 52 * a + 11) - (k + 1) * d
  refine ⟨M, ?_, ?_⟩
  · rw [thm2_D_A1_formula, hpoly]
    simp only [M]; ring
  · simp only [M]
    have hk3 : k ^ 3 % 4 = 3 := by
      have hk2 : (k * k) % 4 = 1 := by rw [Int.mul_emod, hk]; norm_num
      rw [show k ^ 3 = (k * k) * k by ring, Int.mul_emod, hk2, hk]; norm_num
    have h1 : (32 * a ^ 3 + 72 * a ^ 2 + 52 * a + 11) % 4 = 3 := by omega
    have h2 : ((k + 1) * d) % 4 = 0 := by
      have : 4 ∣ (k + 1) * d := ⟨(a + 1) * d, by rw [hk_eq]; ring⟩
      exact Int.emod_eq_zero_of_dvd this
    rw [Int.sub_emod, Int.mul_emod, hk3, h1, h2]
    norm_num

/-! ### 5. Theorem 3: A1 Even-Base `4 ∣ k` Universal Closure & `k = 4^r` Infinite Family -/

private theorem odd_part_mul_mod_four (k _e₃ c₃ : ℕ) :
    let v := k.factorization 2
    let u := k / 2 ^ v
    let t := c₃.factorization 2
    let c_odd := c₃ / 2 ^ t
    k ≠ 0 → c₃ ≠ 0 →
      u % 2 = 1 ∧ c_odd % 2 = 1 ∧ k = 2 ^ v * u ∧ c₃ = 2 ^ t * c_odd := by
  intro v u t c_odd hk hc
  have h2k : 2 ^ v ∣ k := Nat.ordProj_dvd k 2
  have h2c : 2 ^ t ∣ c₃ := Nat.ordProj_dvd c₃ 2
  have hk_eq : k = 2 ^ v * u := (Nat.mul_div_cancel' h2k).symm
  have hc_eq : c₃ = 2 ^ t * c_odd := (Nat.mul_div_cancel' h2c).symm
  have hu_odd : u % 2 = 1 := by
    have hnd : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two hk
    omega
  have hc_odd_m : c_odd % 2 = 1 := by
    have hnd : ¬ 2 ∣ c_odd := Nat.not_dvd_ordCompl Nat.prime_two hc
    omega
  exact ⟨hu_odd, hc_odd_m, hk_eq, hc_eq⟩

private theorem prod_even_3mod4_of_L0_dvd_B0 {k e₃ c₃ : ℕ}
    (hk_pos : 0 < k) (hc_pos : 0 < c₃)
    (hk1 : ∀ p : ℕ, p.Prime → p ∣ (k + 1) → p % 4 = 1)
    (hdiv : c₃ ∣ (k + 1) * k ^ e₃)
    (hev_k : ∀ p : ℕ, p.Prime → p % 4 = 3 → p ∣ k → Even (e₃ * k.factorization p + c₃.factorization p)) :
    let u := k / 2 ^ (k.factorization 2)
    let c_odd := c₃ / 2 ^ (c₃.factorization 2)
    (u ^ e₃ * c_odd) % 4 = 1 := by
  intro u c_odd
  have h2k : 2 ^ (k.factorization 2) ∣ k := Nat.ordProj_dvd k 2
  have h2c : 2 ^ (c₃.factorization 2) ∣ c₃ := Nat.ordProj_dvd c₃ 2
  have hu_odd : u % 2 = 1 := by
    have := Nat.not_dvd_ordCompl Nat.prime_two (Nat.ne_of_gt hk_pos); omega
  have hc_odd : c_odd % 2 = 1 := by
    have := Nat.not_dvd_ordCompl Nat.prime_two (Nat.ne_of_gt hc_pos); omega
  have hu_ne : u ≠ 0 := by omega
  have hc_ne : c_odd ≠ 0 := by omega
  have hprod_odd : (u ^ e₃ * c_odd) % 2 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod, hu_odd, hc_odd]; norm_num
  apply odd_mod_four_eq_one_of_even_3mod4 hprod_odd
  intro p hp hp4
  have hp2 : p ≠ 2 := by omega
  rw [Nat.factorization_mul (pow_ne_zero e₃ hu_ne) hc_ne, Nat.factorization_pow]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  -- u.factorization p = k.factorization p and c_odd.factorization p = c₃.factorization p
  have hfu : u.factorization p = k.factorization p := by
    have hkeq : 2 ^ (k.factorization 2) * u = k := Nat.mul_div_cancel' h2k
    have hf := congrArg (fun n => n.factorization p) hkeq
    rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) hu_ne, Nat.factorization_pow] at hf
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hf
    have h2p : (2 : ℕ).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
    rw [h2p, mul_zero, zero_add] at hf
    exact hf
  have hfc : c_odd.factorization p = c₃.factorization p := by
    have hceq : 2 ^ (c₃.factorization 2) * c_odd = c₃ := Nat.mul_div_cancel' h2c
    have hf := congrArg (fun n => n.factorization p) hceq
    rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) hc_ne, Nat.factorization_pow] at hf
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hf
    have h2p : (2 : ℕ).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
    rw [h2p, mul_zero, zero_add] at hf
    exact hf
  rw [hfu, hfc]
  by_cases hpk : p ∣ k
  · exact hev_k p hp hp4 hpk
  · -- p ∤ k and p ∤ (k+1) (since p % 4 = 3) ⇒ p ∤ c₃
    have hpk1 : ¬ p ∣ (k + 1) := fun h => by have := hk1 p hp h; omega
    have hpc : ¬ p ∣ c₃ := fun h => by
      have hd := dvd_trans h hdiv
      rcases hp.dvd_mul.mp hd with h1 | h2
      · exact hpk1 h1
      · exact hpk (hp.dvd_of_dvd_pow h2)
    rw [Nat.factorization_eq_zero_of_not_dvd hpk, Nat.factorization_eq_zero_of_not_dvd hpc]
    exact ⟨0, by omega⟩

set_option maxHeartbeats 600000 in
/-- **Theorem 3 (Core Universal Closure Theorem — `4 ∣ k` Parity Collision)**:
    If `4 ∣ k`, `0 < k`, every prime factor of `k + 1` is `≡ 1 (mod 4)`, `1 ≤ e₃`, `0 < c₃`,
    and `c₃ ∣ (k + 1) * k ^ e₃` (i.e. `L₀ ∣ B₀`), then `u² + v² = D_A1(k, e₃, c₃) * s²`
    has NO integer solution with `s ≠ 0`. -/
theorem thm3_A1_even_base_4dvd_universal_closure
    {k e₃ c₃ : ℕ} (hk_pos : 0 < k) (h4k : 4 ∣ k) (_he₃ : 1 ≤ e₃) (hc_pos : 0 < c₃)
    (hk1 : ∀ p : ℕ, p.Prime → p ∣ (k + 1) → p % 4 = 1)
    (hdiv : c₃ ∣ (k + 1) * k ^ e₃)
    {u v s : ℤ} (hs : s ≠ 0) (heq : u ^ 2 + v ^ 2 = D_A1 (k : ℤ) e₃ (c₃ : ℤ) * s ^ 2) : False := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  have hD_nn : 0 ≤ D_A1 (k : ℤ) e₃ (c₃ : ℤ) := by nlinarith [sq_nonneg u, sq_nonneg v]
  set v2k := k.factorization 2
  set u_k := k / 2 ^ v2k
  set t := c₃.factorization 2
  set c_odd := c₃ / 2 ^ t
  have ⟨hu_odd, hc_odd, hk_eq, hc_eq⟩ := odd_part_mul_mod_four k e₃ c₃ (Nat.ne_of_gt hk_pos) (Nat.ne_of_gt hc_pos)
  have hv2k : 2 ≤ v2k := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt hk_pos)).mp h4k
  -- Since c₃ ∣ (k+1) * k^e₃ and 2 ∤ (k+1), we have t ≤ v2k * e₃
  have ht_le : t ≤ v2k * e₃ := by
    have hf := (Nat.factorization_le_iff_dvd (Nat.ne_of_gt hc_pos)
      (mul_ne_zero (by omega) (pow_ne_zero e₃ (Nat.ne_of_gt hk_pos)))).mpr hdiv 2
    rw [Nat.factorization_mul (by omega) (pow_ne_zero e₃ (Nat.ne_of_gt hk_pos)),
        Nat.factorization_pow] at hf
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hf
    have h2k1 : (k + 1).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      obtain ⟨m, hm⟩ := h4k; omega
    rw [h2k1, zero_add] at hf
    linarith
  -- Step 1: Factor out 2^(v2k * e₃ + t + 1) from D_A1
  have hgap : t + 2 ≤ v2k * (e₃ + 1) := by nlinarith
  set Δ := v2k * (e₃ + 1) - (t + 2)
  have hΔ : v2k * (e₃ + 1) = t + 2 + Δ := by omega
  obtain ⟨m4, hm4⟩ := h4k
  have hpoly2 : (k : ℤ) ^ 3 - (k : ℤ) - 2 = 2 * (32 * (m4 : ℤ) ^ 3 - 2 * (m4 : ℤ) - 1) := by
    have : (k : ℤ) = 4 * (m4 : ℤ) := by exact_mod_cast hm4
    rw [this]; ring
  set P_half : ℤ := 32 * (m4 : ℤ) ^ 3 - 2 * (m4 : ℤ) - 1
  set Q_inner : ℤ := ((2 ^ (Δ + 2) : ℕ) : ℤ) * (u_k : ℤ) ^ (e₃ + 1) * P_half - ((k : ℤ) + 1) * (c_odd : ℤ)
  set Q_tot : ℤ := (u_k : ℤ) ^ e₃ * Q_inner
  have hD_fact : D_A1 (k : ℤ) e₃ (c₃ : ℤ) = ((2 ^ (v2k * e₃ + t + 1) : ℕ) : ℤ) * Q_tot := by
    rw [thm2_D_A1_formula, hpoly2]
    have hk_z : (k : ℤ) = ((2 ^ v2k : ℕ) : ℤ) * (u_k : ℤ) := by exact_mod_cast hk_eq
    have hc_z : (c₃ : ℤ) = ((2 ^ t : ℕ) : ℤ) * (c_odd : ℤ) := by exact_mod_cast hc_eq
    nth_rw 1 [hk_z]
    nth_rw 1 [hk_z]
    rw [hc_z, mul_pow, mul_pow]
    have hpow1 : (((2 ^ v2k : ℕ) : ℤ) ^ e₃) = ((2 ^ (v2k * e₃) : ℕ) : ℤ) := by
      push_cast; rw [← pow_mul]
    have hpow2 : (((2 ^ v2k : ℕ) : ℤ) ^ (e₃ + 1)) = ((2 ^ (t + 2 + Δ) : ℕ) : ℤ) := by
      push_cast; rw [← pow_mul, hΔ]
    rw [hpow1, hpow2]
    simp only [Q_tot, Q_inner]
    push_cast
    rw [show (2 : ℤ) ^ (v2k * e₃ + t + 1) = (2 : ℤ) ^ (v2k * e₃) * (2 : ℤ) ^ t * 2 by
      rw [pow_add, pow_add, pow_one]]
    rw [show (2 : ℤ) ^ (t + 2 + Δ) = (2 : ℤ) ^ t * (2 : ℤ) ^ (Δ + 2) by
      rw [← pow_add]; congr 1; omega]
    ring
  -- Step 2: Check Q_inner % 4 = -(c_odd) % 4 (so Q_tot % 4 ≠ 0, hence D_A1 > 0!)
  have hQ_inner_mod : Q_inner % 4 = (3 * (c_odd : ℤ)) % 4 := by
    simp only [Q_inner]
    have h4_1 : (4 : ℤ) ∣ ((2 ^ (Δ + 2) : ℕ) : ℤ) * (u_k : ℤ) ^ (e₃ + 1) * P_half := by
      refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _
      have : 4 ∣ 2 ^ (Δ + 2) := ⟨2 ^ Δ, by rw [pow_add]; ring⟩
      exact_mod_cast this
    have hk1_mod : ((k : ℤ) + 1) % 4 = 1 := by
      have : (k : ℤ) = 4 * (m4 : ℤ) := by exact_mod_cast hm4
      omega
    have h0 : (((2 ^ (Δ + 2) : ℕ) : ℤ) * (u_k : ℤ) ^ (e₃ + 1) * P_half) % 4 = 0 :=
      Int.emod_eq_zero_of_dvd h4_1
    rw [Int.sub_emod, h0, Int.mul_emod, hk1_mod]
    omega
  have hQ_tot_odd : Q_tot % 2 = 1 := by
    simp only [Q_tot]
    have hcoz : (c_odd : ℤ) % 2 = 1 := by exact_mod_cast hc_odd
    have h1 : Q_inner % 2 = 1 := by omega
    have h2 : (u_k : ℤ) ^ e₃ % 2 = 1 := by
      have : (u_k ^ e₃ : ℕ) % 2 = 1 := by rw [Nat.pow_mod, hu_odd]; norm_num
      exact_mod_cast this
    rw [Int.mul_emod, h2, h1]; norm_num
  have hQ_tot_ne : Q_tot ≠ 0 := by omega
  have hD_pos : 0 < D_A1 (k : ℤ) e₃ (c₃ : ℤ) := by
    have h2pos : (0 : ℤ) < ((2 ^ (v2k * e₃ + t + 1) : ℕ) : ℤ) := by positivity
    have hQnn : 0 ≤ Q_tot := by nlinarith
    have hQpos : 0 < Q_tot := lt_of_le_of_ne hQnn (Ne.symm hQ_tot_ne)
    nlinarith
  -- Step 3: For every prime q ≡ 3 (mod 4) dividing k, show v_q(D_A1) = e₃ * v_q(k) + v_q(c₃) is even!
  set Dn := (D_A1 (k : ℤ) e₃ (c₃ : ℤ)).natAbs
  have hDn_cast : (Dn : ℤ) = D_A1 (k : ℤ) e₃ (c₃ : ℤ) := Int.natAbs_of_nonneg (le_of_lt hD_pos)
  have hDn_pos : 0 < Dn := by omega
  have heq_n : u ^ 2 + v ^ 2 = (Dn : ℤ) * s ^ 2 := by rw [hDn_cast]; exact heq
  have hev_k : ∀ q : ℕ, q.Prime → q % 4 = 3 → q ∣ k →
      Even (e₃ * k.factorization q + c₃.factorization q) := by
    intro q hq hq4 hqk
    have hDn_ev := even_factorization_of_sq_add_sq_mul hDn_pos hs heq_n hq hq4
    -- Rewrite D_A1 = k^e₃ * M_inner with M_inner > 0
    set M_z : ℤ := (k : ℤ) ^ (e₃ + 1) * ((k : ℤ) ^ 3 - (k : ℤ) - 2) - 2 * ((k : ℤ) + 1) * (c₃ : ℤ)
    have hD_eq_M : (Dn : ℤ) = ((k ^ e₃ : ℕ) : ℤ) * M_z := by
      rw [hDn_cast, thm2_D_A1_formula]; push_cast; rfl
    have hk_e3_pos : (0 : ℤ) < ((k ^ e₃ : ℕ) : ℤ) := by positivity
    have hM_pos : 0 < M_z := by nlinarith
    set Mn := M_z.natAbs
    have hMn_cast : (Mn : ℤ) = M_z := Int.natAbs_of_nonneg (le_of_lt hM_pos)
    have hMn_pos : 0 < Mn := by omega
    have hDn_mul : Dn = k ^ e₃ * Mn := by
      have hz : (Dn : ℤ) = ((k ^ e₃ * Mn : ℕ) : ℤ) := by
        rw [hD_eq_M]; push_cast; rw [hMn_cast]
      exact Int.ofNat.inj hz
    have hfac_Dn : Dn.factorization q = e₃ * k.factorization q + Mn.factorization q := by
      rw [hDn_mul, Nat.factorization_mul (pow_ne_zero e₃ (Nat.ne_of_gt hk_pos)) (Nat.ne_of_gt hMn_pos),
          Nat.factorization_pow]
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    -- Show Mn.factorization q = c₃.factorization q!
    have hvqk_pos : 0 < k.factorization q := hq.factorization_pos_of_dvd (Nat.ne_of_gt hk_pos) hqk
    have hq_not_k1 : ¬ q ∣ (k + 1) := fun h => by
      have : q ∣ 1 := (Nat.dvd_add_right hqk).mp h
      exact hq.not_dvd_one this
    have hvc_le : c₃.factorization q ≤ e₃ * k.factorization q := by
      have hf := (Nat.factorization_le_iff_dvd (Nat.ne_of_gt hc_pos)
        (mul_ne_zero (by omega) (pow_ne_zero e₃ (Nat.ne_of_gt hk_pos)))).mpr hdiv q
      rw [Nat.factorization_mul (by omega) (pow_ne_zero e₃ (Nat.ne_of_gt hk_pos)),
          Nat.factorization_pow] at hf
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hf
      rw [Nat.factorization_eq_zero_of_not_dvd hq_not_k1, zero_add] at hf
      exact hf
    set vc := c₃.factorization q
    have hvc_lt : vc < (e₃ + 1) * k.factorization q := by nlinarith
    have hq_dvd_T1 : ((q ^ (vc + 1) : ℕ) : ℤ) ∣ (k : ℤ) ^ (e₃ + 1) * ((k : ℤ) ^ 3 - (k : ℤ) - 2) := by
      have h1 : q ^ (vc + 1) ∣ k ^ (e₃ + 1) := by
        rw [hq.pow_dvd_iff_le_factorization (pow_ne_zero (e₃ + 1) (Nat.ne_of_gt hk_pos)),
            Nat.factorization_pow]
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        omega
      exact dvd_mul_of_dvd_left (by exact_mod_cast h1) _
    have hq_dvd_c : q ^ vc ∣ c₃ :=
      (hq.pow_dvd_iff_le_factorization (Nat.ne_of_gt hc_pos)).mpr (le_refl _)
    have hq_ndvd_c : ¬ q ^ (vc + 1) ∣ c₃ := by
      intro h
      have := (hq.pow_dvd_iff_le_factorization (Nat.ne_of_gt hc_pos)).mp h
      omega
    have hq_dvd_Mn : q ^ vc ∣ Mn := by
      have h1 : ((q ^ vc : ℕ) : ℤ) ∣ (k : ℤ) ^ (e₃ + 1) * ((k : ℤ) ^ 3 - (k : ℤ) - 2) :=
        dvd_trans (by exact_mod_cast Nat.pow_dvd_pow q (Nat.le_succ vc)) hq_dvd_T1
      have h2 : ((q ^ vc : ℕ) : ℤ) ∣ 2 * ((k : ℤ) + 1) * (c₃ : ℤ) :=
        dvd_mul_of_dvd_right (by exact_mod_cast hq_dvd_c) _
      have h3 : ((q ^ vc : ℕ) : ℤ) ∣ (Mn : ℤ) := by
        rw [hMn_cast]; exact dvd_sub h1 h2
      exact Int.natCast_dvd_natCast.mp h3
    have hq_ndvd_Mn : ¬ q ^ (vc + 1) ∣ Mn := by
      intro h
      have h3 : ((q ^ (vc + 1) : ℕ) : ℤ) ∣ (Mn : ℤ) := Int.natCast_dvd_natCast.mpr h
      rw [hMn_cast] at h3
      have h2 : ((q ^ (vc + 1) : ℕ) : ℤ) ∣ 2 * ((k : ℤ) + 1) * (c₃ : ℤ) := by
        have := dvd_sub hq_dvd_T1 h3
        simpa [M_z] using this
      have h2n : q ^ (vc + 1) ∣ (2 * (k + 1)) * c₃ := by
        have : ((q ^ (vc + 1) : ℕ) : ℤ) ∣ (((2 * (k + 1)) * c₃ : ℕ) : ℤ) := by
          push_cast; exact h2
        exact Int.natCast_dvd_natCast.mp this
      have hcop : Nat.Coprime (q ^ (vc + 1)) (2 * (k + 1)) := by
        apply Nat.Coprime.pow_left
        rw [hq.coprime_iff_not_dvd]
        intro hd
        rcases hq.dvd_mul.mp hd with hq2 | hqk1
        · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2; omega
        · exact hq_not_k1 hqk1
      exact hq_ndvd_c (hcop.dvd_of_dvd_mul_left h2n)
    have hMn_vq : Mn.factorization q = vc := by
      have hge := (hq.pow_dvd_iff_le_factorization (Nat.ne_of_gt hMn_pos)).mp hq_dvd_Mn
      have hlt : ¬ (vc + 1 ≤ Mn.factorization q) := fun h =>
        hq_ndvd_Mn ((hq.pow_dvd_iff_le_factorization (Nat.ne_of_gt hMn_pos)).mpr h)
      omega
    rw [hfac_Dn, hMn_vq] at hDn_ev
    exact hDn_ev
  -- Step 4: Therefore (u_k^e₃ * c_odd) % 4 = 1, so Q_tot % 4 = 3 → contradiction!
  have hprod1 : (u_k ^ e₃ * c_odd) % 4 = 1 :=
    prod_even_3mod4_of_L0_dvd_B0 hk_pos hc_pos hk1 hdiv hev_k
  have hQ_tot_mod3 : Q_tot % 4 = 3 := by
    simp only [Q_tot]
    rw [Int.mul_emod, hQ_inner_mod, ← Int.mul_emod]
    have hrew : (u_k : ℤ) ^ e₃ * (3 * (c_odd : ℤ)) = 3 * (((u_k ^ e₃ * c_odd : ℕ) : ℤ)) := by
      push_cast; ring
    rw [hrew, Int.mul_emod]
    have hprod1_z : (((u_k ^ e₃ * c_odd : ℕ) : ℤ)) % 4 = 1 := by exact_mod_cast hprod1
    rw [hprod1_z]
    norm_num
  exact no_sq_add_sq_of_odd_mod_four_eq_three hD_fact hQ_tot_mod3 hs heq

/-- **Theorem 3 Corollary (`k = 4^r` Infinite Family)**:
    For EVERY `r ≥ 1`, `k = 4^r` satisfies `4 ∣ k` and `k + 1 = (2^r)² + 1²`, so every prime
    factor of `k + 1` is `≡ 1 (mod 4)`. Hence ALL bases `k = 4, 16, 64, 256, ...` are 100%
    closed in the A1 symmetric `L₀ ∣ B₀` family for ALL `e₃ ≥ 1`! -/
theorem thm3_cor_pow4_infinite_family {r e₃ c₃ : ℕ} (hr : 1 ≤ r) (he₃ : 1 ≤ e₃) (hc_pos : 0 < c₃)
    (hdiv : c₃ ∣ (4 ^ r + 1) * (4 ^ r) ^ e₃)
    {u v s : ℤ} (hs : s ≠ 0) (heq : u ^ 2 + v ^ 2 = D_A1 ((4 ^ r : ℕ) : ℤ) e₃ (c₃ : ℤ) * s ^ 2) :
    False := by
  have hk_pos : 0 < 4 ^ r := by positivity
  have h4k : 4 ∣ 4 ^ r := ⟨4 ^ (r - 1), by rw [← pow_succ', Nat.sub_add_cancel hr]⟩
  have hk1 : ∀ p : ℕ, p.Prime → p ∣ (4 ^ r + 1) → p % 4 = 1 := by
    intro p hp hpd
    have hp_odd : p % 2 = 1 := by
      by_contra hne
      have h2p : 2 ∣ p := by omega
      have h2_4r1 : 2 ∣ 4 ^ r + 1 := dvd_trans h2p hpd
      have h2_4r : 2 ∣ 4 ^ r := dvd_trans (by decide : 2 ∣ 4) h4k
      have h2_1 : 2 ∣ 1 := (Nat.dvd_add_right h2_4r).mp h2_4r1
      omega
    by_contra hne1
    have hp4 : p % 4 = 3 := by omega
    have hsq : (p : ℤ) ∣ ((2 ^ r : ℕ) : ℤ) ^ 2 + 1 ^ 2 := by
      have : ((2 ^ r : ℕ) : ℤ) ^ 2 + 1 ^ 2 = ((4 ^ r + 1 : ℕ) : ℤ) := by
        push_cast; rw [← pow_mul, mul_comm r 2, pow_mul]; norm_num
      rw [this]
      exact Int.natCast_dvd_natCast.mpr hpd
    have h1 := (dvd_and_dvd_of_dvd_sq_add_sq_int hp hp4 hsq).2
    have h1n : p ∣ 1 := Int.natCast_dvd_natCast.mp h1
    exact hp.not_dvd_one h1n
  exact thm3_A1_even_base_4dvd_universal_closure hk_pos h4k he₃ hc_pos hk1 hdiv hs heq

private theorem all_prime_factors_1mod4_of_coprime_sq_sum {n a b : ℕ}
    (hodd : n % 2 = 1) (heq : a ^ 2 + b ^ 2 = n) (hcop : Nat.Coprime a b) :
    ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1 := by
  intro p hp hpd
  have hp_odd : p % 2 = 1 := by
    by_contra hne
    have h2n : 2 ∣ n := dvd_trans (by omega : 2 ∣ p) hpd
    omega
  by_contra hne1
  have hp4 : p % 4 = 3 := by omega
  have hsq : (p : ℤ) ∣ (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by
    have : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (n : ℤ) := by exact_mod_cast heq
    rw [this]; exact Int.natCast_dvd_natCast.mpr hpd
  obtain ⟨hpa, hpb⟩ := dvd_and_dvd_of_dvd_sq_add_sq_int hp hp4 hsq
  have hpan : p ∣ a := Int.natCast_dvd_natCast.mp hpa
  have hpbn : p ∣ b := Int.natCast_dvd_natCast.mp hpb
  exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpan hpbn)

/-- **Theorem 3 (All 15 Closed Multiples of 4 up to 100)**:
    Every `k ∈ {4, 12, 16, 24, 28, 36, 40, 52, 60, 64, 72, 84, 88, 96, 100}` satisfies
    Theorem 3's closure hypotheses, hence has 0 solutions for ALL `e₃ ≥ 1`. -/
theorem thm3_fifteen_bases_le_100 :
    ∀ k ∈ ([4, 12, 16, 24, 28, 36, 40, 52, 60, 64, 72, 84, 88, 96, 100] : List ℕ),
      0 < k ∧ 4 ∣ k ∧ (∀ p : ℕ, p.Prime → p ∣ (k + 1) → p % 4 = 1) := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, all_prime_factors_1mod4_of_coprime_sq_sum (a := 2) (b := 1) (by decide) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, all_prime_factors_1mod4_of_coprime_sq_sum (a := 3) (b := 2) (by decide) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, all_prime_factors_1mod4_of_coprime_sq_sum (a := 4) (b := 1) (by decide) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, all_prime_factors_1mod4_of_coprime_sq_sum (a := 4) (b := 3) (by decide) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, all_prime_factors_1mod4_of_coprime_sq_sum (a := 5) (b := 2) (by decide) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, all_prime_factors_1mod4_of_coprime_sq_sum (a := 6) (b := 1) (by decide) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, all_prime_factors_1mod4_of_coprime_sq_sum (a := 5) (b := 4) (by decide) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, all_prime_factors_1mod4_of_coprime_sq_sum (a := 7) (b := 2) (by decide) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, all_prime_factors_1mod4_of_coprime_sq_sum (a := 6) (b := 5) (by decide) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, all_prime_factors_1mod4_of_coprime_sq_sum (a := 8) (b := 1) (by decide) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, all_prime_factors_1mod4_of_coprime_sq_sum (a := 8) (b := 3) (by decide) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, all_prime_factors_1mod4_of_coprime_sq_sum (a := 9) (b := 2) (by decide) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, all_prime_factors_1mod4_of_coprime_sq_sum (a := 8) (b := 5) (by decide) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, all_prime_factors_1mod4_of_coprime_sq_sum (a := 9) (b := 4) (by decide) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, all_prime_factors_1mod4_of_coprime_sq_sum (a := 10) (b := 1) (by decide) (by decide) (by decide)⟩

/-! ### 6. Theorem 4: DD Symmetric Family (`s = (0, 0, 1)`) & Lower-Layer Closure -/

/-- Discriminant of the DD symmetric family `b = m(1, 1, c₃)`, `e = (1, 1, e₃)`, `d = (1, 1, e₃ + 1)`. -/
def D_DD (k : ℤ) (e₃ : ℕ) (c₃ : ℤ) : ℤ :=
  discB (k ^ (e₃ + 2)) (k ^ (e₃ + 1)) 1 1 1 c₃ ((k + 1) * k ^ e₃ + c₃)

/-- Exact factored identity for `D_DD`. -/
theorem thm4_D_DD_formula (k : ℤ) (e₃ : ℕ) (c₃ : ℤ) :
    D_DD k e₃ c₃ = k ^ e₃ * (k ^ e₃ * (k ^ 4 - 2 * k - 1) - 2 * (k + 1) * c₃) := by
  unfold D_DD discB
  rw [show k ^ (e₃ + 2) = k ^ e₃ * k ^ 2 by rw [pow_add]]
  rw [show k ^ (e₃ + 1) = k ^ e₃ * k by rw [pow_succ]]
  ring

/-- **Theorem 4 (DD Lower-Layer Closure, `v₂(c₃) ≤ v₂(k) * e₃ - 3`)**:
    Under the same `4 ∣ k` + (`k + 1` all `1 mod 4`) hypothesis as Theorem 3,
    every lower layer `v₂(c₃) + 3 ≤ v₂(k) * e₃` of the DD symmetric `L₀ ∣ B₀` family
    has NO nontrivial integer solution to `u² + v² = D_DD(k, e₃, c₃) * s²`. -/
theorem thm4_DD_lower_layer_closure
    {k e₃ c₃ : ℕ} (hk_pos : 0 < k) (h4k : 4 ∣ k) (_he₃ : 1 ≤ e₃) (hc_pos : 0 < c₃)
    (hk1 : ∀ p : ℕ, p.Prime → p ∣ (k + 1) → p % 4 = 1)
    (hdiv : c₃ ∣ (k + 1) * k ^ e₃)
    (hlow : c₃.factorization 2 + 3 ≤ k.factorization 2 * e₃)
    {u v s : ℤ} (hs : s ≠ 0) (heq : u ^ 2 + v ^ 2 = D_DD (k : ℤ) e₃ (c₃ : ℤ) * s ^ 2) : False := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  have hD_nn : 0 ≤ D_DD (k : ℤ) e₃ (c₃ : ℤ) := by nlinarith [sq_nonneg u, sq_nonneg v]
  set v2k := k.factorization 2
  set u_k := k / 2 ^ v2k
  set t := c₃.factorization 2
  set c_odd := c₃ / 2 ^ t
  have ⟨hu_odd, hc_odd, hk_eq, hc_eq⟩ := odd_part_mul_mod_four k e₃ c₃ (Nat.ne_of_gt hk_pos) (Nat.ne_of_gt hc_pos)
  set Δ := v2k * e₃ - (t + 3)
  have hΔ : v2k * e₃ = t + 3 + Δ := by omega
  set Q_inner : ℤ := ((2 ^ (Δ + 2) : ℕ) : ℤ) * (u_k : ℤ) ^ e₃ * ((k : ℤ) ^ 4 - 2 * (k : ℤ) - 1) - ((k : ℤ) + 1) * (c_odd : ℤ)
  set Q_tot : ℤ := (u_k : ℤ) ^ e₃ * Q_inner
  have hD_fact : D_DD (k : ℤ) e₃ (c₃ : ℤ) = ((2 ^ (v2k * e₃ + t + 1) : ℕ) : ℤ) * Q_tot := by
    rw [thm4_D_DD_formula]
    have hk_z : (k : ℤ) = ((2 ^ v2k : ℕ) : ℤ) * (u_k : ℤ) := by exact_mod_cast hk_eq
    have hc_z : (c₃ : ℤ) = ((2 ^ t : ℕ) : ℤ) * (c_odd : ℤ) := by exact_mod_cast hc_eq
    nth_rw 1 [hk_z]
    nth_rw 1 [hk_z]
    rw [hc_z, mul_pow]
    have hpow1 : (((2 ^ v2k : ℕ) : ℤ) ^ e₃) = ((2 ^ (v2k * e₃) : ℕ) : ℤ) := by
      push_cast; rw [← pow_mul]
    rw [hpow1]
    simp only [Q_tot, Q_inner]
    push_cast
    rw [show (2 : ℤ) ^ (v2k * e₃ + t + 1) = (2 : ℤ) ^ (v2k * e₃) * (2 : ℤ) ^ t * 2 by
      rw [pow_add, pow_add, pow_one]]
    have hsplit : (2 : ℤ) ^ (v2k * e₃) = (2 : ℤ) ^ t * 2 * (2 : ℤ) ^ (Δ + 2) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    calc
      (2 : ℤ) ^ (v2k * e₃) * (u_k : ℤ) ^ e₃ *
          ((2 : ℤ) ^ (v2k * e₃) * (u_k : ℤ) ^ e₃ * ((k : ℤ) ^ 4 - 2 * (k : ℤ) - 1) -
            2 * ((k : ℤ) + 1) * ((2 : ℤ) ^ t * (c_odd : ℤ)))
        = (2 : ℤ) ^ (v2k * e₃) * (u_k : ℤ) ^ e₃ *
            ((2 : ℤ) ^ t * 2 * (2 : ℤ) ^ (Δ + 2) * (u_k : ℤ) ^ e₃ * ((k : ℤ) ^ 4 - 2 * (k : ℤ) - 1) -
              2 * ((k : ℤ) + 1) * ((2 : ℤ) ^ t * (c_odd : ℤ))) := by rw [← hsplit]
      _ = (2 : ℤ) ^ (v2k * e₃) * (2 : ℤ) ^ t * 2 *
            ((u_k : ℤ) ^ e₃ * ((2 : ℤ) ^ (Δ + 2) * (u_k : ℤ) ^ e₃ * ((k : ℤ) ^ 4 - 2 * (k : ℤ) - 1) -
              ((k : ℤ) + 1) * (c_odd : ℤ))) := by ring
  obtain ⟨m4, hm4⟩ := h4k
  have hQ_inner_mod : Q_inner % 4 = (3 * (c_odd : ℤ)) % 4 := by
    simp only [Q_inner]
    have h4_1 : (4 : ℤ) ∣ ((2 ^ (Δ + 2) : ℕ) : ℤ) * (u_k : ℤ) ^ e₃ * ((k : ℤ) ^ 4 - 2 * (k : ℤ) - 1) := by
      refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _
      have : 4 ∣ 2 ^ (Δ + 2) := ⟨2 ^ Δ, by rw [pow_add]; ring⟩
      exact_mod_cast this
    have hk1_mod : ((k : ℤ) + 1) % 4 = 1 := by
      have : (k : ℤ) = 4 * (m4 : ℤ) := by exact_mod_cast hm4
      omega
    have h0 : (((2 ^ (Δ + 2) : ℕ) : ℤ) * (u_k : ℤ) ^ e₃ * ((k : ℤ) ^ 4 - 2 * (k : ℤ) - 1)) % 4 = 0 :=
      Int.emod_eq_zero_of_dvd h4_1
    rw [Int.sub_emod, h0, Int.mul_emod, hk1_mod]
    omega
  have hQ_tot_odd : Q_tot % 2 = 1 := by
    simp only [Q_tot]
    have hcoz : (c_odd : ℤ) % 2 = 1 := by exact_mod_cast hc_odd
    have h1 : Q_inner % 2 = 1 := by omega
    have h2 : (u_k : ℤ) ^ e₃ % 2 = 1 := by
      have : (u_k ^ e₃ : ℕ) % 2 = 1 := by rw [Nat.pow_mod, hu_odd]; norm_num
      exact_mod_cast this
    rw [Int.mul_emod, h2, h1]; norm_num
  have hQ_tot_ne : Q_tot ≠ 0 := by omega
  have hD_pos : 0 < D_DD (k : ℤ) e₃ (c₃ : ℤ) := by
    have h2pos : (0 : ℤ) < ((2 ^ (v2k * e₃ + t + 1) : ℕ) : ℤ) := by positivity
    have hQnn : 0 ≤ Q_tot := by nlinarith
    have hQpos : 0 < Q_tot := lt_of_le_of_ne hQnn (Ne.symm hQ_tot_ne)
    nlinarith
  -- Note: for q ≡ 3 (mod 4) dividing k, v_q(k^e₃) = e₃*v_q(k) ≥ v_q(c₃) could tie ONLY if v_q(c₃) = e₃*v_q(k)!
  -- Wait: check if v_q(c₃) = e₃*v_q(k) is possible!
  -- If v_q(c₃) = e₃*v_q(k), then e₃*v_q(k) + v_q(c₃) = 2 * e₃ * v_q(k) is AUTOMATICALLY EVEN!!
  -- And if v_q(c₃) < e₃*v_q(k), then v_q(T₁) = e₃*v_q(k) > v_q(c₃) = v_q(T₂), so v_q(D_DD) = e₃*v_q(k) + v_q(c₃) is even!!
  -- WHOA! That handles BOTH cases cleanly!
  set Dn := (D_DD (k : ℤ) e₃ (c₃ : ℤ)).natAbs
  have hDn_cast : (Dn : ℤ) = D_DD (k : ℤ) e₃ (c₃ : ℤ) := Int.natAbs_of_nonneg (le_of_lt hD_pos)
  have hDn_pos : 0 < Dn := by omega
  have heq_n : u ^ 2 + v ^ 2 = (Dn : ℤ) * s ^ 2 := by rw [hDn_cast]; exact heq
  have hev_k : ∀ q : ℕ, q.Prime → q % 4 = 3 → q ∣ k →
      Even (e₃ * k.factorization q + c₃.factorization q) := by
    intro q hq hq4 hqk
    have hq_not_k1 : ¬ q ∣ (k + 1) := fun h => hq.not_dvd_one ((Nat.dvd_add_right hqk).mp h)
    have hvc_le : c₃.factorization q ≤ e₃ * k.factorization q := by
      have hf := (Nat.factorization_le_iff_dvd (Nat.ne_of_gt hc_pos)
        (mul_ne_zero (by omega) (pow_ne_zero e₃ (Nat.ne_of_gt hk_pos)))).mpr hdiv q
      rw [Nat.factorization_mul (by omega) (pow_ne_zero e₃ (Nat.ne_of_gt hk_pos)),
          Nat.factorization_pow] at hf
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hf
      rw [Nat.factorization_eq_zero_of_not_dvd hq_not_k1, zero_add] at hf
      exact hf
    by_cases htie : c₃.factorization q = e₃ * k.factorization q
    · exact ⟨e₃ * k.factorization q, by omega⟩
    · have hDn_ev := even_factorization_of_sq_add_sq_mul hDn_pos hs heq_n hq hq4
      set M_z : ℤ := (k : ℤ) ^ e₃ * ((k : ℤ) ^ 4 - 2 * (k : ℤ) - 1) - 2 * ((k : ℤ) + 1) * (c₃ : ℤ)
      have hD_eq_M : (Dn : ℤ) = ((k ^ e₃ : ℕ) : ℤ) * M_z := by
        rw [hDn_cast, thm4_D_DD_formula]; push_cast; rfl
      have hk_e3_pos : (0 : ℤ) < ((k ^ e₃ : ℕ) : ℤ) := by positivity
      have hM_pos : 0 < M_z := by nlinarith
      set Mn := M_z.natAbs
      have hMn_cast : (Mn : ℤ) = M_z := Int.natAbs_of_nonneg (le_of_lt hM_pos)
      have hMn_pos : 0 < Mn := by omega
      have hDn_mul : Dn = k ^ e₃ * Mn := by
        have hz : (Dn : ℤ) = ((k ^ e₃ * Mn : ℕ) : ℤ) := by
          rw [hD_eq_M]; push_cast; rw [hMn_cast]
        exact Int.ofNat.inj hz
      have hfac_Dn : Dn.factorization q = e₃ * k.factorization q + Mn.factorization q := by
        rw [hDn_mul, Nat.factorization_mul (pow_ne_zero e₃ (Nat.ne_of_gt hk_pos)) (Nat.ne_of_gt hMn_pos),
            Nat.factorization_pow]
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      set vc := c₃.factorization q
      have hvc_lt : vc < e₃ * k.factorization q := by omega
      have hq_dvd_T1 : ((q ^ (vc + 1) : ℕ) : ℤ) ∣ (k : ℤ) ^ e₃ * ((k : ℤ) ^ 4 - 2 * (k : ℤ) - 1) := by
        have h1 : q ^ (vc + 1) ∣ k ^ e₃ := by
          rw [hq.pow_dvd_iff_le_factorization (pow_ne_zero e₃ (Nat.ne_of_gt hk_pos)),
              Nat.factorization_pow]
          simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
          omega
        exact dvd_mul_of_dvd_left (by exact_mod_cast h1) _
      have hq_dvd_c : q ^ vc ∣ c₃ := Nat.ordProj_dvd c₃ q
      have hq_ndvd_c : ¬ q ^ (vc + 1) ∣ c₃ := fun h => by
        have := (hq.pow_dvd_iff_le_factorization (Nat.ne_of_gt hc_pos)).mp h; omega
      have hq_dvd_Mn : q ^ vc ∣ Mn := by
        have h1 : ((q ^ vc : ℕ) : ℤ) ∣ (k : ℤ) ^ e₃ * ((k : ℤ) ^ 4 - 2 * (k : ℤ) - 1) :=
          dvd_trans (by exact_mod_cast Nat.pow_dvd_pow q (Nat.le_succ vc)) hq_dvd_T1
        have h2 : ((q ^ vc : ℕ) : ℤ) ∣ 2 * ((k : ℤ) + 1) * (c₃ : ℤ) :=
          dvd_mul_of_dvd_right (by exact_mod_cast hq_dvd_c) _
        have h3 : ((q ^ vc : ℕ) : ℤ) ∣ (Mn : ℤ) := by rw [hMn_cast]; exact dvd_sub h1 h2
        exact Int.natCast_dvd_natCast.mp h3
      have hq_ndvd_Mn : ¬ q ^ (vc + 1) ∣ Mn := by
        intro h
        have h3 : ((q ^ (vc + 1) : ℕ) : ℤ) ∣ (Mn : ℤ) := Int.natCast_dvd_natCast.mpr h
        rw [hMn_cast] at h3
        have h2 : ((q ^ (vc + 1) : ℕ) : ℤ) ∣ 2 * ((k : ℤ) + 1) * (c₃ : ℤ) := by
          have := dvd_sub hq_dvd_T1 h3; simpa [M_z] using this
        have h2n : q ^ (vc + 1) ∣ (2 * (k + 1)) * c₃ := by
          have : ((q ^ (vc + 1) : ℕ) : ℤ) ∣ (((2 * (k + 1)) * c₃ : ℕ) : ℤ) := by
            push_cast; exact h2
          exact Int.natCast_dvd_natCast.mp this
        have hcop : Nat.Coprime (q ^ (vc + 1)) (2 * (k + 1)) := by
          apply Nat.Coprime.pow_left
          rw [hq.coprime_iff_not_dvd]
          intro hd
          rcases hq.dvd_mul.mp hd with hq2 | hqk1
          · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2; omega
          · exact hq_not_k1 hqk1
        exact hq_ndvd_c (hcop.dvd_of_dvd_mul_left h2n)
      have hMn_vq : Mn.factorization q = vc := by
        have hge := (hq.pow_dvd_iff_le_factorization (Nat.ne_of_gt hMn_pos)).mp hq_dvd_Mn
        have hlt : ¬ (vc + 1 ≤ Mn.factorization q) := fun h =>
          hq_ndvd_Mn ((hq.pow_dvd_iff_le_factorization (Nat.ne_of_gt hMn_pos)).mpr h)
        omega
      rw [hfac_Dn, hMn_vq] at hDn_ev
      exact hDn_ev
  have hprod1 : (u_k ^ e₃ * c_odd) % 4 = 1 :=
    prod_even_3mod4_of_L0_dvd_B0 hk_pos hc_pos hk1 hdiv hev_k
  have hQ_tot_mod3 : Q_tot % 4 = 3 := by
    simp only [Q_tot]
    rw [Int.mul_emod, hQ_inner_mod, ← Int.mul_emod]
    have hrew : (u_k : ℤ) ^ e₃ * (3 * (c_odd : ℤ)) = 3 * (((u_k ^ e₃ * c_odd : ℕ) : ℤ)) := by
      push_cast; ring
    rw [hrew, Int.mul_emod]
    have hprod1_z : (((u_k ^ e₃ * c_odd : ℕ) : ℤ)) % 4 = 1 := by exact_mod_cast hprod1
    rw [hprod1_z]
    norm_num
  exact no_sq_add_sq_of_odd_mod_four_eq_three hD_fact hQ_tot_mod3 hs heq

end ConcatConjecture.MultiBase
