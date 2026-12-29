import ConcatConjecture.Foundations.NormMod9
namespace ConcatConjecture

/-! ### Valuation & arithmetic helpers for Theorems F1–F6 -/

private theorem factorization_ten_pow_two (k : ℕ) : (10 ^ k).factorization 2 = k := by
  rw [Nat.factorization_pow]
  have h10 : (10 : ℕ).factorization 2 = 1 := by
    rw [show (10 : ℕ) = 2 * 5 by decide, Nat.factorization_mul (by decide) (by decide)]
    simp [Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 5)]
  simp [h10]

private theorem factorization_ten_pow_five (k : ℕ) : (10 ^ k).factorization 5 = k := by
  rw [Nat.factorization_pow]
  have h5p : Nat.Prime 5 := by decide
  have h10 : (10 : ℕ).factorization 5 = 1 := by
    rw [show (10 : ℕ) = 2 * 5 by decide, Nat.factorization_mul (by decide) (by decide)]
    simp [Nat.Prime.factorization_self h5p,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2)]
  simp [h10]

private theorem factorization_add_of_lt {p x y : ℕ} (hp : p.Prime) (hx : x ≠ 0)
    (hlt : x.factorization p < y.factorization p) :
    (x + y).factorization p = x.factorization p := by
  set k := x.factorization p
  have hne : x + y ≠ 0 := by omega
  have hkx : p ^ k ∣ x := Nat.ordProj_dvd x p
  have hk1y : p ^ (k + 1) ∣ y := by
    by_cases hy : y = 0
    · simp [hy]
    · exact (hp.pow_dvd_iff_le_factorization hy).mpr hlt
  have hky : p ^ k ∣ y := dvd_trans (Nat.pow_dvd_pow p (Nat.le_succ k)) hk1y
  have hdvd : p ^ k ∣ x + y := dvd_add hkx hky
  have hndvd : ¬ p ^ (k + 1) ∣ x + y := by
    intro hdiv
    have := (Nat.dvd_add_left hk1y).mp hdiv
    have := (hp.pow_dvd_iff_le_factorization hx).mp this
    omega
  have hge := (hp.pow_dvd_iff_le_factorization hne).mp hdvd
  have hlt' : ¬ k + 1 ≤ (x + y).factorization p := fun hle =>
    hndvd ((hp.pow_dvd_iff_le_factorization hne).mpr hle)
  omega

private theorem factorization_eq_of_add_eq_of_lt {p x y z : ℕ} (hp : p.Prime)
    (hx : x ≠ 0) (hz : z ≠ 0) (heq : x + y = z)
    (hlt : x.factorization p < z.factorization p) :
    y.factorization p = x.factorization p := by
  have hy : y ≠ 0 := by intro h0; rw [h0, add_zero] at heq; subst heq; exact lt_irrefl _ hlt
  set k := x.factorization p
  have hkx : p ^ k ∣ x := Nat.ordProj_dvd x p
  have hk1z : p ^ (k + 1) ∣ z := (hp.pow_dvd_iff_le_factorization hz).mpr hlt
  have hkz : p ^ k ∣ z := dvd_trans (Nat.pow_dvd_pow p (Nat.le_succ k)) hk1z
  have hky : p ^ k ∣ y := (Nat.dvd_add_right hkx).mp (heq.symm ▸ hkz)
  have hnk1y : ¬ p ^ (k + 1) ∣ y := by
    intro hdiv
    have hx1 : p ^ (k + 1) ∣ x := (Nat.dvd_add_left hdiv).mp (heq.symm ▸ hk1z)
    have := (hp.pow_dvd_iff_le_factorization hx).mp hx1
    omega
  have hge := (hp.pow_dvd_iff_le_factorization hy).mp hky
  have hlt' : ¬ k + 1 ≤ y.factorization p := fun hle =>
    hnk1y ((hp.pow_dvd_iff_le_factorization hy).mpr hle)
  omega

private theorem le_factorization_of_add_eq {p x y z k : ℕ} (hp : p.Prime)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (heq : x + y = z)
    (hkx : k ≤ x.factorization p) (hkz : k ≤ z.factorization p) :
    k ≤ y.factorization p := by
  have dx : p ^ k ∣ x := (hp.pow_dvd_iff_le_factorization hx).mpr hkx
  have dz : p ^ k ∣ z := (hp.pow_dvd_iff_le_factorization hz).mpr hkz
  have dy : p ^ k ∣ y := (Nat.dvd_add_right dx).mp (heq.symm ▸ dz)
  exact (hp.pow_dvd_iff_le_factorization hy).mp dy

private theorem odd_div_ordProj_two' {n : ℕ} (hn : n ≠ 0) :
    (n / 2 ^ n.factorization 2) % 2 = 1 := by
  set k := n.factorization 2
  have hdvd : 2 ^ k ∣ n := Nat.ordProj_dvd n 2
  have hndvd : ¬ 2 ∣ n / 2 ^ k := by
    intro h2
    have hmul : 2 ^ (k + 1) ∣ n := by
      rw [pow_succ]; rcases h2 with ⟨q, hq⟩; refine ⟨q, ?_⟩
      calc n = 2 ^ k * (n / 2 ^ k) := (Nat.mul_div_cancel' hdvd).symm
        _ = 2 ^ k * (2 * q) := by rw [hq]
        _ = 2 ^ k * 2 * q := by ring
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp hmul
    omega
  omega

private theorem sq_mod_four' (n : ℕ) : n ^ 2 % 4 = n % 2 := by
  have hm := Nat.mod_lt n (by decide : 0 < 4)
  rw [Nat.pow_mod]
  have : n % 2 = (n % 4) % 2 := by omega
  rw [this]; generalize n % 4 = r at hm ⊢; interval_cases r <;> decide

private theorem sq_mod_eight_odd' {n : ℕ} (h : n % 2 = 1) : n ^ 2 % 8 = 1 := by
  have hm := Nat.mod_lt n (by decide : 0 < 8)
  rw [Nat.pow_mod]
  have h2 : (n % 8) % 2 = 1 := by omega
  generalize n % 8 = r at hm h2 ⊢; interval_cases r <;> simp_all

private theorem factorization_two_sq_add_sq' {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x ^ 2 + y ^ 2).factorization 2 =
      if x.factorization 2 = y.factorization 2 then 2 * x.factorization 2 + 1
      else 2 * min (x.factorization 2) (y.factorization 2) := by
  have hne : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  by_cases heq : x.factorization 2 = y.factorization 2
  · simp only [heq, ↓reduceIte]
    set k := x.factorization 2
    have hdx : 2 ^ k ∣ x := Nat.ordProj_dvd x 2
    have hdy : 2 ^ k ∣ y := by rw [heq]; exact Nat.ordProj_dvd y 2
    set o₁ := x / 2 ^ k
    set o₂ := y / 2 ^ k
    have ho1 : o₁ % 2 = 1 := odd_div_ordProj_two' hx
    have ho2 : o₂ % 2 = 1 := by have := odd_div_ordProj_two' hy; rwa [← heq] at this
    have hmul : x ^ 2 + y ^ 2 = 2 ^ (2 * k) * (o₁ ^ 2 + o₂ ^ 2) := by
      have ex : x = 2 ^ k * o₁ := (Nat.mul_div_cancel' hdx).symm
      have ey : y = 2 ^ k * o₂ := (Nat.mul_div_cancel' hdy).symm
      rw [ex, ey, mul_pow, mul_pow, ← mul_add, ← pow_mul, mul_comm k 2]
    have hsne : o₁ ^ 2 + o₂ ^ 2 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmul; exact hne hmul
    have hs_mod4 : (o₁ ^ 2 + o₂ ^ 2) % 4 = 2 := by
      rw [Nat.add_mod, sq_mod_four', sq_mod_four', ho1, ho2]
    have hvs : (o₁ ^ 2 + o₂ ^ 2).factorization 2 = 1 := by
      have hge : 1 ≤ (o₁ ^ 2 + o₂ ^ 2).factorization 2 :=
        (Nat.prime_two.dvd_iff_one_le_factorization hsne).mp (by omega)
      have hlt : ¬ 2 ≤ (o₁ ^ 2 + o₂ ^ 2).factorization 2 := fun hle => by
        have h4 : 2 ^ 2 ∣ o₁ ^ 2 + o₂ ^ 2 :=
          (Nat.prime_two.pow_dvd_iff_le_factorization hsne).mpr hle
        omega
      omega
    rw [hmul, Nat.factorization_mul (pow_ne_zero _ (by decide)) hsne]
    simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow_self Nat.prime_two, hvs]
    rw [heq]
  · simp only [heq, ↓reduceIte]
    have hfx2 : (x ^ 2).factorization 2 = 2 * x.factorization 2 := by
      rw [Nat.factorization_pow]; simp
    have hfy2 : (y ^ 2).factorization 2 = 2 * y.factorization 2 := by
      rw [Nat.factorization_pow]; simp
    by_cases hlt : x.factorization 2 < y.factorization 2
    · rw [min_eq_left (Nat.le_of_lt hlt)]
      have := factorization_add_of_lt Nat.prime_two (pow_ne_zero 2 hx)
        (by omega : (x ^ 2).factorization 2 < (y ^ 2).factorization 2)
      omega
    · have hgt : y.factorization 2 < x.factorization 2 := by omega
      rw [min_eq_right (Nat.le_of_lt hgt), add_comm]
      have := factorization_add_of_lt Nat.prime_two (pow_ne_zero 2 hy)
        (by omega : (y ^ 2).factorization 2 < (x ^ 2).factorization 2)
      omega

private theorem odd_mod_four_eq_one_of_even_mod_four_eq_three :
    ∀ m : ℕ, m % 2 = 1 →
      (∀ r : ℕ, r.Prime → r % 4 = 3 → Even (m.factorization r)) →
      m % 4 = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hodd heven
    by_cases hm1 : m = 1
    · subst hm1; decide
    · have hmgt : 1 < m := by omega
      set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpm : p ∣ m := Nat.minFac_dvd m
      have hp_odd : p % 2 = 1 := by
        by_contra hne
        have h2p : 2 ∣ p := by omega
        have h2m : 2 ∣ m := dvd_trans h2p hpm
        omega
      have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hp4 with hp1 | hp3
      · set m' := m / p
        have hm'eq : p * m' = m := Nat.mul_div_cancel' hpm
        have hm'ne : m' ≠ 0 := by intro h0; rw [h0, mul_zero] at hm'eq; omega
        have hm'lt : m' < m := Nat.div_lt_self (by omega) hp.one_lt
        have hm'odd : m' % 2 = 1 := by
          have h2 : ¬ 2 ∣ m' := fun hd => by
            have := hm'eq ▸ dvd_mul_of_dvd_right hd p; omega
          omega
        have hm'even : ∀ r : ℕ, r.Prime → r % 4 = 3 → Even (m'.factorization r) := by
          intro r hr hr3
          have hpr : p ≠ r := by omega
          have hfac := congrArg (fun n => n.factorization r) hm'eq
          rw [Nat.factorization_mul hp.ne_zero hm'ne] at hfac
          simp only [Finsupp.coe_add, Pi.add_apply, hp.factorization,
            Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => absurd h hpr), zero_add] at hfac
          rw [hfac]; exact heven r hr hr3
        have hm'4 := ih m' hm'lt hm'odd hm'even
        rw [← hm'eq, Nat.mul_mod, hp1, hm'4]
      · have hv_ge1 : 1 ≤ m.factorization p :=
          (hp.dvd_iff_one_le_factorization (by omega)).mp hpm
        obtain ⟨k, hk⟩ := heven p hp hp3
        have hv_ge2 : 2 ≤ m.factorization p := by omega
        have hp2m : p ^ 2 ∣ m := (hp.pow_dvd_iff_le_factorization (by omega)).mpr hv_ge2
        set m' := m / p ^ 2
        have hm'eq : p ^ 2 * m' = m := Nat.mul_div_cancel' hp2m
        have hm'ne : m' ≠ 0 := by intro h0; rw [h0, mul_zero] at hm'eq; omega
        have hp2_gt1 : 1 < p ^ 2 := by nlinarith [hp.two_le]
        have hm'lt : m' < m := Nat.div_lt_self (by omega) hp2_gt1
        have hm'odd : m' % 2 = 1 := by
          have h2 : ¬ 2 ∣ m' := fun hd => by
            have := hm'eq ▸ dvd_mul_of_dvd_right hd (p ^ 2); omega
          omega
        have hm'even : ∀ r : ℕ, r.Prime → r % 4 = 3 → Even (m'.factorization r) := by
          intro r hr hr3
          have hfac := congrArg (fun n => n.factorization r) hm'eq
          rw [Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) hm'ne, Nat.factorization_pow] at hfac
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hfac
          obtain ⟨t, ht⟩ := heven r hr hr3
          exact ⟨t - p.factorization r, by omega⟩
        have hm'4 := ih m' hm'lt hm'odd hm'even
        have hp2_4 : p ^ 2 % 4 = 1 := by rw [Nat.pow_mod, hp3]
        rw [← hm'eq, Nat.mul_mod, hp2_4, hm'4]

namespace IsSolution

variable {a₁ a₂ a₃ b₁ b₂ b₃ : ℕ}

/-! ### Exact tail identities `(Id -)` and `(Id +)` -/

theorem sphereY₃_lt_sphereH (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    sphereY₃ a₃ b₁ b₂ b₃ < sphereH a₁ a₂ a₃ b₁ b₂ b₃ := by
  have hsph := h.sphere_eq
  have hy1 : 0 < sphereY₁ a₁ b₁ b₂ b₃ ^ 2 := Nat.pow_pos h.sphereY₁_pos
  by_contra hle; push Not at hle
  have : sphereH a₁ a₂ a₃ b₁ b₂ b₃ ^ 2 ≤ sphereY₃ a₃ b₁ b₂ b₃ ^ 2 := Nat.pow_le_pow_left hle 2
  omega

/-- Exact identity `(Id -)` in `ℕ` (additive form, no subtraction underflow):
`B * (H - y₃) + C * 10^e₃ * y₃ = L * (a₁ * 10^(d₂ + d₃) + a₂ * 10^d₃)`. -/
theorem tail_id_sub (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    concat3 b₁ b₂ b₃ * (sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃) +
      prefixQ b₁ b₂ * 10 ^ numDigits b₃ * sphereY₃ a₃ b₁ b₂ b₃ =
    qLcm b₁ b₂ b₃ * (a₁ * 10 ^ (numDigits a₂ + numDigits a₃) + a₂ * 10 ^ numDigits a₃) := by
  have hlt := h.sphereY₃_lt_sphereH
  have h1 : concat3 b₁ b₂ b₃ * (sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃) +
      concat3 b₁ b₂ b₃ * sphereY₃ a₃ b₁ b₂ b₃ =
      concat3 b₁ b₂ b₃ * sphereH a₁ a₂ a₃ b₁ b₂ b₃ := by
    rw [← mul_add, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
  have h2 : concat3 b₁ b₂ b₃ * sphereH a₁ a₂ a₃ b₁ b₂ b₃ =
      qLcm b₁ b₂ b₃ * (a₁ * 10 ^ (numDigits a₂ + numDigits a₃) + a₂ * 10 ^ numDigits a₃) +
        qLcm b₁ b₂ b₃ * a₃ := by
    rw [mul_comm, ← h.word_eq, concat3_eq]; ring
  have h3 : concat3 b₁ b₂ b₃ * sphereY₃ a₃ b₁ b₂ b₃ =
      prefixQ b₁ b₂ * 10 ^ numDigits b₃ * sphereY₃ a₃ b₁ b₂ b₃ + qLcm b₁ b₂ b₃ * a₃ := by
    calc concat3 b₁ b₂ b₃ * sphereY₃ a₃ b₁ b₂ b₃
        = (b₃ + prefixQ b₁ b₂ * 10 ^ numDigits b₃) * sphereY₃ a₃ b₁ b₂ b₃ := by
          rw [concat3_eq_compC₃, compC₃]
      _ = prefixQ b₁ b₂ * 10 ^ numDigits b₃ * sphereY₃ a₃ b₁ b₂ b₃ +
            sphereY₃ a₃ b₁ b₂ b₃ * b₃ := by ring
      _ = prefixQ b₁ b₂ * 10 ^ numDigits b₃ * sphereY₃ a₃ b₁ b₂ b₃ +
            qLcm b₁ b₂ b₃ * a₃ := by rw [sphereY₃_mul_b₃]
  linarith only [h1, h2, h3]

/-- Exact identity `(Id +)` in `ℕ`:
`B * (H + y₃) = L * (a₁ * 10^(d₂ + d₃) + a₂ * 10^d₃) + (B + b₃) * y₃`. -/
theorem tail_id_add (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    concat3 b₁ b₂ b₃ * (sphereH a₁ a₂ a₃ b₁ b₂ b₃ + sphereY₃ a₃ b₁ b₂ b₃) =
    qLcm b₁ b₂ b₃ * (a₁ * 10 ^ (numDigits a₂ + numDigits a₃) + a₂ * 10 ^ numDigits a₃) +
      (concat3 b₁ b₂ b₃ + b₃) * sphereY₃ a₃ b₁ b₂ b₃ := by
  have h1 : concat3 b₁ b₂ b₃ * sphereH a₁ a₂ a₃ b₁ b₂ b₃ =
      qLcm b₁ b₂ b₃ * (a₁ * 10 ^ (numDigits a₂ + numDigits a₃) + a₂ * 10 ^ numDigits a₃) +
        qLcm b₁ b₂ b₃ * a₃ := by
    rw [mul_comm, ← h.word_eq, concat3_eq]; ring
  have h2 : qLcm b₁ b₂ b₃ * a₃ = b₃ * sphereY₃ a₃ b₁ b₂ b₃ := by
    rw [mul_comm b₃, sphereY₃_mul_b₃]
  linarith only [h1, h2]

theorem sphere_diff_mul_sum (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    (sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃) *
      (sphereH a₁ a₂ a₃ b₁ b₂ b₃ + sphereY₃ a₃ b₁ b₂ b₃) =
    sphereY₁ a₁ b₁ b₂ b₃ ^ 2 + sphereY₂ a₂ b₁ b₂ b₃ ^ 2 := by
  have hsph := h.sphere_eq
  have h1 : sphereH a₁ a₂ a₃ b₁ b₂ b₃ ^ 2 - sphereY₃ a₃ b₁ b₂ b₃ ^ 2 =
      sphereY₁ a₁ b₁ b₂ b₃ ^ 2 + sphereY₂ a₂ b₁ b₂ b₃ ^ 2 := by omega
  rw [← h1, Nat.sq_sub_sq, mul_comm]

/-! ### Theorem F1 + Corollaries F1a & F1c -/

/-- Theorem F1: For `p ∈ {2, 5}`, if `v_p(b₃) > max(v_p(b₁), v_p(b₂))`, then `v_p(B) = v_p(b₃)`. -/
theorem f1_exact_B_valuation (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) {p : ℕ}
    (hp25 : p = 2 ∨ p = 5)
    (hdom : max (b₁.factorization p) (b₂.factorization p) < b₃.factorization p) :
    (concat3 b₁ b₂ b₃).factorization p = b₃.factorization p := by
  have hp : p.Prime := by rcases hp25 with rfl | rfl <;> decide
  have hp10 : p ∣ 10 := by rcases hp25 with rfl | rfl <;> decide
  have hvB := h.concat_b_factorization_eq_of_unique_max₃ hp
    (lt_of_le_of_lt (le_max_left _ _) hdom) (lt_of_le_of_lt (le_max_right _ _) hdom)
  have hpb3 : p ∣ b₃ := Nat.dvd_of_factorization_pos (by omega)
  have hpa3 : ¬ p ∣ a₃ := fun ha => hp.not_dvd_one (h.coprime₃ ▸ Nat.dvd_gcd ha hpb3)
  have hpA : ¬ p ∣ concat3 a₁ a₂ a₃ := by
    have hcon := concat3_modEq_last a₁ a₂ a₃
    have h10d : p ∣ 10 ^ numDigits a₃ :=
      dvd_trans hp10 (dvd_pow_self 10 (Nat.ne_of_gt (numDigits_pos h.a₃_pos)))
    have hmod : concat3 a₁ a₂ a₃ % p = a₃ % p := hcon.of_dvd h10d
    intro hd; apply hpa3; exact Nat.dvd_of_mod_eq_zero (by omega)
  rw [hvB, Nat.factorization_eq_zero_of_not_dvd hpA, add_zero]

/-- Corollary F1a: If `v₂(b₃) > max(v₂(b₁), v₂(b₂))`, then `v₂(C) + numDigits b₃ ≥ v₂(b₃) + 1`. -/
theorem f1a_dyadic_shift_bound (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃)
    (hdom : max (b₁.factorization 2) (b₂.factorization 2) < b₃.factorization 2) :
    b₃.factorization 2 + 1 ≤ (prefixQ b₁ b₂).factorization 2 + numDigits b₃ := by
  have hvB : (concat3 b₁ b₂ b₃).factorization 2 = b₃.factorization 2 :=
    h.f1_exact_B_valuation (Or.inl rfl) hdom
  have hCne : prefixQ b₁ b₂ ≠ 0 := Nat.ne_of_gt (concat2_pos_of_left h.b₁_pos)
  have hb3ne : b₃ ≠ 0 := Nat.ne_of_gt h.b₃_pos
  have hC10_ne : prefixQ b₁ b₂ * 10 ^ numDigits b₃ ≠ 0 :=
    mul_ne_zero hCne (pow_ne_zero _ (by decide))
  have hvC10 : (prefixQ b₁ b₂ * 10 ^ numDigits b₃).factorization 2 =
      (prefixQ b₁ b₂).factorization 2 + numDigits b₃ := by
    rw [Nat.factorization_mul hCne (pow_ne_zero _ (by decide))]
    simp only [Finsupp.coe_add, Pi.add_apply, factorization_ten_pow_two]
  have hBeq : concat3 b₁ b₂ b₃ = b₃ + prefixQ b₁ b₂ * 10 ^ numDigits b₃ := by
    rw [concat3_eq_compC₃, compC₃]
  by_contra hlt; push Not at hlt
  by_cases hstrict : (prefixQ b₁ b₂).factorization 2 + numDigits b₃ < b₃.factorization 2
  · have := factorization_add_of_lt Nat.prime_two hC10_ne (by omega :
      (prefixQ b₁ b₂ * 10 ^ numDigits b₃).factorization 2 < b₃.factorization 2)
    rw [add_comm] at this
    rw [← hBeq] at this
    omega
  · have heq : (prefixQ b₁ b₂ * 10 ^ numDigits b₃).factorization 2 = b₃.factorization 2 := by omega
    set M := b₃.factorization 2
    have hd1 : 2 ^ M ∣ b₃ := Nat.ordProj_dvd b₃ 2
    have hd2 : 2 ^ M ∣ prefixQ b₁ b₂ * 10 ^ numDigits b₃ := by
      rw [← heq]; exact Nat.ordProj_dvd _ 2
    have ho1 : (b₃ / 2 ^ M) % 2 = 1 := odd_div_ordProj_two' hb3ne
    have ho2 : ((prefixQ b₁ b₂ * 10 ^ numDigits b₃) / 2 ^ M) % 2 = 1 := by
      have := odd_div_ordProj_two' hC10_ne; rwa [heq] at this
    have hsum_even : 2 ∣ (b₃ / 2 ^ M) + ((prefixQ b₁ b₂ * 10 ^ numDigits b₃) / 2 ^ M) := by omega
    rcases hsum_even with ⟨q, hq⟩
    have h2M1 : 2 ^ (M + 1) ∣ concat3 b₁ b₂ b₃ := by
      rw [hBeq, pow_succ]; refine ⟨q, ?_⟩
      have e1 : 2 ^ M * (b₃ / 2 ^ M) = b₃ := Nat.mul_div_cancel' hd1
      have e2 : 2 ^ M * ((prefixQ b₁ b₂ * 10 ^ numDigits b₃) / 2 ^ M) =
          prefixQ b₁ b₂ * 10 ^ numDigits b₃ := Nat.mul_div_cancel' hd2
      calc b₃ + prefixQ b₁ b₂ * 10 ^ numDigits b₃
          = 2 ^ M * (b₃ / 2 ^ M + (prefixQ b₁ b₂ * 10 ^ numDigits b₃) / 2 ^ M) := by
            rw [mul_add, e1, e2]
        _ = 2 ^ M * (2 * q) := by rw [hq]
        _ = 2 ^ M * 2 * q := by ring
    have := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.concat_b_pos)).mp h2M1
    omega

/-- Corollary F1c: No solution has `b₁ = k, b₂ = k, b₃ = 2*k` with `1 ≤ k ≤ 4`. -/
theorem f1c_not_scaled_112 (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) {k : ℕ}
    (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    ¬ (b₁ = k ∧ b₂ = k ∧ b₃ = 2 * k) := by
  rintro ⟨hb1, hb2, hb3⟩
  have hm2 : numDigits b₂ = 1 := by
    rw [hb2]; exact (numDigits_eq_iff (by decide : 1 ≤ 1)).mpr ⟨hk1, by omega⟩
  have hm3 : numDigits b₃ = 1 := by
    rw [hb3]; exact (numDigits_eq_iff (by decide : 1 ≤ 1)).mpr ⟨by omega, by omega⟩
  have hBeq : concat3 b₁ b₂ b₃ = 112 * k := by
    rw [concat3_eq, hm2, hm3, hb1, hb2, hb3]; ring
  have hk0 : k ≠ 0 := by omega
  have hv2k : (2 * k).factorization 2 = 1 + k.factorization 2 := by
    rw [Nat.factorization_mul (by decide) hk0]
    simp [Nat.Prime.factorization_self Nat.prime_two]
  have hdom : max (b₁.factorization 2) (b₂.factorization 2) < b₃.factorization 2 := by
    rw [hb1, hb2, hb3]; omega
  have hvB := h.f1_exact_B_valuation (Or.inl rfl) hdom
  rw [hBeq, hb3, Nat.factorization_mul (by decide) hk0] at hvB
  have h112 : (112 : ℕ).factorization 2 = 4 := by
    rw [show (112 : ℕ) = 2 ^ 4 * 7 by decide, Nat.factorization_mul (by decide) (by decide)]
    simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 7), add_zero]
  simp only [Finsupp.coe_add, Pi.add_apply, h112] at hvB
  omega

/-! ### Theorem F2: Universal Odd-Tail 2-adic Structure (All Regimes A2/DD/A1) -/

theorem f2_odd_tail_universal (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) (hodd : Odd b₃) :
    let m := a₃.factorization 2
    let v₁ := a₁.factorization 2
    let v₂ := a₂.factorization 2
    (Odd b₁ ∧ Odd b₂ ∧ Odd (concat3 b₁ b₂ b₃) ∧ Odd (qLcm b₁ b₂ b₃)) ∧
    (m < v₁ ∧ m < v₂) ∧
    ((v₁ = m + 1 ∧ v₂ = m + 1) ∨ (m + 2 ≤ v₁ ∧ m + 2 ≤ v₂)) ∧
    (numDigits b₃ ≤ numDigits a₃ → 2 ≤ numDigits b₃ →
      (sphereY₁ a₁ b₁ b₂ b₃ ^ 2 + sphereY₂ a₂ b₁ b₂ b₃ ^ 2).factorization 2 =
        numDigits b₃ + 2 * m + 1 ∧
      (Even (numDigits b₃) → v₁ = m + numDigits b₃ / 2 ∧ v₂ = m + numDigits b₃ / 2) ∧
      (Odd (numDigits b₃) → v₁ ≠ v₂ ∧ min v₁ v₂ = m + (numDigits b₃ + 1) / 2)) ∧
    (numDigits a₃ < numDigits b₃ →
      numDigits a₃ + 2 * m + 2 ≤
        (sphereY₁ a₁ b₁ b₂ b₃ ^ 2 + sphereY₂ a₂ b₁ b₂ b₃ ^ 2).factorization 2 ∧
      m + numDigits a₃ / 2 + 1 ≤ min v₁ v₂) ∧
    (min (numDigits a₃) (numDigits b₃) + 2 * m ≤ 2 * min v₁ v₂) := by
  intro m v₁ v₂
  obtain ⟨hb1_odd, hb2_odd, _⟩ := h.all_odd_of_odd_b₃ hodd
  have hd1 : 1 ≤ numDigits a₁ := one_le_numDigits h.a₁_pos
  have hd2 : 1 ≤ numDigits a₂ := one_le_numDigits h.a₂_pos
  have hd3 : 1 ≤ numDigits a₃ := one_le_numDigits h.a₃_pos
  have he2 : 1 ≤ numDigits b₂ := one_le_numDigits h.b₂_pos
  have he3 : 1 ≤ numDigits b₃ := one_le_numDigits h.b₃_pos
  have hβ_odd : Odd (concat3 b₁ b₂ b₃) := by
    have hcon := concat3_modEq_last b₁ b₂ b₃
    have h10 : 2 ∣ 10 ^ numDigits b₃ :=
      dvd_trans (by decide : 2 ∣ 10) (dvd_pow_self 10 (by omega))
    have : concat3 b₁ b₂ b₃ % 2 = b₃ % 2 := hcon.of_dvd h10
    rw [Nat.odd_iff] at hodd ⊢; omega
  have hodd_v2 : ∀ {n : ℕ}, Odd n → n.factorization 2 = 0 := fun ho =>
    Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.odd_iff] at ho; omega)
  have hq_odd : Odd (qLcm b₁ b₂ b₃) := by
    have hqfac := h.qLcm_factorization 2
    rw [hodd_v2 hb1_odd, hodd_v2 hb2_odd, hodd_v2 hodd] at hqfac
    have hq0 : (qLcm b₁ b₂ b₃).factorization 2 = 0 := by simpa using hqfac
    have hnd : ¬ 2 ∣ qLcm b₁ b₂ b₃ := fun hd => by
      have := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.ne_of_gt h.qLcm_pos)).mp hd; omega
    rw [Nat.odd_iff]; omega
  have hqdiv_odd : ∀ {b : ℕ}, b ∣ qLcm b₁ b₂ b₃ → Odd (qLcm b₁ b₂ b₃ / b) := by
    intro b hdvd
    have hmul : (qLcm b₁ b₂ b₃ / b) * b = qLcm b₁ b₂ b₃ := Nat.div_mul_cancel hdvd
    have hnd : ¬ 2 ∣ qLcm b₁ b₂ b₃ / b := fun hd => by
      have h2q : 2 ∣ qLcm b₁ b₂ b₃ := hmul ▸ dvd_mul_of_dvd_left hd b
      rw [Nat.odd_iff] at hq_odd; omega
    rw [Nat.odd_iff]; omega
  have hvy1 : (sphereY₁ a₁ b₁ b₂ b₃).factorization 2 = v₁ := by
    unfold sphereY₁
    have ho := hqdiv_odd (b₁_dvd_qLcm (b₁ := b₁) (b₂ := b₂) (b₃ := b₃))
    have hne : qLcm b₁ b₂ b₃ / b₁ ≠ 0 := by intro h0; rw [h0] at ho; exact absurd ho (by decide)
    rw [Nat.factorization_mul hne (Nat.ne_of_gt h.a₁_pos)]
    simp [hodd_v2 ho, v₁]
  have hvy2 : (sphereY₂ a₂ b₁ b₂ b₃).factorization 2 = v₂ := by
    unfold sphereY₂
    have ho := hqdiv_odd (b₂_dvd_qLcm (b₁ := b₁) (b₂ := b₂) (b₃ := b₃))
    have hne : qLcm b₁ b₂ b₃ / b₂ ≠ 0 := by intro h0; rw [h0] at ho; exact absurd ho (by decide)
    rw [Nat.factorization_mul hne (Nat.ne_of_gt h.a₂_pos)]
    simp [hodd_v2 ho, v₂]
  have hvy3 : (sphereY₃ a₃ b₁ b₂ b₃).factorization 2 = m := by
    unfold sphereY₃
    have ho := hqdiv_odd (b₃_dvd_qLcm (b₁ := b₁) (b₂ := b₂) (b₃ := b₃))
    have hne : qLcm b₁ b₂ b₃ / b₃ ≠ 0 := by intro h0; rw [h0] at ho; exact absurd ho (by decide)
    rw [Nat.factorization_mul hne (Nat.ne_of_gt h.a₃_pos)]
    simp [hodd_v2 ho, m]
  have hvH_eq_A : (sphereH a₁ a₂ a₃ b₁ b₂ b₃).factorization 2 = (concat3 a₁ a₂ a₃).factorization 2 := by
    have hw := congrArg (fun n => n.factorization 2) h.word_eq
    rw [Nat.factorization_mul (Nat.ne_of_gt h.qLcm_pos) (Nat.ne_of_gt h.concat_a_pos),
        Nat.factorization_mul (Nat.ne_of_gt h.sphereH_pos) (Nat.ne_of_gt h.concat_b_pos)] at hw
    simp only [Finsupp.coe_add, Pi.add_apply, hodd_v2 hq_odd, hodd_v2 hβ_odd, zero_add, add_zero] at hw
    exact hw.symm
  -- Part 2 & 3: Reduce sphere by 2^m₀
  set m₀ := min v₁ (min v₂ m)
  have hd_y1 : 2 ^ m₀ ∣ sphereY₁ a₁ b₁ b₂ b₃ :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.sphereY₁_pos)).mpr (by omega)
  have hd_y2 : 2 ^ m₀ ∣ sphereY₂ a₂ b₁ b₂ b₃ :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.sphereY₂_pos)).mpr (by omega)
  have hd_y3 : 2 ^ m₀ ∣ sphereY₃ a₃ b₁ b₂ b₃ :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.sphereY₃_pos)).mpr (by omega)
  have hd_H : 2 ^ m₀ ∣ sphereH a₁ a₂ a₃ b₁ b₂ b₃ := by
    have hd2 : (2 ^ m₀) ^ 2 ∣ sphereH a₁ a₂ a₃ b₁ b₂ b₃ ^ 2 := by
      rw [← h.sphere_eq]
      exact dvd_add (dvd_add (pow_dvd_pow_of_dvd hd_y1 2) (pow_dvd_pow_of_dvd hd_y2 2))
        (pow_dvd_pow_of_dvd hd_y3 2)
    exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd2
  set u₁ := sphereY₁ a₁ b₁ b₂ b₃ / 2 ^ m₀
  set u₂ := sphereY₂ a₂ b₁ b₂ b₃ / 2 ^ m₀
  set u₃ := sphereY₃ a₃ b₁ b₂ b₃ / 2 ^ m₀
  set Ht := sphereH a₁ a₂ a₃ b₁ b₂ b₃ / 2 ^ m₀
  have husph : u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 = Ht ^ 2 := by
    have hpos : 0 < (2 ^ m₀) ^ 2 := by positivity
    apply Nat.eq_of_mul_eq_mul_left hpos
    have e1 : (2 ^ m₀) ^ 2 * u₁ ^ 2 = sphereY₁ a₁ b₁ b₂ b₃ ^ 2 := by
      rw [← mul_pow, Nat.mul_div_cancel' hd_y1]
    have e2 : (2 ^ m₀) ^ 2 * u₂ ^ 2 = sphereY₂ a₂ b₁ b₂ b₃ ^ 2 := by
      rw [← mul_pow, Nat.mul_div_cancel' hd_y2]
    have e3 : (2 ^ m₀) ^ 2 * u₃ ^ 2 = sphereY₃ a₃ b₁ b₂ b₃ ^ 2 := by
      rw [← mul_pow, Nat.mul_div_cancel' hd_y3]
    have eH : (2 ^ m₀) ^ 2 * Ht ^ 2 = sphereH a₁ a₂ a₃ b₁ b₂ b₃ ^ 2 := by
      rw [← mul_pow, Nat.mul_div_cancel' hd_H]
    calc (2 ^ m₀) ^ 2 * (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2)
        = (2 ^ m₀) ^ 2 * u₁ ^ 2 + (2 ^ m₀) ^ 2 * u₂ ^ 2 + (2 ^ m₀) ^ 2 * u₃ ^ 2 := by ring
      _ = sphereY₁ a₁ b₁ b₂ b₃ ^ 2 + sphereY₂ a₂ b₁ b₂ b₃ ^ 2 + sphereY₃ a₃ b₁ b₂ b₃ ^ 2 := by
          rw [e1, e2, e3]
      _ = sphereH a₁ a₂ a₃ b₁ b₂ b₃ ^ 2 := h.sphere_eq
      _ = (2 ^ m₀) ^ 2 * Ht ^ 2 := eH.symm
  have hodd_u : u₁ % 2 = 1 ∨ u₂ % 2 = 1 ∨ u₃ % 2 = 1 := by
    have : v₁ = m₀ ∨ v₂ = m₀ ∨ m = m₀ := by omega
    rcases this with e | e | e
    · left; have := odd_div_ordProj_two' (Nat.ne_of_gt h.sphereY₁_pos); rwa [hvy1, e] at this
    · right; left; have := odd_div_ordProj_two' (Nat.ne_of_gt h.sphereY₂_pos); rwa [hvy2, e] at this
    · right; right; have := odd_div_ordProj_two' (Nat.ne_of_gt h.sphereY₃_pos); rwa [hvy3, e] at this
  have hmod4 : (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2) % 4 = Ht ^ 2 % 4 := congrArg (· % 4) husph
  rw [Nat.add_mod, Nat.add_mod (u₁ ^ 2), sq_mod_four', sq_mod_four', sq_mod_four', sq_mod_four'] at hmod4
  have hHt_odd : Ht % 2 = 1 := by omega
  have hvH_m0 : (sphereH a₁ a₂ a₃ b₁ b₂ b₃).factorization 2 = m₀ := by
    have hmul : 2 ^ m₀ * Ht = sphereH a₁ a₂ a₃ b₁ b₂ b₃ := Nat.mul_div_cancel' hd_H
    have hHtne : Ht ≠ 0 := by omega
    have hf := congrArg (fun n => n.factorization 2) hmul
    rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) hHtne] at hf
    simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow_self Nat.prime_two,
      hodd_v2 (Nat.odd_iff.mpr hHt_odd), add_zero] at hf
    exact hf.symm
  have hvA_m0 : (concat3 a₁ a₂ a₃).factorization 2 = m₀ := by omega
  have hprefix_dvd : 2 ^ (m₀ + 1) ∣
      a₁ * 10 ^ (numDigits a₂ + numDigits a₃) + a₂ * 10 ^ numDigits a₃ := by
    have h1 : 2 ^ (m₀ + 1) ∣ a₁ * 10 ^ (numDigits a₂ + numDigits a₃) := by
      have hf : (a₁ * 10 ^ (numDigits a₂ + numDigits a₃)).factorization 2 =
          v₁ + (numDigits a₂ + numDigits a₃) := by
        rw [Nat.factorization_mul (Nat.ne_of_gt h.a₁_pos) (pow_ne_zero _ (by decide))]
        simp only [Finsupp.coe_add, Pi.add_apply, factorization_ten_pow_two]; rfl
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity [h.a₁_pos])).mpr (by omega)
    have h2 : 2 ^ (m₀ + 1) ∣ a₂ * 10 ^ numDigits a₃ := by
      have hf : (a₂ * 10 ^ numDigits a₃).factorization 2 = v₂ + numDigits a₃ := by
        rw [Nat.factorization_mul (Nat.ne_of_gt h.a₂_pos) (pow_ne_zero _ (by decide))]
        simp only [Finsupp.coe_add, Pi.add_apply, factorization_ten_pow_two]; rfl
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity [h.a₂_pos])).mpr (by omega)
    exact dvd_add h1 h2
  have hm_eq_m0 : m = m₀ := by
    by_contra hne
    have h3 : 2 ^ (m₀ + 1) ∣ a₃ :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.a₃_pos)).mpr (by omega)
    have hA : 2 ^ (m₀ + 1) ∣ concat3 a₁ a₂ a₃ := by
      rw [concat3_eq]; exact dvd_add hprefix_dvd h3
    have := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.concat_a_pos)).mp hA
    omega
  have hu3_odd : u₃ % 2 = 1 := by
    have := odd_div_ordProj_two' (Nat.ne_of_gt h.sphereY₃_pos); rwa [hvy3, hm_eq_m0] at this
  have hu1_even : u₁ % 2 = 0 := by omega
  have hu2_even : u₂ % 2 = 0 := by omega
  have hv1_gt : m < v₁ := by
    have h2 : 2 ^ (m₀ + 1) ∣ sphereY₁ a₁ b₁ b₂ b₃ := by
      rw [pow_succ]; refine ⟨u₁ / 2, ?_⟩
      have e1 : 2 ^ m₀ * u₁ = sphereY₁ a₁ b₁ b₂ b₃ := Nat.mul_div_cancel' hd_y1
      have : u₁ = 2 * (u₁ / 2) := by omega
      calc sphereY₁ a₁ b₁ b₂ b₃ = 2 ^ m₀ * u₁ := e1.symm
        _ = 2 ^ m₀ * (2 * (u₁ / 2)) := by conv_lhs => rw [this]
        _ = 2 ^ m₀ * 2 * (u₁ / 2) := by ring
    have := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.sphereY₁_pos)).mp h2
    omega
  have hv2_gt : m < v₂ := by
    have h2 : 2 ^ (m₀ + 1) ∣ sphereY₂ a₂ b₁ b₂ b₃ := by
      rw [pow_succ]; refine ⟨u₂ / 2, ?_⟩
      have e2 : 2 ^ m₀ * u₂ = sphereY₂ a₂ b₁ b₂ b₃ := Nat.mul_div_cancel' hd_y2
      have : u₂ = 2 * (u₂ / 2) := by omega
      calc sphereY₂ a₂ b₁ b₂ b₃ = 2 ^ m₀ * u₂ := e2.symm
        _ = 2 ^ m₀ * (2 * (u₂ / 2)) := by conv_lhs => rw [this]
        _ = 2 ^ m₀ * 2 * (u₂ / 2) := by ring
    have := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.sphereY₂_pos)).mp h2
    omega
  -- Part 3: Mod 8 dichotomy
  have hpart3 : (v₁ = m + 1 ∧ v₂ = m + 1) ∨ (m + 2 ≤ v₁ ∧ m + 2 ≤ v₂) := by
    have hmod8 := congrArg (· % 8) husph
    rw [Nat.add_mod, sq_mod_eight_odd' hu3_odd, sq_mod_eight_odd' hHt_odd] at hmod8
    have h8 : 8 ∣ u₁ ^ 2 + u₂ ^ 2 := by omega
    set t₁ := u₁ / 2
    set t₂ := u₂ / 2
    have ht1 : u₁ = 2 * t₁ := by omega
    have ht2 : u₂ = 2 * t₂ := by omega
    have h2sum : 2 ∣ t₁ ^ 2 + t₂ ^ 2 := by
      rw [ht1, ht2] at h8
      rcases h8 with ⟨k, hk⟩
      exact ⟨k, by linarith⟩
    have hpar : t₁ % 2 = t₂ % 2 := by
      rcases h2sum with ⟨q, hq⟩
      have := congrArg (· % 2) hq
      rw [Nat.add_mod, Nat.pow_mod t₁, Nat.pow_mod t₂, Nat.mul_mod_right] at this
      have h1 : t₁ % 2 < 2 := Nat.mod_lt _ (by decide)
      have h2 : t₂ % 2 < 2 := Nat.mod_lt _ (by decide)
      generalize t₁ % 2 = r₁ at h1 this; generalize t₂ % 2 = r₂ at h2 this
      interval_cases r₁ <;> interval_cases r₂ <;> simp_all
    have hu1_v2 : u₁.factorization 2 = v₁ - m := by
      have hmul : 2 ^ m₀ * u₁ = sphereY₁ a₁ b₁ b₂ b₃ := Nat.mul_div_cancel' hd_y1
      have hne : u₁ ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; exact Nat.ne_of_gt h.sphereY₁_pos hmul.symm
      have hf := congrArg (fun n => n.factorization 2) hmul
      rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) hne] at hf
      simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow_self Nat.prime_two, hvy1] at hf
      omega
    have hu2_v2 : u₂.factorization 2 = v₂ - m := by
      have hmul : 2 ^ m₀ * u₂ = sphereY₂ a₂ b₁ b₂ b₃ := Nat.mul_div_cancel' hd_y2
      have hne : u₂ ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; exact Nat.ne_of_gt h.sphereY₂_pos hmul.symm
      have hf := congrArg (fun n => n.factorization 2) hmul
      rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) hne] at hf
      simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow_self Nat.prime_two, hvy2] at hf
      omega
    have ht1ne : t₁ ≠ 0 := by
      intro h0; rw [h0, mul_zero] at ht1
      have := Nat.mul_div_cancel' hd_y1; rw [show sphereY₁ a₁ b₁ b₂ b₃ / 2 ^ m₀ = u₁ from rfl, ht1, mul_zero] at this
      exact Nat.ne_of_gt h.sphereY₁_pos this.symm
    have ht2ne : t₂ ≠ 0 := by
      intro h0; rw [h0, mul_zero] at ht2
      have := Nat.mul_div_cancel' hd_y2; rw [show sphereY₂ a₂ b₁ b₂ b₃ / 2 ^ m₀ = u₂ from rfl, ht2, mul_zero] at this
      exact Nat.ne_of_gt h.sphereY₂_pos this.symm
    have hft1 : u₁.factorization 2 = 1 + t₁.factorization 2 := by
      rw [ht1, Nat.factorization_mul (by decide) ht1ne]; simp [Nat.Prime.factorization_self Nat.prime_two]
    have hft2 : u₂.factorization 2 = 1 + t₂.factorization 2 := by
      rw [ht2, Nat.factorization_mul (by decide) ht2ne]; simp [Nat.Prime.factorization_self Nat.prime_two]
    by_cases hodd_t : t₁ % 2 = 1
    · left
      have z1 : t₁.factorization 2 = 0 := hodd_v2 (Nat.odd_iff.mpr hodd_t)
      have z2 : t₂.factorization 2 = 0 := hodd_v2 (Nat.odd_iff.mpr (by omega))
      omega
    · right
      have g1 : 1 ≤ t₁.factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization ht1ne).mp (by omega)
      have g2 : 1 ≤ t₂.factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization ht2ne).mp (by omega)
      omega
  -- Common valuation bounds for T₁ and C * 10^e₃ * y₃
  set T₁ := qLcm b₁ b₂ b₃ * (a₁ * 10 ^ (numDigits a₂ + numDigits a₃) + a₂ * 10 ^ numDigits a₃)
  have hT₁_ne : T₁ ≠ 0 := by positivity [h.qLcm_pos, h.a₁_pos]
  have hvT₁ : numDigits a₃ + m + 1 ≤ T₁.factorization 2 := by
    have h1 : 2 ^ (numDigits a₃ + m + 1) ∣ a₁ * 10 ^ (numDigits a₂ + numDigits a₃) := by
      have hf : (a₁ * 10 ^ (numDigits a₂ + numDigits a₃)).factorization 2 =
          v₁ + (numDigits a₂ + numDigits a₃) := by
        rw [Nat.factorization_mul (Nat.ne_of_gt h.a₁_pos) (pow_ne_zero _ (by decide))]
        simp only [Finsupp.coe_add, Pi.add_apply, factorization_ten_pow_two]; rfl
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity [h.a₁_pos])).mpr (by omega)
    have h2 : 2 ^ (numDigits a₃ + m + 1) ∣ a₂ * 10 ^ numDigits a₃ := by
      have hf : (a₂ * 10 ^ numDigits a₃).factorization 2 = v₂ + numDigits a₃ := by
        rw [Nat.factorization_mul (Nat.ne_of_gt h.a₂_pos) (pow_ne_zero _ (by decide))]
        simp only [Finsupp.coe_add, Pi.add_apply, factorization_ten_pow_two]; rfl
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity [h.a₂_pos])).mpr (by omega)
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hT₁_ne).mp
      (dvd_mul_of_dvd_right (dvd_add h1 h2) _)
  have hC_odd : Odd (prefixQ b₁ b₂) := by
    unfold prefixQ concat2
    have h2 : 2 ∣ b₁ * 10 ^ numDigits b₂ :=
      dvd_mul_of_dvd_right (dvd_trans (by decide : 2 ∣ 10) (dvd_pow_self 10 (by omega))) b₁
    rcases h2 with ⟨k, hk⟩
    rw [hk]; rw [Nat.odd_iff] at hb2_odd ⊢; omega
  set S_term := prefixQ b₁ b₂ * 10 ^ numDigits b₃ * sphereY₃ a₃ b₁ b₂ b₃
  have hCpos : 0 < prefixQ b₁ b₂ := concat2_pos_of_left h.b₁_pos
  have hS_ne : S_term ≠ 0 := by positivity [h.sphereY₃_pos]
  have hvS : S_term.factorization 2 = numDigits b₃ + m := by
    simp only [S_term]
    rw [Nat.factorization_mul (mul_ne_zero (Nat.ne_of_gt hCpos)
          (pow_ne_zero _ (by decide))) (Nat.ne_of_gt h.sphereY₃_pos),
        Nat.factorization_mul (Nat.ne_of_gt hCpos)
          (pow_ne_zero _ (by decide))]
    simp only [Finsupp.coe_add, Pi.add_apply, hodd_v2 hC_odd, factorization_ten_pow_two, hvy3, zero_add]
  have hdiff_ne : sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃ ≠ 0 :=
    Nat.sub_ne_zero_of_lt h.sphereY₃_lt_sphereH
  have hsum_ne : sphereH a₁ a₂ a₃ b₁ b₂ b₃ + sphereY₃ a₃ b₁ b₂ b₃ ≠ 0 := by
    have := h.sphereH_pos; omega
  have hBdiff_ne : concat3 b₁ b₂ b₃ * (sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃) ≠ 0 :=
    mul_ne_zero (Nat.ne_of_gt h.concat_b_pos) hdiff_ne
  have hv2y3 : (2 * sphereY₃ a₃ b₁ b₂ b₃).factorization 2 = m + 1 := by
    rw [Nat.factorization_mul (by decide) (Nat.ne_of_gt h.sphereY₃_pos)]
    simp only [Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_self Nat.prime_two, hvy3]; omega
  have hsum_eq_add : sphereH a₁ a₂ a₃ b₁ b₂ b₃ + sphereY₃ a₃ b₁ b₂ b₃ =
      2 * sphereY₃ a₃ b₁ b₂ b₃ + (sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃) := by
    have := h.sphereY₃_lt_sphereH; omega
  have hv_sq : (sphereY₁ a₁ b₁ b₂ b₃ ^ 2 + sphereY₂ a₂ b₁ b₂ b₃ ^ 2).factorization 2 =
      if v₁ = v₂ then 2 * v₁ + 1 else 2 * min v₁ v₂ := by
    rw [factorization_two_sq_add_sq' (Nat.ne_of_gt h.sphereY₁_pos) (Nat.ne_of_gt h.sphereY₂_pos),
        hvy1, hvy2]
  have hv_prod : (sphereY₁ a₁ b₁ b₂ b₃ ^ 2 + sphereY₂ a₂ b₁ b₂ b₃ ^ 2).factorization 2 =
      (sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃).factorization 2 +
      (sphereH a₁ a₂ a₃ b₁ b₂ b₃ + sphereY₃ a₃ b₁ b₂ b₃).factorization 2 := by
    rw [← h.sphere_diff_mul_sum, Nat.factorization_mul hdiff_ne hsum_ne]; rfl
  -- Part 4: d₃ ≥ e₃ ≥ 2
  have hpart4 : numDigits b₃ ≤ numDigits a₃ → 2 ≤ numDigits b₃ →
      (sphereY₁ a₁ b₁ b₂ b₃ ^ 2 + sphereY₂ a₂ b₁ b₂ b₃ ^ 2).factorization 2 =
        numDigits b₃ + 2 * m + 1 ∧
      (Even (numDigits b₃) → v₁ = m + numDigits b₃ / 2 ∧ v₂ = m + numDigits b₃ / 2) ∧
      (Odd (numDigits b₃) → v₁ ≠ v₂ ∧ min v₁ v₂ = m + (numDigits b₃ + 1) / 2) := by
    intro hdge he2'
    have hvBdiff : (concat3 b₁ b₂ b₃ * (sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃)).factorization 2 =
        numDigits b₃ + m := by
      have heq := h.tail_id_sub
      rw [add_comm] at heq
      have := factorization_eq_of_add_eq_of_lt Nat.prime_two hS_ne hT₁_ne heq (by omega)
      omega
    have hv_diff : (sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃).factorization 2 =
        numDigits b₃ + m := by
      rw [Nat.factorization_mul (Nat.ne_of_gt h.concat_b_pos) hdiff_ne] at hvBdiff
      simp only [Finsupp.coe_add, Pi.add_apply, hodd_v2 hβ_odd, zero_add] at hvBdiff
      exact hvBdiff
    have hv_sum : (sphereH a₁ a₂ a₃ b₁ b₂ b₃ + sphereY₃ a₃ b₁ b₂ b₃).factorization 2 = m + 1 := by
      rw [hsum_eq_add]
      have := factorization_add_of_lt (x := 2 * sphereY₃ a₃ b₁ b₂ b₃)
        (y := sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃)
        Nat.prime_two (mul_ne_zero (by decide) (Nat.ne_of_gt h.sphereY₃_pos)) (by omega)
      omega
    have hv_tot : (sphereY₁ a₁ b₁ b₂ b₃ ^ 2 + sphereY₂ a₂ b₁ b₂ b₃ ^ 2).factorization 2 =
        numDigits b₃ + 2 * m + 1 := by omega
    refine ⟨hv_tot, ?_, ?_⟩
    · intro hev
      rcases hev with ⟨k, hk⟩
      by_cases h12 : v₁ = v₂
      · simp only [h12, ↓reduceIte] at hv_sq; omega
      · simp only [h12, ↓reduceIte] at hv_sq; omega
    · intro ho
      rcases ho with ⟨k, hk⟩
      by_cases h12 : v₁ = v₂
      · simp only [h12, ↓reduceIte] at hv_sq; omega
      · simp only [h12, ↓reduceIte] at hv_sq; exact ⟨h12, by omega⟩
  -- Part 5: 1 ≤ d₃ < e₃
  have hpart5 : numDigits a₃ < numDigits b₃ →
      numDigits a₃ + 2 * m + 2 ≤
        (sphereY₁ a₁ b₁ b₂ b₃ ^ 2 + sphereY₂ a₂ b₁ b₂ b₃ ^ 2).factorization 2 ∧
      m + numDigits a₃ / 2 + 1 ≤ min v₁ v₂ := by
    intro hlt
    have hvBdiff : numDigits a₃ + m + 1 ≤
        (concat3 b₁ b₂ b₃ * (sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃)).factorization 2 := by
      have heq := h.tail_id_sub
      rw [add_comm] at heq
      exact le_factorization_of_add_eq Nat.prime_two hS_ne hBdiff_ne hT₁_ne heq (by omega) hvT₁
    have hv_diff : numDigits a₃ + m + 1 ≤
        (sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃).factorization 2 := by
      rw [Nat.factorization_mul (Nat.ne_of_gt h.concat_b_pos) hdiff_ne] at hvBdiff
      simp only [Finsupp.coe_add, Pi.add_apply, hodd_v2 hβ_odd, zero_add] at hvBdiff
      exact hvBdiff
    have hv_sum : (sphereH a₁ a₂ a₃ b₁ b₂ b₃ + sphereY₃ a₃ b₁ b₂ b₃).factorization 2 = m + 1 := by
      rw [hsum_eq_add]
      have := factorization_add_of_lt (x := 2 * sphereY₃ a₃ b₁ b₂ b₃)
        (y := sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃)
        Nat.prime_two (mul_ne_zero (by decide) (Nat.ne_of_gt h.sphereY₃_pos)) (by omega)
      omega
    have hge : numDigits a₃ + 2 * m + 2 ≤
        (sphereY₁ a₁ b₁ b₂ b₃ ^ 2 + sphereY₂ a₂ b₁ b₂ b₃ ^ 2).factorization 2 := by omega
    refine ⟨hge, ?_⟩
    by_cases h12 : v₁ = v₂
    · simp only [h12, ↓reduceIte] at hv_sq; omega
    · simp only [h12, ↓reduceIte] at hv_sq; omega
  -- Part 6: Unconditional min(d₃, e₃) bound
  have hpart6 : min (numDigits a₃) (numDigits b₃) + 2 * m ≤ 2 * min v₁ v₂ := by
    by_cases he1 : numDigits b₃ = 1
    · omega
    · by_cases hle : numDigits b₃ ≤ numDigits a₃
      · obtain ⟨_, hev, ho⟩ := hpart4 hle (by omega)
        rcases Nat.even_or_odd (numDigits b₃) with hE | hO
        · obtain ⟨e1, e2⟩ := hev hE; rcases hE with ⟨k, hk⟩; omega
        · obtain ⟨_, e⟩ := ho hO; rcases hO with ⟨k, hk⟩; omega
      · have h2 := (hpart5 (by omega)).2; omega
  exact ⟨⟨hb1_odd, hb2_odd, hβ_odd, hq_odd⟩, ⟨hv1_gt, hv2_gt⟩, hpart3, hpart4, hpart5, hpart6⟩

/-! ### Theorem F4 + Corollary F4a: 5-adic `H ± y₃` Dichotomy -/

theorem f4_five_adic_dichotomy (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃)
    (hdom : max (b₁.factorization 5) (b₂.factorization 5) < b₃.factorization 5) :
    let β := b₃.factorization 5
    let β₁₂ := max (b₁.factorization 5) (b₂.factorization 5)
    min (β + numDigits a₃) (3 * β - 2 * β₁₂) ≤ numDigits b₃ + (prefixQ b₁ b₂).factorization 5 ∨
    (numDigits b₃ + (prefixQ b₁ b₂).factorization 5 = β ∧
     min (β + numDigits a₃) (3 * β - 2 * β₁₂) ≤ (concat3 b₁ b₂ b₃ + b₃).factorization 5) := by
  intro β β₁₂
  have h5p : Nat.Prime 5 := by decide
  have hvB : (concat3 b₁ b₂ b₃).factorization 5 = β := h.f1_exact_B_valuation (Or.inr rfl) hdom
  have hvL : (qLcm b₁ b₂ b₃).factorization 5 = β := by
    have := h.qLcm_factorization 5; omega
  have hpb3 : 5 ∣ b₃ := Nat.dvd_of_factorization_pos (by omega)
  have hpa3 : ¬ 5 ∣ a₃ := fun ha => h5p.not_dvd_one (h.coprime₃ ▸ Nat.dvd_gcd ha hpb3)
  have hvy3 : (sphereY₃ a₃ b₁ b₂ b₃).factorization 5 = 0 := by
    have hmul : sphereY₃ a₃ b₁ b₂ b₃ * b₃ = qLcm b₁ b₂ b₃ * a₃ := sphereY₃_mul_b₃
    have hf := congrArg (fun n => n.factorization 5) hmul
    rw [Nat.factorization_mul (Nat.ne_of_gt h.sphereY₃_pos) (Nat.ne_of_gt h.b₃_pos),
        Nat.factorization_mul (Nat.ne_of_gt h.qLcm_pos) (Nat.ne_of_gt h.a₃_pos)] at hf
    simp only [Finsupp.coe_add, Pi.add_apply, hvL,
      Nat.factorization_eq_zero_of_not_dvd hpa3, add_zero] at hf
    omega
  have hvy1 : β - β₁₂ ≤ (sphereY₁ a₁ b₁ b₂ b₃).factorization 5 := by
    have hmul : sphereY₁ a₁ b₁ b₂ b₃ * b₁ = qLcm b₁ b₂ b₃ * a₁ := sphereY₁_mul_b₁
    have hf := congrArg (fun n => n.factorization 5) hmul
    rw [Nat.factorization_mul (Nat.ne_of_gt h.sphereY₁_pos) (Nat.ne_of_gt h.b₁_pos),
        Nat.factorization_mul (Nat.ne_of_gt h.qLcm_pos) (Nat.ne_of_gt h.a₁_pos)] at hf
    simp only [Finsupp.coe_add, Pi.add_apply, hvL] at hf
    omega
  have hvy2 : β - β₁₂ ≤ (sphereY₂ a₂ b₁ b₂ b₃).factorization 5 := by
    have hmul : sphereY₂ a₂ b₁ b₂ b₃ * b₂ = qLcm b₁ b₂ b₃ * a₂ := sphereY₂_mul_b₂
    have hf := congrArg (fun n => n.factorization 5) hmul
    rw [Nat.factorization_mul (Nat.ne_of_gt h.sphereY₂_pos) (Nat.ne_of_gt h.b₂_pos),
        Nat.factorization_mul (Nat.ne_of_gt h.qLcm_pos) (Nat.ne_of_gt h.a₂_pos)] at hf
    simp only [Finsupp.coe_add, Pi.add_apply, hvL] at hf
    omega
  have hdiff_ne : sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃ ≠ 0 :=
    Nat.sub_ne_zero_of_lt h.sphereY₃_lt_sphereH
  have hsum_ne : sphereH a₁ a₂ a₃ b₁ b₂ b₃ + sphereY₃ a₃ b₁ b₂ b₃ ≠ 0 := by
    have := h.sphereH_pos; omega
  have hv_prod : 2 * (β - β₁₂) ≤
      (sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃).factorization 5 +
      (sphereH a₁ a₂ a₃ b₁ b₂ b₃ + sphereY₃ a₃ b₁ b₂ b₃).factorization 5 := by
    have hd1 : 5 ^ (2 * (β - β₁₂)) ∣ sphereY₁ a₁ b₁ b₂ b₃ ^ 2 := by
      have : 5 ^ (β - β₁₂) ∣ sphereY₁ a₁ b₁ b₂ b₃ :=
        (h5p.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.sphereY₁_pos)).mpr hvy1
      rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd this 2
    have hd2 : 5 ^ (2 * (β - β₁₂)) ∣ sphereY₂ a₂ b₁ b₂ b₃ ^ 2 := by
      have : 5 ^ (β - β₁₂) ∣ sphereY₂ a₂ b₁ b₂ b₃ :=
        (h5p.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.sphereY₂_pos)).mpr hvy2
      rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd this 2
    have hdp : 5 ^ (2 * (β - β₁₂)) ∣ (sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃) *
        (sphereH a₁ a₂ a₃ b₁ b₂ b₃ + sphereY₃ a₃ b₁ b₂ b₃) := by
      rw [h.sphere_diff_mul_sum]; exact dvd_add hd1 hd2
    have hle := (h5p.pow_dvd_iff_le_factorization (mul_ne_zero hdiff_ne hsum_ne)).mp hdp
    rw [Nat.factorization_mul hdiff_ne hsum_ne] at hle
    exact hle
  have hnotboth : ¬ (5 ∣ sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃ ∧
      5 ∣ sphereH a₁ a₂ a₃ b₁ b₂ b₃ + sphereY₃ a₃ b₁ b₂ b₃) := by
    rintro ⟨hd1, hd2⟩
    have h2y3 : 5 ∣ 2 * sphereY₃ a₃ b₁ b₂ b₃ := by
      have heq : (sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃) + 2 * sphereY₃ a₃ b₁ b₂ b₃ =
          sphereH a₁ a₂ a₃ b₁ b₂ b₃ + sphereY₃ a₃ b₁ b₂ b₃ := by
        have := h.sphereY₃_lt_sphereH; omega
      exact (Nat.dvd_add_right hd1).mp (heq.symm ▸ hd2)
    have hy3 : 5 ∣ sphereY₃ a₃ b₁ b₂ b₃ :=
      (h5p.dvd_mul.mp h2y3).resolve_left (by decide)
    have := (h5p.dvd_iff_one_le_factorization (Nat.ne_of_gt h.sphereY₃_pos)).mp hy3
    omega
  set T₁ := qLcm b₁ b₂ b₃ * (a₁ * 10 ^ (numDigits a₂ + numDigits a₃) + a₂ * 10 ^ numDigits a₃)
  have hT₁_ne : T₁ ≠ 0 := by positivity [h.qLcm_pos, h.a₁_pos]
  have hvT₁ : β + numDigits a₃ ≤ T₁.factorization 5 := by
    have h1 : 5 ^ numDigits a₃ ∣ a₁ * 10 ^ (numDigits a₂ + numDigits a₃) := by
      rw [pow_add]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _) _) _
    have h2 : 5 ^ numDigits a₃ ∣ a₂ * 10 ^ numDigits a₃ :=
      dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _) _
    have hL : 5 ^ β ∣ qLcm b₁ b₂ b₃ :=
      (h5p.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.qLcm_pos)).mpr (by omega)
    have hT : 5 ^ (β + numDigits a₃) ∣ T₁ := by
      rw [pow_add]; exact mul_dvd_mul hL (dvd_add h1 h2)
    exact (h5p.pow_dvd_iff_le_factorization hT₁_ne).mp hT
  set S_term := prefixQ b₁ b₂ * 10 ^ numDigits b₃ * sphereY₃ a₃ b₁ b₂ b₃
  have hCpos : 0 < prefixQ b₁ b₂ := concat2_pos_of_left h.b₁_pos
  have hS_ne : S_term ≠ 0 := by positivity [h.sphereY₃_pos]
  have hvS : S_term.factorization 5 = numDigits b₃ + (prefixQ b₁ b₂).factorization 5 := by
    simp only [S_term]
    rw [Nat.factorization_mul (mul_ne_zero (Nat.ne_of_gt hCpos)
          (pow_ne_zero _ (by decide))) (Nat.ne_of_gt h.sphereY₃_pos),
        Nat.factorization_mul (Nat.ne_of_gt hCpos)
          (pow_ne_zero _ (by decide))]
    simp only [Finsupp.coe_add, Pi.add_apply, factorization_ten_pow_five, hvy3, add_zero]
    omega
  have hBdiff_ne : concat3 b₁ b₂ b₃ * (sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃) ≠ 0 :=
    mul_ne_zero (Nat.ne_of_gt h.concat_b_pos) hdiff_ne
  by_cases h5diff : 5 ∣ sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃
  · left
    have hnd_sum : ¬ 5 ∣ sphereH a₁ a₂ a₃ b₁ b₂ b₃ + sphereY₃ a₃ b₁ b₂ b₃ := fun hs => hnotboth ⟨h5diff, hs⟩
    have hv_sum0 : (sphereH a₁ a₂ a₃ b₁ b₂ b₃ + sphereY₃ a₃ b₁ b₂ b₃).factorization 5 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hnd_sum
    have hvBdiff : 3 * β - 2 * β₁₂ ≤
        (concat3 b₁ b₂ b₃ * (sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃)).factorization 5 := by
      rw [Nat.factorization_mul (Nat.ne_of_gt h.concat_b_pos) hdiff_ne]
      simp only [Finsupp.coe_add, Pi.add_apply, hvB]; omega
    have hle := le_factorization_of_add_eq h5p hBdiff_ne hS_ne hT₁_ne h.tail_id_sub
      (le_trans (min_le_right _ _) hvBdiff) (le_trans (min_le_left _ _) hvT₁)
    omega
  · right
    have hv_diff0 : (sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃).factorization 5 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd h5diff
    have hvBdiff : (concat3 b₁ b₂ b₃ * (sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃)).factorization 5 = β := by
      rw [Nat.factorization_mul (Nat.ne_of_gt h.concat_b_pos) hdiff_ne]
      simp only [Finsupp.coe_add, Pi.add_apply, hvB, hv_diff0, add_zero]
    have hd3_pos : 1 ≤ numDigits a₃ := one_le_numDigits h.a₃_pos
    have hS_eq : S_term.factorization 5 = β := by
      have h1 := factorization_eq_of_add_eq_of_lt h5p hBdiff_ne hT₁_ne h.tail_id_sub (by omega)
      simpa only [S_term] using h1.trans hvBdiff
    have hBsum_ne : concat3 b₁ b₂ b₃ * (sphereH a₁ a₂ a₃ b₁ b₂ b₃ + sphereY₃ a₃ b₁ b₂ b₃) ≠ 0 :=
      mul_ne_zero (Nat.ne_of_gt h.concat_b_pos) hsum_ne
    have hvBsum : 3 * β - 2 * β₁₂ ≤
        (concat3 b₁ b₂ b₃ * (sphereH a₁ a₂ a₃ b₁ b₂ b₃ + sphereY₃ a₃ b₁ b₂ b₃)).factorization 5 := by
      rw [Nat.factorization_mul (Nat.ne_of_gt h.concat_b_pos) hsum_ne]
      simp only [Finsupp.coe_add, Pi.add_apply, hvB]; omega
    have hBb3_ne : (concat3 b₁ b₂ b₃ + b₃) * sphereY₃ a₃ b₁ b₂ b₃ ≠ 0 := by
      positivity [h.concat_b_pos, h.sphereY₃_pos]
    have hle := le_factorization_of_add_eq h5p hT₁_ne hBb3_ne hBsum_ne h.tail_id_add.symm
      (le_trans (min_le_left _ _) hvT₁) (le_trans (min_le_right _ _) hvBsum)
    rw [Nat.factorization_mul (by positivity [h.concat_b_pos]) (Nat.ne_of_gt h.sphereY₃_pos)] at hle
    simp only [Finsupp.coe_add, Pi.add_apply, hvy3, add_zero] at hle
    exact ⟨by omega, hle⟩

/-- Corollary F4a: 75% elimination of `b₃ = 5 * 10^(e₃ - 1)` when `5 ∤ b₁` and `5 ∤ b₂`. -/
theorem f4a_b3_five_pow_ten (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) {e₃ : ℕ}
    (he3 : 1 ≤ e₃) (hb3 : b₃ = 5 * 10 ^ (e₃ - 1)) (h51 : ¬ 5 ∣ b₁) (h52 : ¬ 5 ∣ b₂) :
    b₂ % 5 = 4 ∧
    (2 * e₃ ≤ (prefixQ b₁ b₂ + 1).factorization 5 ∨
      numDigits a₃ ≤ (prefixQ b₁ b₂ + 1).factorization 5) ∧
    (e₃ = 1 → 2 ≤ numDigits b₂ → b₂ % 25 ≠ 24 → numDigits a₃ = 1) := by
  have hm3 : numDigits b₃ = e₃ := by
    rw [numDigits_eq_iff he3, hb3]
    constructor
    · have : 0 < 10 ^ (e₃ - 1) := by positivity
      omega
    · have hpow : 10 ^ e₃ = 10 * 10 ^ (e₃ - 1) := by
        conv_lhs => rw [show e₃ = (e₃ - 1) + 1 by omega, pow_succ, mul_comm]
      have : 0 < 10 ^ (e₃ - 1) := by positivity
      omega
  have h5p : Nat.Prime 5 := by decide
  have hv3 : b₃.factorization 5 = e₃ := by
    rw [hb3, Nat.factorization_mul (by decide) (pow_ne_zero _ (by decide))]
    simp only [Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_self h5p,
      factorization_ten_pow_five]
    omega
  have hv1 : b₁.factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd h51
  have hv2 : b₂.factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd h52
  have hC5 : ¬ 5 ∣ prefixQ b₁ b₂ := by
    unfold prefixQ concat2
    have h10 : 5 ∣ 10 ^ numDigits b₂ :=
      dvd_trans (by decide : 5 ∣ 10) (dvd_pow_self 10 (Nat.ne_of_gt (numDigits_pos h.b₂_pos)))
    intro hd; exact h52 ((Nat.dvd_add_right (dvd_mul_of_dvd_right h10 b₁)).mp hd)
  have hvC : (prefixQ b₁ b₂).factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd hC5
  have hdich := h.f4_five_adic_dichotomy (by omega)
  dsimp only at hdich
  rw [hv3, hv1, hv2, hm3, hvC] at hdich
  have hd3_pos : 1 ≤ numDigits a₃ := one_le_numDigits h.a₃_pos
  have hplus : min (e₃ + numDigits a₃) (3 * e₃) ≤ (concat3 b₁ b₂ b₃ + b₃).factorization 5 := by
    rcases hdich with h1 | ⟨_, h2⟩
    · omega
    · simpa using h2
  have hBb3_eq : concat3 b₁ b₂ b₃ + b₃ = (prefixQ b₁ b₂ + 1) * 10 ^ e₃ := by
    rw [concat3_eq_compC₃, compC₃, hm3, hb3]
    have hpow : 10 ^ e₃ = 10 * 10 ^ (e₃ - 1) := by
      conv_lhs => rw [show e₃ = (e₃ - 1) + 1 by omega, pow_succ, mul_comm]
    rw [hpow]; ring
  have hv_C1 : min (numDigits a₃) (2 * e₃) ≤ (prefixQ b₁ b₂ + 1).factorization 5 := by
    rw [hBb3_eq, Nat.factorization_mul (by positivity) (pow_ne_zero _ (by decide))] at hplus
    simp only [Finsupp.coe_add, Pi.add_apply, factorization_ten_pow_five] at hplus
    omega
  have h5_C1 : 5 ∣ prefixQ b₁ b₂ + 1 := Nat.dvd_of_factorization_pos (by omega)
  have hb2_mod5 : b₂ % 5 = 4 := by
    unfold prefixQ concat2 at h5_C1
    have h10 : 5 ∣ 10 ^ numDigits b₂ :=
      dvd_trans (by decide : 5 ∣ 10) (dvd_pow_self 10 (Nat.ne_of_gt (numDigits_pos h.b₂_pos)))
    have h5b2 : 5 ∣ b₂ + 1 := by
      have : b₁ * 10 ^ numDigits b₂ + (b₂ + 1) = b₁ * 10 ^ numDigits b₂ + b₂ + 1 := by ring
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_right h10 b₁)).mp (this.symm ▸ h5_C1)
    omega
  refine ⟨hb2_mod5, by omega, ?_⟩
  intro he3_1 hm2_ge2 hb2_25
  have h25_ndvd : ¬ 5 ^ 2 ∣ prefixQ b₁ b₂ + 1 := by
    intro h25
    unfold prefixQ concat2 at h25
    have h100 : 25 ∣ 10 ^ numDigits b₂ := by
      have h1 : 10 ^ 2 ∣ 10 ^ numDigits b₂ := Nat.pow_dvd_pow 10 hm2_ge2
      exact dvd_trans (by decide : 25 ∣ 10 ^ 2) h1
    have h25b2 : 25 ∣ b₂ + 1 := by
      have : b₁ * 10 ^ numDigits b₂ + (b₂ + 1) = b₁ * 10 ^ numDigits b₂ + b₂ + 1 := by ring
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_right h100 b₁)).mp (this.symm ▸ h25)
    omega
  have hv_le1 : (prefixQ b₁ b₂ + 1).factorization 5 ≤ 1 := by
    by_contra hgt; push Not at hgt
    exact h25_ndvd ((h5p.pow_dvd_iff_le_factorization (by positivity)).mpr hgt)
  omega

/-! ### Theorem F5 & Theorem F3: 2-adic `H ± y₃` Dichotomy & Exact Pinning -/

theorem f5_two_adic_dichotomy (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃)
    (hdom : max (b₁.factorization 2) (b₂.factorization 2) < b₃.factorization 2) :
    let α := b₃.factorization 2
    let α₁₂ := max (b₁.factorization 2) (b₂.factorization 2)
    let θ := max (α + 2) (3 * α - 2 * α₁₂ - 1)
    min (α + numDigits a₃) θ ≤ numDigits b₃ + (prefixQ b₁ b₂).factorization 2 ∨
    ((numDigits a₃ = 1 ∨ numDigits b₃ + (prefixQ b₁ b₂).factorization 2 = α + 1) ∧
     min (α + numDigits a₃) θ ≤ (concat3 b₁ b₂ b₃ + b₃).factorization 2) := by
  intro α α₁₂ θ
  have hvB : (concat3 b₁ b₂ b₃).factorization 2 = α := h.f1_exact_B_valuation (Or.inl rfl) hdom
  have hvL : (qLcm b₁ b₂ b₃).factorization 2 = α := by
    have := h.qLcm_factorization 2; omega
  have h2b3 : 2 ∣ b₃ := Nat.dvd_of_factorization_pos (by omega)
  have h2a3 : ¬ 2 ∣ a₃ := fun ha => Nat.prime_two.not_dvd_one (h.coprime₃ ▸ Nat.dvd_gcd ha h2b3)
  have hvy3 : (sphereY₃ a₃ b₁ b₂ b₃).factorization 2 = 0 := by
    have hmul : sphereY₃ a₃ b₁ b₂ b₃ * b₃ = qLcm b₁ b₂ b₃ * a₃ := sphereY₃_mul_b₃
    have hf := congrArg (fun n => n.factorization 2) hmul
    rw [Nat.factorization_mul (Nat.ne_of_gt h.sphereY₃_pos) (Nat.ne_of_gt h.b₃_pos),
        Nat.factorization_mul (Nat.ne_of_gt h.qLcm_pos) (Nat.ne_of_gt h.a₃_pos)] at hf
    simp only [Finsupp.coe_add, Pi.add_apply, hvL,
      Nat.factorization_eq_zero_of_not_dvd h2a3, add_zero] at hf
    omega
  have hy3_odd : sphereY₃ a₃ b₁ b₂ b₃ % 2 = 1 := by
    have hnd : ¬ 2 ∣ sphereY₃ a₃ b₁ b₂ b₃ := fun hd => by
      have := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.ne_of_gt h.sphereY₃_pos)).mp hd; omega
    omega
  have hH_odd : sphereH a₁ a₂ a₃ b₁ b₂ b₃ % 2 = 1 :=
    Nat.odd_iff.mp (h.odd_sphereH_of_even_denom (by omega))
  have hvy1 : α - α₁₂ ≤ (sphereY₁ a₁ b₁ b₂ b₃).factorization 2 := by
    have hmul : sphereY₁ a₁ b₁ b₂ b₃ * b₁ = qLcm b₁ b₂ b₃ * a₁ := sphereY₁_mul_b₁
    have hf := congrArg (fun n => n.factorization 2) hmul
    rw [Nat.factorization_mul (Nat.ne_of_gt h.sphereY₁_pos) (Nat.ne_of_gt h.b₁_pos),
        Nat.factorization_mul (Nat.ne_of_gt h.qLcm_pos) (Nat.ne_of_gt h.a₁_pos)] at hf
    simp only [Finsupp.coe_add, Pi.add_apply, hvL] at hf
    omega
  have hvy2 : α - α₁₂ ≤ (sphereY₂ a₂ b₁ b₂ b₃).factorization 2 := by
    have hmul : sphereY₂ a₂ b₁ b₂ b₃ * b₂ = qLcm b₁ b₂ b₃ * a₂ := sphereY₂_mul_b₂
    have hf := congrArg (fun n => n.factorization 2) hmul
    rw [Nat.factorization_mul (Nat.ne_of_gt h.sphereY₂_pos) (Nat.ne_of_gt h.b₂_pos),
        Nat.factorization_mul (Nat.ne_of_gt h.qLcm_pos) (Nat.ne_of_gt h.a₂_pos)] at hf
    simp only [Finsupp.coe_add, Pi.add_apply, hvL] at hf
    omega
  have hdiff_ne : sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃ ≠ 0 :=
    Nat.sub_ne_zero_of_lt h.sphereY₃_lt_sphereH
  have hsum_ne : sphereH a₁ a₂ a₃ b₁ b₂ b₃ + sphereY₃ a₃ b₁ b₂ b₃ ≠ 0 := by
    have := h.sphereH_pos; omega
  have hv_prod_ge : max 3 (2 * (α - α₁₂)) ≤
      (sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃).factorization 2 +
      (sphereH a₁ a₂ a₃ b₁ b₂ b₃ + sphereY₃ a₃ b₁ b₂ b₃).factorization 2 := by
    have h8 : 2 ^ 3 ∣ (sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃) *
        (sphereH a₁ a₂ a₃ b₁ b₂ b₃ + sphereY₃ a₃ b₁ b₂ b₃) := by
      have h1 : (sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃) *
          (sphereH a₁ a₂ a₃ b₁ b₂ b₃ + sphereY₃ a₃ b₁ b₂ b₃) =
          sphereH a₁ a₂ a₃ b₁ b₂ b₃ ^ 2 - sphereY₃ a₃ b₁ b₂ b₃ ^ 2 := by
        rw [Nat.sq_sub_sq, mul_comm]
      have h2 := sq_mod_eight_odd' hH_odd
      have h3 := sq_mod_eight_odd' hy3_odd
      have hlt2 : sphereY₃ a₃ b₁ b₂ b₃ ^ 2 ≤ sphereH a₁ a₂ a₃ b₁ b₂ b₃ ^ 2 :=
        Nat.pow_le_pow_left (Nat.le_of_lt h.sphereY₃_lt_sphereH) 2
      rw [h1]; omega
    have hge3 := (Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero hdiff_ne hsum_ne)).mp h8
    rw [Nat.factorization_mul hdiff_ne hsum_ne] at hge3
    have hd1 : 2 ^ (2 * (α - α₁₂)) ∣ sphereY₁ a₁ b₁ b₂ b₃ ^ 2 := by
      have : 2 ^ (α - α₁₂) ∣ sphereY₁ a₁ b₁ b₂ b₃ :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.sphereY₁_pos)).mpr hvy1
      rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd this 2
    have hd2 : 2 ^ (2 * (α - α₁₂)) ∣ sphereY₂ a₂ b₁ b₂ b₃ ^ 2 := by
      have : 2 ^ (α - α₁₂) ∣ sphereY₂ a₂ b₁ b₂ b₃ :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.sphereY₂_pos)).mpr hvy2
      rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd this 2
    have hdp : 2 ^ (2 * (α - α₁₂)) ∣ (sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃) *
        (sphereH a₁ a₂ a₃ b₁ b₂ b₃ + sphereY₃ a₃ b₁ b₂ b₃) := by
      rw [h.sphere_diff_mul_sum]; exact dvd_add hd1 hd2
    have hge2 := (Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero hdiff_ne hsum_ne)).mp hdp
    rw [Nat.factorization_mul hdiff_ne hsum_ne] at hge2
    simp only [Finsupp.coe_add, Pi.add_apply] at hge3 hge2
    omega
  have hv_diff_ge1 : 1 ≤ (sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization hdiff_ne).mp
      (Nat.dvd_of_mod_eq_zero (by have := h.sphereY₃_lt_sphereH; omega))
  have hv_sum_ge1 : 1 ≤ (sphereH a₁ a₂ a₃ b₁ b₂ b₃ + sphereY₃ a₃ b₁ b₂ b₃).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization hsum_ne).mp
      (Nat.dvd_of_mod_eq_zero (by omega))
  have hnotboth4 : ¬ (4 ∣ sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃ ∧
      4 ∣ sphereH a₁ a₂ a₃ b₁ b₂ b₃ + sphereY₃ a₃ b₁ b₂ b₃) := by
    rintro ⟨h1, h2⟩
    have := h.sphereY₃_lt_sphereH
    omega
  set T₁ := qLcm b₁ b₂ b₃ * (a₁ * 10 ^ (numDigits a₂ + numDigits a₃) + a₂ * 10 ^ numDigits a₃)
  have hT₁_ne : T₁ ≠ 0 := by positivity [h.qLcm_pos, h.a₁_pos]
  have hvT₁ : α + numDigits a₃ ≤ T₁.factorization 2 := by
    have h1 : 2 ^ numDigits a₃ ∣ a₁ * 10 ^ (numDigits a₂ + numDigits a₃) := by
      rw [pow_add]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) _) _) _
    have h2 : 2 ^ numDigits a₃ ∣ a₂ * 10 ^ numDigits a₃ :=
      dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) _) _
    have hL : 2 ^ α ∣ qLcm b₁ b₂ b₃ :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.qLcm_pos)).mpr (by omega)
    have hT : 2 ^ (α + numDigits a₃) ∣ T₁ := by
      rw [pow_add]; exact mul_dvd_mul hL (dvd_add h1 h2)
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hT₁_ne).mp hT
  set S_term := prefixQ b₁ b₂ * 10 ^ numDigits b₃ * sphereY₃ a₃ b₁ b₂ b₃
  have hCpos : 0 < prefixQ b₁ b₂ := concat2_pos_of_left h.b₁_pos
  have hS_ne : S_term ≠ 0 := by positivity [h.sphereY₃_pos]
  have hvS : S_term.factorization 2 = numDigits b₃ + (prefixQ b₁ b₂).factorization 2 := by
    simp only [S_term]
    rw [Nat.factorization_mul (mul_ne_zero (Nat.ne_of_gt hCpos)
          (pow_ne_zero _ (by decide))) (Nat.ne_of_gt h.sphereY₃_pos),
        Nat.factorization_mul (Nat.ne_of_gt hCpos)
          (pow_ne_zero _ (by decide))]
    simp only [Finsupp.coe_add, Pi.add_apply, factorization_ten_pow_two, hvy3, add_zero]
    omega
  have hBdiff_ne : concat3 b₁ b₂ b₃ * (sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃) ≠ 0 :=
    mul_ne_zero (Nat.ne_of_gt h.concat_b_pos) hdiff_ne
  by_cases h4diff : 4 ∣ sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃
  · left
    have hnd4_sum : ¬ 4 ∣ sphereH a₁ a₂ a₃ b₁ b₂ b₃ + sphereY₃ a₃ b₁ b₂ b₃ := fun hs => hnotboth4 ⟨h4diff, hs⟩
    have hv_sum1 : (sphereH a₁ a₂ a₃ b₁ b₂ b₃ + sphereY₃ a₃ b₁ b₂ b₃).factorization 2 = 1 := by
      have hlt : ¬ 2 ≤ (sphereH a₁ a₂ a₃ b₁ b₂ b₃ + sphereY₃ a₃ b₁ b₂ b₃).factorization 2 := fun hle =>
        hnd4_sum ((Nat.prime_two.pow_dvd_iff_le_factorization hsum_ne).mpr hle)
      omega
    have hvBdiff : θ ≤
        (concat3 b₁ b₂ b₃ * (sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃)).factorization 2 := by
      rw [Nat.factorization_mul (Nat.ne_of_gt h.concat_b_pos) hdiff_ne]
      simp only [Finsupp.coe_add, Pi.add_apply, hvB]; omega
    have hle := le_factorization_of_add_eq Nat.prime_two hBdiff_ne hS_ne hT₁_ne h.tail_id_sub
      (le_trans (min_le_right _ _) hvBdiff) (le_trans (min_le_left _ _) hvT₁)
    omega
  · right
    have hv_diff1 : (sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃).factorization 2 = 1 := by
      have hlt : ¬ 2 ≤ (sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃).factorization 2 := fun hle =>
        h4diff ((Nat.prime_two.pow_dvd_iff_le_factorization hdiff_ne).mpr hle)
      omega
    have hvBdiff : (concat3 b₁ b₂ b₃ * (sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃)).factorization 2 = α + 1 := by
      rw [Nat.factorization_mul (Nat.ne_of_gt h.concat_b_pos) hdiff_ne]
      simp only [Finsupp.coe_add, Pi.add_apply, hvB, hv_diff1]
    have hdisj : numDigits a₃ = 1 ∨ numDigits b₃ + (prefixQ b₁ b₂).factorization 2 = α + 1 := by
      have hd3_pos := one_le_numDigits h.a₃_pos
      by_cases hd1 : numDigits a₃ = 1
      · exact Or.inl hd1
      · right
        have h1 := factorization_eq_of_add_eq_of_lt Nat.prime_two hBdiff_ne hT₁_ne h.tail_id_sub (by omega)
        have hS_eq : S_term.factorization 2 = α + 1 := by simpa only [S_term] using h1.trans hvBdiff
        omega
    have hBsum_ne : concat3 b₁ b₂ b₃ * (sphereH a₁ a₂ a₃ b₁ b₂ b₃ + sphereY₃ a₃ b₁ b₂ b₃) ≠ 0 :=
      mul_ne_zero (Nat.ne_of_gt h.concat_b_pos) hsum_ne
    have hvBsum : θ ≤
        (concat3 b₁ b₂ b₃ * (sphereH a₁ a₂ a₃ b₁ b₂ b₃ + sphereY₃ a₃ b₁ b₂ b₃)).factorization 2 := by
      rw [Nat.factorization_mul (Nat.ne_of_gt h.concat_b_pos) hsum_ne]
      simp only [Finsupp.coe_add, Pi.add_apply, hvB]; omega
    have hBb3_ne : (concat3 b₁ b₂ b₃ + b₃) * sphereY₃ a₃ b₁ b₂ b₃ ≠ 0 := by
      positivity [h.concat_b_pos, h.sphereY₃_pos]
    have hle := le_factorization_of_add_eq Nat.prime_two hT₁_ne hBb3_ne hBsum_ne h.tail_id_add.symm
      (le_trans (min_le_left _ _) hvT₁) (le_trans (min_le_right _ _) hvBsum)
    rw [Nat.factorization_mul (by positivity [h.concat_b_pos]) (Nat.ne_of_gt h.sphereY₃_pos)] at hle
    simp only [Finsupp.coe_add, Pi.add_apply, hvy3, add_zero] at hle
    exact ⟨hdisj, hle⟩

/-- Theorem F3: Exact 2-adic pinning when `b₃` dominates and `d₃ > e₃ + v₂(C) - α ≥ 2`,
plus the A2-even specialization `e₃ = 3 * v₂(b₃) - 2 * v₂(b₁) - 1`. -/
theorem f3_exact_two_adic_pinning (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃)
    (hdom : max (b₁.factorization 2) (b₂.factorization 2) < b₃.factorization 2)
    (hge2 : b₃.factorization 2 + 2 ≤ numDigits b₃ + (prefixQ b₁ b₂).factorization 2)
    (hlt : numDigits b₃ + (prefixQ b₁ b₂).factorization 2 < b₃.factorization 2 + numDigits a₃) :
    let α := b₃.factorization 2
    (sphereY₁ a₁ b₁ b₂ b₃ ^ 2 + sphereY₂ a₂ b₁ b₂ b₃ ^ 2).factorization 2 =
      numDigits b₃ + (prefixQ b₁ b₂).factorization 2 - α + 1 ∧
    2 * min (α - b₁.factorization 2) (α - b₂.factorization 2) ≤
      numDigits b₃ + (prefixQ b₁ b₂).factorization 2 - α + 1 ∧
    numDigits b₃ + (prefixQ b₁ b₂).factorization 2 - α + 1 ≤
      2 * min (α - b₁.factorization 2 + a₁.factorization 2)
              (α - b₂.factorization 2 + a₂.factorization 2) + 1 := by
  intro α
  have hvB : (concat3 b₁ b₂ b₃).factorization 2 = α := h.f1_exact_B_valuation (Or.inl rfl) hdom
  have hvL : (qLcm b₁ b₂ b₃).factorization 2 = α := by
    have := h.qLcm_factorization 2; omega
  have h2b3 : 2 ∣ b₃ := Nat.dvd_of_factorization_pos (by omega)
  have h2a3 : ¬ 2 ∣ a₃ := fun ha => Nat.prime_two.not_dvd_one (h.coprime₃ ▸ Nat.dvd_gcd ha h2b3)
  have hvy3 : (sphereY₃ a₃ b₁ b₂ b₃).factorization 2 = 0 := by
    have hmul : sphereY₃ a₃ b₁ b₂ b₃ * b₃ = qLcm b₁ b₂ b₃ * a₃ := sphereY₃_mul_b₃
    have hf := congrArg (fun n => n.factorization 2) hmul
    rw [Nat.factorization_mul (Nat.ne_of_gt h.sphereY₃_pos) (Nat.ne_of_gt h.b₃_pos),
        Nat.factorization_mul (Nat.ne_of_gt h.qLcm_pos) (Nat.ne_of_gt h.a₃_pos)] at hf
    simp only [Finsupp.coe_add, Pi.add_apply, hvL,
      Nat.factorization_eq_zero_of_not_dvd h2a3, add_zero] at hf
    omega
  have hvy1 : (sphereY₁ a₁ b₁ b₂ b₃).factorization 2 = α - b₁.factorization 2 + a₁.factorization 2 := by
    have hmul : sphereY₁ a₁ b₁ b₂ b₃ * b₁ = qLcm b₁ b₂ b₃ * a₁ := sphereY₁_mul_b₁
    have hf := congrArg (fun n => n.factorization 2) hmul
    rw [Nat.factorization_mul (Nat.ne_of_gt h.sphereY₁_pos) (Nat.ne_of_gt h.b₁_pos),
        Nat.factorization_mul (Nat.ne_of_gt h.qLcm_pos) (Nat.ne_of_gt h.a₁_pos)] at hf
    simp only [Finsupp.coe_add, Pi.add_apply, hvL] at hf
    omega
  have hvy2 : (sphereY₂ a₂ b₁ b₂ b₃).factorization 2 = α - b₂.factorization 2 + a₂.factorization 2 := by
    have hmul : sphereY₂ a₂ b₁ b₂ b₃ * b₂ = qLcm b₁ b₂ b₃ * a₂ := sphereY₂_mul_b₂
    have hf := congrArg (fun n => n.factorization 2) hmul
    rw [Nat.factorization_mul (Nat.ne_of_gt h.sphereY₂_pos) (Nat.ne_of_gt h.b₂_pos),
        Nat.factorization_mul (Nat.ne_of_gt h.qLcm_pos) (Nat.ne_of_gt h.a₂_pos)] at hf
    simp only [Finsupp.coe_add, Pi.add_apply, hvL] at hf
    omega
  set T₁ := qLcm b₁ b₂ b₃ * (a₁ * 10 ^ (numDigits a₂ + numDigits a₃) + a₂ * 10 ^ numDigits a₃)
  have hT₁_ne : T₁ ≠ 0 := by positivity [h.qLcm_pos, h.a₁_pos]
  have hvT₁ : α + numDigits a₃ ≤ T₁.factorization 2 := by
    have h1 : 2 ^ numDigits a₃ ∣ a₁ * 10 ^ (numDigits a₂ + numDigits a₃) := by
      rw [pow_add]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) _) _) _
    have h2 : 2 ^ numDigits a₃ ∣ a₂ * 10 ^ numDigits a₃ :=
      dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) _) _
    have hL : 2 ^ α ∣ qLcm b₁ b₂ b₃ :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.qLcm_pos)).mpr (by omega)
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hT₁_ne).mp (by rw [pow_add]; exact mul_dvd_mul hL (dvd_add h1 h2))
  set S_term := prefixQ b₁ b₂ * 10 ^ numDigits b₃ * sphereY₃ a₃ b₁ b₂ b₃
  have hCpos : 0 < prefixQ b₁ b₂ := concat2_pos_of_left h.b₁_pos
  have hS_ne : S_term ≠ 0 := by positivity [h.sphereY₃_pos]
  have hvS : S_term.factorization 2 = numDigits b₃ + (prefixQ b₁ b₂).factorization 2 := by
    simp only [S_term]
    rw [Nat.factorization_mul (mul_ne_zero (Nat.ne_of_gt hCpos)
          (pow_ne_zero _ (by decide))) (Nat.ne_of_gt h.sphereY₃_pos),
        Nat.factorization_mul (Nat.ne_of_gt hCpos)
          (pow_ne_zero _ (by decide))]
    simp only [Finsupp.coe_add, Pi.add_apply, factorization_ten_pow_two, hvy3, add_zero]
    omega
  have hdiff_ne : sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃ ≠ 0 :=
    Nat.sub_ne_zero_of_lt h.sphereY₃_lt_sphereH
  have hsum_ne : sphereH a₁ a₂ a₃ b₁ b₂ b₃ + sphereY₃ a₃ b₁ b₂ b₃ ≠ 0 := by
    have := h.sphereH_pos; omega
  have hvBdiff : (concat3 b₁ b₂ b₃ * (sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃)).factorization 2 =
      numDigits b₃ + (prefixQ b₁ b₂).factorization 2 := by
    have heq := h.tail_id_sub; rw [add_comm] at heq
    have := factorization_eq_of_add_eq_of_lt Nat.prime_two hS_ne hT₁_ne heq (by omega)
    omega
  have hv_diff : (sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃).factorization 2 =
      numDigits b₃ + (prefixQ b₁ b₂).factorization 2 - α := by
    rw [Nat.factorization_mul (Nat.ne_of_gt h.concat_b_pos) hdiff_ne] at hvBdiff
    simp only [Finsupp.coe_add, Pi.add_apply, hvB] at hvBdiff
    omega
  have hv2y3 : (2 * sphereY₃ a₃ b₁ b₂ b₃).factorization 2 = 1 := by
    rw [Nat.factorization_mul (by decide) (Nat.ne_of_gt h.sphereY₃_pos)]
    simp only [Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_self Nat.prime_two, hvy3, add_zero]
  have hv_sum : (sphereH a₁ a₂ a₃ b₁ b₂ b₃ + sphereY₃ a₃ b₁ b₂ b₃).factorization 2 = 1 := by
    have hadd : sphereH a₁ a₂ a₃ b₁ b₂ b₃ + sphereY₃ a₃ b₁ b₂ b₃ =
        2 * sphereY₃ a₃ b₁ b₂ b₃ + (sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃) := by
      have := h.sphereY₃_lt_sphereH; omega
    rw [hadd]
    have := factorization_add_of_lt (x := 2 * sphereY₃ a₃ b₁ b₂ b₃)
      (y := sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃)
      Nat.prime_two (mul_ne_zero (by decide) (Nat.ne_of_gt h.sphereY₃_pos)) (by omega)
    omega
  have hv_tot : (sphereY₁ a₁ b₁ b₂ b₃ ^ 2 + sphereY₂ a₂ b₁ b₂ b₃ ^ 2).factorization 2 =
      numDigits b₃ + (prefixQ b₁ b₂).factorization 2 - α + 1 := by
    rw [← h.sphere_diff_mul_sum, Nat.factorization_mul hdiff_ne hsum_ne]
    simp only [Finsupp.coe_add, Pi.add_apply, hv_diff, hv_sum]
  have hv_sq := factorization_two_sq_add_sq' (Nat.ne_of_gt h.sphereY₁_pos) (Nat.ne_of_gt h.sphereY₂_pos)
  rw [hvy1, hvy2] at hv_sq
  refine ⟨hv_tot, ?_, ?_⟩
  · split_ifs at hv_sq <;> omega
  · split_ifs at hv_sq <;> omega

/-- Theorem F3 A2-even specialization: if `d₃ = e₃ + 1`, `Odd b₂`, `2 ∣ b₁`, and
`v₂(b₁) < v₂(b₃) ≤ e₃ - 2`, then `e₃ = 3 * v₂(b₃) - 2 * v₂(b₁) - 1`. -/
theorem f3_a2_even_pinning (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃)
    (hd3 : numDigits a₃ = numDigits b₃ + 1)
    (hb2_odd : Odd b₂)
    (hb1_even : 1 ≤ b₁.factorization 2)
    (hdom1 : b₁.factorization 2 < b₃.factorization 2)
    (hαle : b₃.factorization 2 + 2 ≤ numDigits b₃) :
    numDigits b₃ = 3 * b₃.factorization 2 - 2 * b₁.factorization 2 - 1 := by
  have hv2_b2 : b₂.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.odd_iff] at hb2_odd; omega)
  have hdom : max (b₁.factorization 2) (b₂.factorization 2) < b₃.factorization 2 := by omega
  have hC_odd : Odd (prefixQ b₁ b₂) := by
    unfold prefixQ concat2
    have h2 : 2 ∣ b₁ * 10 ^ numDigits b₂ :=
      dvd_mul_of_dvd_right (dvd_trans (by decide : 2 ∣ 10)
        (dvd_pow_self 10 (Nat.ne_of_gt (numDigits_pos h.b₂_pos)))) b₁
    rcases h2 with ⟨k, hk⟩
    rw [hk]; rw [Nat.odd_iff] at hb2_odd ⊢; omega
  have hvC : (prefixQ b₁ b₂).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.odd_iff] at hC_odd; omega)
  have hpin := (h.f3_exact_two_adic_pinning hdom (by omega) (by omega)).1
  rw [hvC, add_zero] at hpin
  have hvL : (qLcm b₁ b₂ b₃).factorization 2 = b₃.factorization 2 := by
    have := h.qLcm_factorization 2; omega
  have h2b1 : 2 ∣ b₁ := Nat.dvd_of_factorization_pos (by omega)
  have h2a1 : ¬ 2 ∣ a₁ := fun ha => Nat.prime_two.not_dvd_one (h.coprime₁ ▸ Nat.dvd_gcd ha h2b1)
  have hva1 : a₁.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2a1
  have hvy1 : (sphereY₁ a₁ b₁ b₂ b₃).factorization 2 = b₃.factorization 2 - b₁.factorization 2 := by
    have hmul : sphereY₁ a₁ b₁ b₂ b₃ * b₁ = qLcm b₁ b₂ b₃ * a₁ := sphereY₁_mul_b₁
    have hf := congrArg (fun n => n.factorization 2) hmul
    rw [Nat.factorization_mul (Nat.ne_of_gt h.sphereY₁_pos) (Nat.ne_of_gt h.b₁_pos),
        Nat.factorization_mul (Nat.ne_of_gt h.qLcm_pos) (Nat.ne_of_gt h.a₁_pos)] at hf
    simp only [Finsupp.coe_add, Pi.add_apply, hvL, hva1, add_zero] at hf
    omega
  have hvy2 : b₃.factorization 2 ≤ (sphereY₂ a₂ b₁ b₂ b₃).factorization 2 := by
    have hmul : sphereY₂ a₂ b₁ b₂ b₃ * b₂ = qLcm b₁ b₂ b₃ * a₂ := sphereY₂_mul_b₂
    have hf := congrArg (fun n => n.factorization 2) hmul
    rw [Nat.factorization_mul (Nat.ne_of_gt h.sphereY₂_pos) (Nat.ne_of_gt h.b₂_pos),
        Nat.factorization_mul (Nat.ne_of_gt h.qLcm_pos) (Nat.ne_of_gt h.a₂_pos)] at hf
    simp only [Finsupp.coe_add, Pi.add_apply, hvL, hv2_b2, add_zero] at hf
    omega
  have hv_sq := factorization_two_sq_add_sq' (Nat.ne_of_gt h.sphereY₁_pos) (Nat.ne_of_gt h.sphereY₂_pos)
  have hne : (sphereY₁ a₁ b₁ b₂ b₃).factorization 2 ≠ (sphereY₂ a₂ b₁ b₂ b₃).factorization 2 := by omega
  simp only [hne, ↓reduceIte] at hv_sq
  omega

/-! ### Theorem F6: Primitive Quadruple GCD & `Ht ± ỹᵢ` Sum-of-Two-Squares Structure -/

/-- Theorem F6(1): `gcd(y₁, gcd(y₂, y₃)) = gcd(y₁, gcd(y₂, gcd(y₃, H))) = gcd(a₁, gcd(a₂, a₃))`. -/
theorem f6_primitive_gcd (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    Nat.gcd (sphereY₁ a₁ b₁ b₂ b₃) (Nat.gcd (sphereY₂ a₂ b₁ b₂ b₃) (sphereY₃ a₃ b₁ b₂ b₃)) =
      Nat.gcd a₁ (Nat.gcd a₂ a₃) ∧
    Nat.gcd (sphereY₁ a₁ b₁ b₂ b₃) (Nat.gcd (sphereY₂ a₂ b₁ b₂ b₃)
      (Nat.gcd (sphereY₃ a₃ b₁ b₂ b₃) (sphereH a₁ a₂ a₃ b₁ b₂ b₃))) =
      Nat.gcd a₁ (Nat.gcd a₂ a₃) := by
  set g := Nat.gcd a₁ (Nat.gcd a₂ a₃)
  set G := Nat.gcd (sphereY₁ a₁ b₁ b₂ b₃) (Nat.gcd (sphereY₂ a₂ b₁ b₂ b₃) (sphereY₃ a₃ b₁ b₂ b₃))
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ h.a₁_pos
  have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left _ h.sphereY₁_pos
  have hg_dvd_y1 : g ∣ sphereY₁ a₁ b₁ b₂ b₃ :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  have hg_dvd_y2 : g ∣ sphereY₂ a₂ b₁ b₂ b₃ :=
    dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)) _
  have hg_dvd_y3 : g ∣ sphereY₃ a₃ b₁ b₂ b₃ :=
    dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)) _
  have hg_dvd_G : g ∣ G := Nat.dvd_gcd hg_dvd_y1 (Nat.dvd_gcd hg_dvd_y2 hg_dvd_y3)
  have hG_dvd_g : G ∣ g := by
    rw [← Nat.factorization_le_iff_dvd (Nat.ne_of_gt hG_pos) (Nat.ne_of_gt hg_pos)]
    intro p
    by_cases hp : p.Prime
    · by_cases h0 : G.factorization p = 0
      · omega
      · have hpG : p ∣ G := Nat.dvd_of_factorization_pos h0
        have hp1 : p ∣ sphereY₁ a₁ b₁ b₂ b₃ := dvd_trans hpG (Nat.gcd_dvd_left _ _)
        have hp2 : p ∣ sphereY₂ a₂ b₁ b₂ b₃ := dvd_trans hpG (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
        have hp3 : p ∣ sphereY₃ a₃ b₁ b₂ b₃ := dvd_trans hpG (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
        have hpL : ¬ p ∣ qLcm b₁ b₂ b₃ := by
          intro hdL
          have hE : 0 < (qLcm b₁ b₂ b₃).factorization p :=
            (hp.dvd_iff_one_le_factorization (Nat.ne_of_gt h.qLcm_pos)).mp hdL
          obtain ⟨d1, d2, d3⟩ := h.dvd_sphereY_iff_lt_qLcm hp hE
          have l1 := d1.mp hp1; have l2 := d2.mp hp2; have l3 := d3.mp hp3
          have hqf := h.qLcm_factorization p
          omega
        have hq0 : (qLcm b₁ b₂ b₃).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpL
        have hdiv0 : ∀ {b : ℕ}, b ∣ qLcm b₁ b₂ b₃ → (qLcm b₁ b₂ b₃ / b).factorization p = 0 := by
          intro b hd
          exact Nat.factorization_eq_zero_of_not_dvd (fun hdp => hpL (Nat.div_mul_cancel hd ▸ dvd_mul_of_dvd_left hdp b))
        have e1 : (sphereY₁ a₁ b₁ b₂ b₃).factorization p = a₁.factorization p := by
          unfold sphereY₁
          have hne : qLcm b₁ b₂ b₃ / b₁ ≠ 0 :=
            Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd h.qLcm_pos b₁_dvd_qLcm) h.b₁_pos)
          rw [Nat.factorization_mul hne (Nat.ne_of_gt h.a₁_pos)]
          simp [hdiv0 (b₁_dvd_qLcm (b₁ := b₁) (b₂ := b₂) (b₃ := b₃))]
        have e2 : (sphereY₂ a₂ b₁ b₂ b₃).factorization p = a₂.factorization p := by
          unfold sphereY₂
          have hne : qLcm b₁ b₂ b₃ / b₂ ≠ 0 :=
            Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd h.qLcm_pos b₂_dvd_qLcm) h.b₂_pos)
          rw [Nat.factorization_mul hne (Nat.ne_of_gt h.a₂_pos)]
          simp [hdiv0 (b₂_dvd_qLcm (b₁ := b₁) (b₂ := b₂) (b₃ := b₃))]
        have e3 : (sphereY₃ a₃ b₁ b₂ b₃).factorization p = a₃.factorization p := by
          unfold sphereY₃
          have hne : qLcm b₁ b₂ b₃ / b₃ ≠ 0 :=
            Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd h.qLcm_pos b₃_dvd_qLcm) h.b₃_pos)
          rw [Nat.factorization_mul hne (Nat.ne_of_gt h.a₃_pos)]
          simp [hdiv0 (b₃_dvd_qLcm (b₁ := b₁) (b₂ := b₂) (b₃ := b₃))]
        have hGfac : G.factorization p =
            min ((sphereY₁ a₁ b₁ b₂ b₃).factorization p)
              (min ((sphereY₂ a₂ b₁ b₂ b₃).factorization p) ((sphereY₃ a₃ b₁ b₂ b₃).factorization p)) := by
          simp only [G]
          rw [Nat.factorization_gcd (Nat.ne_of_gt h.sphereY₁_pos)
                (Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ h.sphereY₂_pos)),
              Nat.factorization_gcd (Nat.ne_of_gt h.sphereY₂_pos) (Nat.ne_of_gt h.sphereY₃_pos)]
          rfl
        have hgfac : g.factorization p =
            min (a₁.factorization p) (min (a₂.factorization p) (a₃.factorization p)) := by
          simp only [g]
          rw [Nat.factorization_gcd (Nat.ne_of_gt h.a₁_pos)
                (Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ h.a₂_pos)),
              Nat.factorization_gcd (Nat.ne_of_gt h.a₂_pos) (Nat.ne_of_gt h.a₃_pos)]
          rfl
        omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hGeq : G = g := Nat.dvd_antisymm hG_dvd_g hg_dvd_G
  have hg_dvd_H : g ∣ sphereH a₁ a₂ a₃ b₁ b₂ b₃ := by
    have h2 : g ^ 2 ∣ sphereH a₁ a₂ a₃ b₁ b₂ b₃ ^ 2 := by
      rw [← h.sphere_eq]
      exact dvd_add (dvd_add (pow_dvd_pow_of_dvd hg_dvd_y1 2) (pow_dvd_pow_of_dvd hg_dvd_y2 2))
        (pow_dvd_pow_of_dvd hg_dvd_y3 2)
    exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp h2
  refine ⟨hGeq, ?_⟩
  have hassoc :
      Nat.gcd (sphereY₁ a₁ b₁ b₂ b₃) (Nat.gcd (sphereY₂ a₂ b₁ b₂ b₃)
        (Nat.gcd (sphereY₃ a₃ b₁ b₂ b₃) (sphereH a₁ a₂ a₃ b₁ b₂ b₃))) =
      Nat.gcd G (sphereH a₁ a₂ a₃ b₁ b₂ b₃) := by
    simp only [G, Nat.gcd_assoc]
  rw [hassoc, hGeq, Nat.gcd_eq_left hg_dvd_H]

private theorem even_factorization_sq_add_sq_nat {r : ℕ} (hr : r.Prime) (hr4 : r % 4 = 3) :
    ∀ {m : ℕ} {u v : ℕ}, m ≠ 0 → m = u ^ 2 + v ^ 2 → Even (m.factorization r) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro u v hm heq
    by_cases hdvd : r ∣ m
    · obtain ⟨⟨u', hu'⟩, ⟨v', hv'⟩⟩ := dvd_and_dvd_of_dvd_sq_add_sq_nat hr hr4 (heq ▸ hdvd)
      set m' := u' ^ 2 + v' ^ 2
      have hmnat : m = r ^ 2 * m' := by rw [heq, hu', hv']; simp only [m']; ring
      have hm'ne : m' ≠ 0 := by intro h0; rw [h0, mul_zero] at hmnat; exact hm hmnat
      have hm'lt : m' < m := by
        have hr2 : 1 < r ^ 2 := by nlinarith [hr.two_le]
        rw [hmnat]; exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm'ne) hr2
      have hfac : m.factorization r = 2 + m'.factorization r := by
        rw [hmnat, Nat.factorization_mul (pow_ne_zero 2 hr.ne_zero) hm'ne]; simp [hr]
      rw [hfac]
      obtain ⟨k, hk⟩ := ih m' hm'lt hm'ne rfl
      exact ⟨k + 1, by omega⟩
    · rw [Nat.factorization_eq_zero_of_not_dvd hdvd]; exact ⟨0, rfl⟩

/-- Helper for F6(2): for any primitive Pythagorean quadruple `u₁² + u₂² + u₃² = Ht²` with
`gcd(u₁, gcd(u₂, u₃)) = 1` and `u₁, u₂, u₃ > 0`, both `Ht - u₃` and `Ht + u₃` have even `r`-adic
valuation for every prime `r ≡ 3 (mod 4)`, and their odd parts are `≡ 1 (mod 4)`. -/
private theorem primitive_quad_diff_sum_props {u₁ u₂ u₃ Ht : ℕ}
    (hu1 : 0 < u₁) (hu2 : 0 < u₂) (hu3 : 0 < u₃)
    (hsph : u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 = Ht ^ 2)
    (hgcd : Nat.gcd u₁ (Nat.gcd u₂ u₃) = 1) :
    (∀ r : ℕ, r.Prime → r % 4 = 3 →
      Even ((Ht - u₃).factorization r) ∧ Even ((Ht + u₃).factorization r)) ∧
    ((Ht - u₃) / 2 ^ (Ht - u₃).factorization 2) % 4 = 1 ∧
    ((Ht + u₃) / 2 ^ (Ht + u₃).factorization 2) % 4 = 1 := by
  have hu3_lt : u₃ < Ht := by
    have h1 : 0 < u₁ ^ 2 := Nat.pow_pos hu1
    by_contra hle; push Not at hle
    have : Ht ^ 2 ≤ u₃ ^ 2 := Nat.pow_le_pow_left hle 2; omega
  have hdiff_ne : Ht - u₃ ≠ 0 := Nat.sub_ne_zero_of_lt hu3_lt
  have hsum_ne : Ht + u₃ ≠ 0 := by omega
  have hprod : (Ht - u₃) * (Ht + u₃) = u₁ ^ 2 + u₂ ^ 2 := by
    have : Ht ^ 2 - u₃ ^ 2 = u₁ ^ 2 + u₂ ^ 2 := by omega
    rw [← this, Nat.sq_sub_sq, mul_comm]
  have hev_all : ∀ r : ℕ, r.Prime → r % 4 = 3 →
      Even ((Ht - u₃).factorization r) ∧ Even ((Ht + u₃).factorization r) := by
    intro r hr hr4
    have hev_prod := even_factorization_sq_add_sq_nat hr hr4 (by positivity) (rfl : u₁ ^ 2 + u₂ ^ 2 = _)
    rw [← hprod, Nat.factorization_mul hdiff_ne hsum_ne] at hev_prod
    simp only [Finsupp.coe_add, Pi.add_apply] at hev_prod
    have hnotboth : ¬ (r ∣ Ht - u₃ ∧ r ∣ Ht + u₃) := by
      rintro ⟨hd1, hd2⟩
      have h2u3 : r ∣ 2 * u₃ := by
        have : (Ht - u₃) + 2 * u₃ = Ht + u₃ := by omega
        exact (Nat.dvd_add_right hd1).mp (this.symm ▸ hd2)
      have hr2 : ¬ r ∣ 2 := by
        intro hd; have := Nat.le_of_dvd (by decide) hd; omega
      have hru3 : r ∣ u₃ := (hr.dvd_mul.mp h2u3).resolve_left hr2
      have hr12 : r ∣ u₁ ^ 2 + u₂ ^ 2 := hprod ▸ dvd_mul_of_dvd_left hd1 _
      obtain ⟨hru1, hru2⟩ := dvd_and_dvd_of_dvd_sq_add_sq_nat hr hr4 hr12
      have hrgcd : r ∣ Nat.gcd u₁ (Nat.gcd u₂ u₃) := Nat.dvd_gcd hru1 (Nat.dvd_gcd hru2 hru3)
      rw [hgcd] at hrgcd
      exact hr.not_dvd_one hrgcd
    by_cases h1 : r ∣ Ht - u₃
    · have hnd2 : ¬ r ∣ Ht + u₃ := fun h2 => hnotboth ⟨h1, h2⟩
      have z2 : (Ht + u₃).factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hnd2
      rw [z2, add_zero] at hev_prod
      exact ⟨hev_prod, by rw [z2]; exact ⟨0, rfl⟩⟩
    · have z1 : (Ht - u₃).factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd h1
      rw [z1, zero_add] at hev_prod
      exact ⟨by rw [z1]; exact ⟨0, rfl⟩, hev_prod⟩
  have hodd_part : ∀ n : ℕ, n ≠ 0 →
      (∀ r : ℕ, r.Prime → r % 4 = 3 → Even (n.factorization r)) →
      (n / 2 ^ n.factorization 2) % 4 = 1 := by
    intro n hn hevn
    apply odd_mod_four_eq_one_of_even_mod_four_eq_three _ (odd_div_ordProj_two' hn)
    intro r hr hr4
    have hmul : 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) = n :=
      Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)
    have hne' : n / 2 ^ n.factorization 2 ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; exact hn hmul.symm
    have hfac := congrArg (fun k => k.factorization r) hmul
    rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) hne', Nat.factorization_pow] at hfac
    have h2r : (2 : ℕ).factorization r = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      h2r, mul_zero, zero_add] at hfac
    rw [hfac]; exact hevn r hr hr4
  exact ⟨hev_all,
    hodd_part (Ht - u₃) hdiff_ne (fun r hr hr4 => (hev_all r hr hr4).1),
    hodd_part (Ht + u₃) hsum_ne (fun r hr hr4 => (hev_all r hr hr4).2)⟩

/-- Theorem F6(2) & (3): For the primitive coordinates `ỹᵢ = yᵢ / g`, `Ht = H / g` where
`g = gcd(a₁, gcd(a₂, a₃))`, all six `Ht ± ỹᵢ` have even `r`-adic valuations for every prime
`r ≡ 3 (mod 4)` and odd parts `≡ 1 (mod 4)`; moreover, if `Odd b₃` and `d₃ ≥ e₃ ≥ 3`, then
`ỹ₃ ≡ 1 (mod 4)`, `Ht ≡ 1 (mod 4)`, and `(Ht - ỹ₃) / 2^e₃ ≡ 1 (mod 4)`. -/
theorem f6_primitive_mod_four (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    let g := Nat.gcd a₁ (Nat.gcd a₂ a₃)
    let y₁' := sphereY₁ a₁ b₁ b₂ b₃ / g
    let y₂' := sphereY₂ a₂ b₁ b₂ b₃ / g
    let y₃' := sphereY₃ a₃ b₁ b₂ b₃ / g
    let H' := sphereH a₁ a₂ a₃ b₁ b₂ b₃ / g
    ((∀ r : ℕ, r.Prime → r % 4 = 3 →
        Even ((H' - y₁').factorization r) ∧ Even ((H' + y₁').factorization r) ∧
        Even ((H' - y₂').factorization r) ∧ Even ((H' + y₂').factorization r) ∧
        Even ((H' - y₃').factorization r) ∧ Even ((H' + y₃').factorization r)) ∧
     ((H' - y₁') / 2 ^ (H' - y₁').factorization 2) % 4 = 1 ∧
     ((H' + y₁') / 2 ^ (H' + y₁').factorization 2) % 4 = 1 ∧
     ((H' - y₂') / 2 ^ (H' - y₂').factorization 2) % 4 = 1 ∧
     ((H' + y₂') / 2 ^ (H' + y₂').factorization 2) % 4 = 1 ∧
     ((H' - y₃') / 2 ^ (H' - y₃').factorization 2) % 4 = 1 ∧
     ((H' + y₃') / 2 ^ (H' + y₃').factorization 2) % 4 = 1) ∧
    (Odd b₃ → 3 ≤ numDigits b₃ → numDigits b₃ ≤ numDigits a₃ →
      y₃' % 4 = 1 ∧ H' % 4 = 1 ∧ ((H' - y₃') / 2 ^ numDigits b₃) % 4 = 1) := by
  intro g y₁' y₂' y₃' H'
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ h.a₁_pos
  have hd1 : g ∣ sphereY₁ a₁ b₁ b₂ b₃ := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  have hd2 : g ∣ sphereY₂ a₂ b₁ b₂ b₃ :=
    dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)) _
  have hd3 : g ∣ sphereY₃ a₃ b₁ b₂ b₃ :=
    dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)) _
  have hdH : g ∣ sphereH a₁ a₂ a₃ b₁ b₂ b₃ := by
    have h2 : g ^ 2 ∣ sphereH a₁ a₂ a₃ b₁ b₂ b₃ ^ 2 := by
      rw [← h.sphere_eq]
      exact dvd_add (dvd_add (pow_dvd_pow_of_dvd hd1 2) (pow_dvd_pow_of_dvd hd2 2))
        (pow_dvd_pow_of_dvd hd3 2)
    exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp h2
  have hy1'_pos : 0 < y₁' := Nat.div_pos (Nat.le_of_dvd h.sphereY₁_pos hd1) hg_pos
  have hy2'_pos : 0 < y₂' := Nat.div_pos (Nat.le_of_dvd h.sphereY₂_pos hd2) hg_pos
  have hy3'_pos : 0 < y₃' := Nat.div_pos (Nat.le_of_dvd h.sphereY₃_pos hd3) hg_pos
  have hsph' : y₁' ^ 2 + y₂' ^ 2 + y₃' ^ 2 = H' ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hg_pos)
    have e1 : g ^ 2 * y₁' ^ 2 = sphereY₁ a₁ b₁ b₂ b₃ ^ 2 := by rw [← mul_pow, Nat.mul_div_cancel' hd1]
    have e2 : g ^ 2 * y₂' ^ 2 = sphereY₂ a₂ b₁ b₂ b₃ ^ 2 := by rw [← mul_pow, Nat.mul_div_cancel' hd2]
    have e3 : g ^ 2 * y₃' ^ 2 = sphereY₃ a₃ b₁ b₂ b₃ ^ 2 := by rw [← mul_pow, Nat.mul_div_cancel' hd3]
    have eH : g ^ 2 * H' ^ 2 = sphereH a₁ a₂ a₃ b₁ b₂ b₃ ^ 2 := by rw [← mul_pow, Nat.mul_div_cancel' hdH]
    calc g ^ 2 * (y₁' ^ 2 + y₂' ^ 2 + y₃' ^ 2)
        = g ^ 2 * y₁' ^ 2 + g ^ 2 * y₂' ^ 2 + g ^ 2 * y₃' ^ 2 := by ring
      _ = sphereY₁ a₁ b₁ b₂ b₃ ^ 2 + sphereY₂ a₂ b₁ b₂ b₃ ^ 2 + sphereY₃ a₃ b₁ b₂ b₃ ^ 2 := by
          rw [e1, e2, e3]
      _ = sphereH a₁ a₂ a₃ b₁ b₂ b₃ ^ 2 := h.sphere_eq
      _ = g ^ 2 * H' ^ 2 := eH.symm
  have hgcd' : Nat.gcd y₁' (Nat.gcd y₂' y₃') = 1 := by
    have hmul : g * Nat.gcd y₁' (Nat.gcd y₂' y₃') = g := by
      rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left,
          Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2, Nat.mul_div_cancel' hd3]
      exact h.f6_primitive_gcd.1
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hmul)
  have h3 := primitive_quad_diff_sum_props hy1'_pos hy2'_pos hy3'_pos hsph' hgcd'
  have h1 := primitive_quad_diff_sum_props hy2'_pos hy3'_pos hy1'_pos (by linarith [hsph'])
    (by rw [← hgcd']; simp only [Nat.gcd_comm, Nat.gcd_left_comm])
  have h2 := primitive_quad_diff_sum_props hy1'_pos hy3'_pos hy2'_pos (by linarith [hsph'])
    (by rw [← hgcd']; simp only [Nat.gcd_comm])
  refine ⟨⟨fun r hr hr4 => ⟨(h1.1 r hr hr4).1, (h1.1 r hr hr4).2,
      (h2.1 r hr hr4).1, (h2.1 r hr hr4).2, (h3.1 r hr hr4).1, (h3.1 r hr hr4).2⟩,
    h1.2.1, h1.2.2, h2.2.1, h2.2.2, h3.2.1, h3.2.2⟩, ?_⟩
  intro hodd he3 hle
  obtain ⟨⟨hb1_odd, hb2_odd, hβ_odd, hq_odd⟩, ⟨hv1, hv2⟩, _, hf4, _, _⟩ := h.f2_odd_tail_universal hodd
  have hv_tot := (hf4 hle (by omega)).1
  have hvg : g.factorization 2 = a₃.factorization 2 := by
    simp only [g]
    rw [Nat.factorization_gcd (Nat.ne_of_gt h.a₁_pos) (Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ h.a₂_pos)),
        Nat.factorization_gcd (Nat.ne_of_gt h.a₂_pos) (Nat.ne_of_gt h.a₃_pos)]
    simp only [Finsupp.inf_apply]
    omega
  have hodd_v2 : ∀ {n : ℕ}, Odd n → n.factorization 2 = 0 := fun ho =>
    Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.odd_iff] at ho; omega)
  have hvy3 : (sphereY₃ a₃ b₁ b₂ b₃).factorization 2 = a₃.factorization 2 := by
    unfold sphereY₃
    have hmul : (qLcm b₁ b₂ b₃ / b₃) * b₃ = qLcm b₁ b₂ b₃ := Nat.div_mul_cancel b₃_dvd_qLcm
    have hnd : ¬ 2 ∣ qLcm b₁ b₂ b₃ / b₃ := fun hd => by
      have : 2 ∣ qLcm b₁ b₂ b₃ := hmul ▸ dvd_mul_of_dvd_left hd b₃
      rw [Nat.odd_iff] at hq_odd; omega
    have hne : qLcm b₁ b₂ b₃ / b₃ ≠ 0 :=
      Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd h.qLcm_pos b₃_dvd_qLcm) h.b₃_pos)
    rw [Nat.factorization_mul hne (Nat.ne_of_gt h.a₃_pos)]
    simp [Nat.factorization_eq_zero_of_not_dvd hnd]
  have hvy3' : y₃'.factorization 2 = 0 := by
    have hmul : g * y₃' = sphereY₃ a₃ b₁ b₂ b₃ := Nat.mul_div_cancel' hd3
    have hf := congrArg (fun n => n.factorization 2) hmul
    rw [Nat.factorization_mul (Nat.ne_of_gt hg_pos) (Nat.ne_of_gt hy3'_pos)] at hf
    simp only [Finsupp.coe_add, Pi.add_apply, hvg, hvy3] at hf; omega
  have hy3'_odd : y₃' % 2 = 1 := by
    have hnd : ¬ 2 ∣ y₃' := fun hd => by
      have := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.ne_of_gt hy3'_pos)).mp hd; omega
    omega
  have hy3'_lt : y₃' < H' := by
    have : 0 < y₁' ^ 2 := Nat.pow_pos hy1'_pos
    by_contra hge; push Not at hge
    have : H' ^ 2 ≤ y₃' ^ 2 := Nat.pow_le_pow_left hge 2; omega
  have hdiff_ne' : H' - y₃' ≠ 0 := Nat.sub_ne_zero_of_lt hy3'_lt
  have hsum_ne' : H' + y₃' ≠ 0 := by omega
  -- Compute v₂(H' - y₃') = numDigits b₃
  have hmul_diff : g * (H' - y₃') = sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃ := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_div_cancel' hdH, Nat.mul_div_cancel' hd3]
  have hmul_sum : g * (H' + y₃') = sphereH a₁ a₂ a₃ b₁ b₂ b₃ + sphereY₃ a₃ b₁ b₂ b₃ := by
    rw [mul_add, Nat.mul_div_cancel' hdH, Nat.mul_div_cancel' hd3]
  have hdiff_v2 : (H' - y₃').factorization 2 = numDigits b₃ := by
    have hsum_v2_tot : (H' - y₃').factorization 2 + (H' + y₃').factorization 2 = numDigits b₃ + 1 := by
      have hprod_eq : g ^ 2 * ((H' - y₃') * (H' + y₃')) =
          sphereY₁ a₁ b₁ b₂ b₃ ^ 2 + sphereY₂ a₂ b₁ b₂ b₃ ^ 2 := by
        rw [← h.sphere_diff_mul_sum, ← hmul_diff, ← hmul_sum]; ring
      have hf := congrArg (fun n => n.factorization 2) hprod_eq
      rw [Nat.factorization_mul (pow_ne_zero 2 (Nat.ne_of_gt hg_pos)) (mul_ne_zero hdiff_ne' hsum_ne'),
          Nat.factorization_pow, Nat.factorization_mul hdiff_ne' hsum_ne'] at hf
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hvg, hv_tot] at hf
      omega
    -- Show v₂(H' - y₃') ≥ 2 (using tail_id_sub or simply that v₂(H' - y₃') = e₃ ≥ 3 from T₁ and S_term)
    have hB_ge : 2 ^ numDigits b₃ ∣ concat3 b₁ b₂ b₃ * (H' - y₃') := by
      -- Since g * B * (H' - y₃') + C * 10^e₃ * y₃ = T₁ and v₂(g) = m, v₂(S_term) = e₃ + m, v₂(T₁) ≥ d₃ + m + 1
      have h1 : 2 ^ (numDigits b₃ + a₃.factorization 2) ∣
          concat3 b₁ b₂ b₃ * (sphereH a₁ a₂ a₃ b₁ b₂ b₃ - sphereY₃ a₃ b₁ b₂ b₃) := by
        have hT1 : 2 ^ (numDigits b₃ + a₃.factorization 2) ∣
            qLcm b₁ b₂ b₃ * (a₁ * 10 ^ (numDigits a₂ + numDigits a₃) + a₂ * 10 ^ numDigits a₃) := by
          have ha1 : 2 ^ (numDigits b₃ + a₃.factorization 2) ∣ a₁ * 10 ^ (numDigits a₂ + numDigits a₃) := by
            have hf : (a₁ * 10 ^ (numDigits a₂ + numDigits a₃)).factorization 2 =
                a₁.factorization 2 + (numDigits a₂ + numDigits a₃) := by
              rw [Nat.factorization_mul (Nat.ne_of_gt h.a₁_pos) (pow_ne_zero _ (by decide))]
              simp only [Finsupp.coe_add, Pi.add_apply, factorization_ten_pow_two]
            exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity [h.a₁_pos])).mpr (by omega)
          have ha2 : 2 ^ (numDigits b₃ + a₃.factorization 2) ∣ a₂ * 10 ^ numDigits a₃ := by
            have hf : (a₂ * 10 ^ numDigits a₃).factorization 2 = a₂.factorization 2 + numDigits a₃ := by
              rw [Nat.factorization_mul (Nat.ne_of_gt h.a₂_pos) (pow_ne_zero _ (by decide))]
              simp only [Finsupp.coe_add, Pi.add_apply, factorization_ten_pow_two]
            exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity [h.a₂_pos])).mpr (by omega)
          exact dvd_mul_of_dvd_right (dvd_add ha1 ha2) _
        have hS1 : 2 ^ (numDigits b₃ + a₃.factorization 2) ∣
            prefixQ b₁ b₂ * 10 ^ numDigits b₃ * sphereY₃ a₃ b₁ b₂ b₃ := by
          rw [pow_add]
          have d1 : 2 ^ numDigits b₃ ∣ prefixQ b₁ b₂ * 10 ^ numDigits b₃ :=
            dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) _) _
          have d2 : 2 ^ a₃.factorization 2 ∣ sphereY₃ a₃ b₁ b₂ b₃ :=
            (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.sphereY₃_pos)).mpr (by omega)
          exact mul_dvd_mul d1 d2
        exact (Nat.dvd_add_left hS1).mp (h.tail_id_sub.symm ▸ hT1)
      rw [← hmul_diff] at h1
      have hne_lhs : concat3 b₁ b₂ b₃ * (g * (H' - y₃')) ≠ 0 :=
        mul_ne_zero (Nat.ne_of_gt h.concat_b_pos) (mul_ne_zero (Nat.ne_of_gt hg_pos) hdiff_ne')
      have hle_v := (Nat.prime_two.pow_dvd_iff_le_factorization hne_lhs).mp h1
      rw [Nat.factorization_mul (Nat.ne_of_gt h.concat_b_pos) (mul_ne_zero (Nat.ne_of_gt hg_pos) hdiff_ne'),
          Nat.factorization_mul (Nat.ne_of_gt hg_pos) hdiff_ne'] at hle_v
      simp only [Finsupp.coe_add, Pi.add_apply, hodd_v2 hβ_odd, hvg, zero_add] at hle_v
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero (Nat.ne_of_gt h.concat_b_pos) hdiff_ne')).mpr
        (by rw [Nat.factorization_mul (Nat.ne_of_gt h.concat_b_pos) hdiff_ne']; simp [hodd_v2 hβ_odd]; omega)
    have hv_ge : numDigits b₃ ≤ (H' - y₃').factorization 2 := by
      have hle_v := (Nat.prime_two.pow_dvd_iff_le_factorization
        (mul_ne_zero (Nat.ne_of_gt h.concat_b_pos) hdiff_ne')).mp hB_ge
      rw [Nat.factorization_mul (Nat.ne_of_gt h.concat_b_pos) hdiff_ne'] at hle_v
      simp only [Finsupp.coe_add, Pi.add_apply, hodd_v2 hβ_odd, zero_add] at hle_v
      exact hle_v
    have hsum_v2_ge1 : 1 ≤ (H' + y₃').factorization 2 := by
      have hH'_odd : H' % 2 = 1 := by
        have h2d : 2 ∣ H' - y₃' := Nat.dvd_of_factorization_pos (by omega)
        omega
      exact (Nat.prime_two.dvd_iff_one_le_factorization hsum_ne').mp (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  set w' := (H' - y₃') / 2 ^ numDigits b₃
  have hw'_mod4 : w' % 4 = 1 := by
    have := h3.2.1; rwa [hdiff_v2] at this
  have hH'_eq : H' = y₃' + 2 ^ numDigits b₃ * w' := by
    have hd : 2 ^ numDigits b₃ ∣ H' - y₃' := hdiff_v2 ▸ Nat.ordProj_dvd (H' - y₃') 2
    have e : 2 ^ numDigits b₃ * w' = H' - y₃' := Nat.mul_div_cancel' hd
    omega
  have hsum_eq : H' + y₃' = 2 * (y₃' + 2 ^ (numDigits b₃ - 1) * w') := by
    have hpow : 2 ^ numDigits b₃ = 2 * 2 ^ (numDigits b₃ - 1) := by
      conv_lhs => rw [show numDigits b₃ = (numDigits b₃ - 1) + 1 by omega, pow_succ, mul_comm]
    rw [hH'_eq, hpow]; ring
  have h4pow : 4 ∣ 2 ^ (numDigits b₃ - 1) := by
    have : 2 ^ 2 ∣ 2 ^ (numDigits b₃ - 1) := Nat.pow_dvd_pow 2 (by omega)
    exact this
  have hodd_fac : (y₃' + 2 ^ (numDigits b₃ - 1) * w') % 2 = 1 := by
    have h2 : 2 ∣ 2 ^ (numDigits b₃ - 1) * w' := dvd_mul_of_dvd_left (dvd_trans (by decide : 2 ∣ 4) h4pow) w'
    omega
  have hv_sum1 : (H' + y₃').factorization 2 = 1 := by
    rw [hsum_eq, Nat.factorization_mul (by decide) (by omega)]
    simp [Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ y₃' + 2 ^ (numDigits b₃ - 1) * w')]
  have hsum_odd4 : (y₃' + 2 ^ (numDigits b₃ - 1) * w') % 4 = 1 := by
    have := h3.2.2
    rw [hv_sum1, pow_one, hsum_eq, Nat.mul_div_cancel_left _ (by decide)] at this
    exact this
  have hy3'_mod4 : y₃' % 4 = 1 := by
    have h4mul : 4 ∣ 2 ^ (numDigits b₃ - 1) * w' := dvd_mul_of_dvd_left h4pow w'
    omega
  have hH'_mod4 : H' % 4 = 1 := by
    have h4p : 4 ∣ 2 ^ numDigits b₃ := by
      have : 2 ^ 2 ∣ 2 ^ numDigits b₃ := Nat.pow_dvd_pow 2 (by omega)
      exact this
    have h4mul : 4 ∣ 2 ^ numDigits b₃ * w' := dvd_mul_of_dvd_left h4p w'
    omega
  exact ⟨hy3'_mod4, hH'_mod4, hw'_mod4⟩

end IsSolution

end ConcatConjecture
