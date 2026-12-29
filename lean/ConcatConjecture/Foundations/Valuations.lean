import ConcatConjecture.Foundations.Basic
import Mathlib.Data.Nat.Factorization.Basic

namespace ConcatConjecture

namespace IsSolution

variable {a₁ a₂ a₃ b₁ b₂ b₃ : ℕ}

private theorem coprime_factorization_zero {a b p : ℕ} (hp : p.Prime)
    (hc : Nat.Coprime a b) (hb : 0 < b.factorization p) :
    a.factorization p = 0 := by
  have hdvd : p ∣ b := Nat.dvd_of_factorization_pos (Nat.ne_of_gt hb)
  have hndvd : ¬ p ∣ a := fun ha => hp.not_dvd_one (hc ▸ Nat.dvd_gcd ha hdvd)
  exact Nat.factorization_eq_zero_of_not_dvd hndvd

private theorem pow_dvd_of_le_factorization {n p k : ℕ} (hp : p.Prime)
    (hn : n ≠ 0) (hk : k ≤ n.factorization p) : p ^ k ∣ n :=
  (hp.pow_dvd_iff_le_factorization hn).mpr hk

private theorem dvd_div_pow_iff {n p k : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hk : k ≤ n.factorization p) :
    p ∣ n / p ^ k ↔ k < n.factorization p := by
  have hpk : p ^ k ∣ n := pow_dvd_of_le_factorization hp hn hk
  constructor
  · intro hdiv
    have hmul : p ^ (k + 1) ∣ n := by
      rw [pow_succ]
      rcases hdiv with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      calc n = p ^ k * (n / p ^ k) := (Nat.mul_div_cancel' hpk).symm
        _ = p ^ k * (p * q) := by rw [hq]
        _ = p ^ k * p * q := by ring
    exact (hp.pow_dvd_iff_le_factorization hn).mp hmul
  · intro hlt
    have hmul : p ^ (k + 1) ∣ n :=
      (hp.pow_dvd_iff_le_factorization hn).mpr hlt
    rw [pow_succ] at hmul
    rcases hmul with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hpos : 0 < p ^ k := Nat.pow_pos hp.pos
    have : n = p ^ k * (p * q) := by linarith [hq]
    rw [this, Nat.mul_div_cancel_left _ hpos]

/-- Reduced integer sum-of-squares equation at any prime `p` with positive denominator valuation.
Dividing the cleared-denominator equation by `p ^ (S - M)` where
`M = max (v_p(b₁), v_p(b₂), v_p(b₃)) > 0` yields `x₁^2 + x₂^2 + x₃^2 = y^2` where
`p ∣ xᵢ ↔ v_p(bᵢ) < M`, and `¬ p ∣ y` implies `v_p(concat3 b₁ b₂ b₃) = M + v_p(concat3 a₁ a₂ a₃)`. -/
theorem exists_reduced_at_prime (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) {p : ℕ} (hp : p.Prime)
    (hM : 0 < max (b₁.factorization p) (max (b₂.factorization p) (b₃.factorization p))) :
    let v₁ := b₁.factorization p
    let v₂ := b₂.factorization p
    let v₃ := b₃.factorization p
    let M := max v₁ (max v₂ v₃)
    ∃ x₁ x₂ x₃ y : ℕ,
      x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = y ^ 2 ∧
      (p ∣ x₁ ↔ v₁ < M) ∧
      (p ∣ x₂ ↔ v₂ < M) ∧
      (p ∣ x₃ ↔ v₃ < M) ∧
      (¬ p ∣ y → (concat3 b₁ b₂ b₃).factorization p = M + (concat3 a₁ a₂ a₃).factorization p) := by
  intro v₁ v₂ v₃ M
  set A := concat3 a₁ a₂ a₃
  set B := concat3 b₁ b₂ b₃
  set X₁ := a₁ * b₂ * b₃ * B
  set X₂ := b₁ * a₂ * b₃ * B
  set X₃ := b₁ * b₂ * a₃ * B
  set Y := b₁ * b₂ * b₃ * A
  have ha₁ : a₁ ≠ 0 := Nat.ne_of_gt h.a₁_pos
  have ha₂ : a₂ ≠ 0 := Nat.ne_of_gt h.a₂_pos
  have ha₃ : a₃ ≠ 0 := Nat.ne_of_gt h.a₃_pos
  have hb₁ : b₁ ≠ 0 := Nat.ne_of_gt h.b₁_pos
  have hb₂ : b₂ ≠ 0 := Nat.ne_of_gt h.b₂_pos
  have hb₃ : b₃ ≠ 0 := Nat.ne_of_gt h.b₃_pos
  have hA : A ≠ 0 := Nat.ne_of_gt h.concat_a_pos
  have hB : B ≠ 0 := Nat.ne_of_gt h.concat_b_pos
  have hX₁ne : X₁ ≠ 0 := by positivity
  have hX₂ne : X₂ ≠ 0 := by positivity
  have hX₃ne : X₃ ≠ 0 := by positivity
  have hYne : Y ≠ 0 := by positivity
  set vA := A.factorization p
  set vB := B.factorization p
  set S := v₁ + v₂ + v₃ + vB
  set k := S - M
  have hv₁M : v₁ ≤ M := le_max_left _ _
  have hv₂M : v₂ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hv₃M : v₃ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hMS : M ≤ S := by omega
  have hfX₁ : X₁.factorization p = a₁.factorization p + v₂ + v₃ + vB := by
    simp only [X₁, v₂, v₃, vB]
    rw [Nat.factorization_mul (by positivity) hB,
        Nat.factorization_mul (by positivity) hb₃,
        Nat.factorization_mul ha₁ hb₂]
    simp
  have hfX₂ : X₂.factorization p = v₁ + a₂.factorization p + v₃ + vB := by
    simp only [X₂, v₁, v₃, vB]
    rw [Nat.factorization_mul (by positivity) hB,
        Nat.factorization_mul (by positivity) hb₃,
        Nat.factorization_mul hb₁ ha₂]
    simp
  have hfX₃ : X₃.factorization p = v₁ + v₂ + a₃.factorization p + vB := by
    simp only [X₃, v₁, v₂, vB]
    rw [Nat.factorization_mul (by positivity) hB,
        Nat.factorization_mul (by positivity) ha₃,
        Nat.factorization_mul hb₁ hb₂]
    simp
  have hfY : Y.factorization p = v₁ + v₂ + v₃ + vA := by
    simp only [Y, v₁, v₂, v₃, vA]
    rw [Nat.factorization_mul (by positivity) hA,
        Nat.factorization_mul (by positivity) hb₃,
        Nat.factorization_mul hb₁ hb₂]
    simp
  have hkX₁ : k ≤ X₁.factorization p := by omega
  have hkX₂ : k ≤ X₂.factorization p := by omega
  have hkX₃ : k ≤ X₃.factorization p := by omega
  have hdvd₁ : p ^ k ∣ X₁ := pow_dvd_of_le_factorization hp hX₁ne hkX₁
  have hdvd₂ : p ^ k ∣ X₂ := pow_dvd_of_le_factorization hp hX₂ne hkX₂
  have hdvd₃ : p ^ k ∣ X₃ := pow_dvd_of_le_factorization hp hX₃ne hkX₃
  have hnat : X₁ ^ 2 + X₂ ^ 2 + X₃ ^ 2 = Y ^ 2 := h.nat_eq
  have hdvdY2 : (p ^ k) ^ 2 ∣ Y ^ 2 := by
    rw [← hnat]
    exact dvd_add (dvd_add (pow_dvd_pow_of_dvd hdvd₁ 2) (pow_dvd_pow_of_dvd hdvd₂ 2))
      (pow_dvd_pow_of_dvd hdvd₃ 2)
  have hdvdY : p ^ k ∣ Y := by
    have : p ^ (2 * k) ∣ Y ^ 2 := by
      rwa [Nat.mul_comm, pow_mul]
    have hle : 2 * k ≤ (Y ^ 2).factorization p :=
      (hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hYne)).mp this
    rw [Nat.factorization_pow] at hle
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hle
    exact pow_dvd_of_le_factorization hp hYne (by omega)
  have hkY : k ≤ Y.factorization p :=
    (hp.pow_dvd_iff_le_factorization hYne).mp hdvdY
  refine ⟨X₁ / p ^ k, X₂ / p ^ k, X₃ / p ^ k, Y / p ^ k, ?_, ?_, ?_, ?_, ?_⟩
  · have hpos : 0 < (p ^ k) ^ 2 := Nat.pow_pos (Nat.pow_pos hp.pos)
    have hmul :
        (p ^ k) ^ 2 * ((X₁ / p ^ k) ^ 2 + (X₂ / p ^ k) ^ 2 + (X₃ / p ^ k) ^ 2) =
          (p ^ k) ^ 2 * (Y / p ^ k) ^ 2 := by
      have e1 : (p ^ k) ^ 2 * (X₁ / p ^ k) ^ 2 = X₁ ^ 2 := by
        rw [← mul_pow, Nat.mul_div_cancel' hdvd₁]
      have e2 : (p ^ k) ^ 2 * (X₂ / p ^ k) ^ 2 = X₂ ^ 2 := by
        rw [← mul_pow, Nat.mul_div_cancel' hdvd₂]
      have e3 : (p ^ k) ^ 2 * (X₃ / p ^ k) ^ 2 = X₃ ^ 2 := by
        rw [← mul_pow, Nat.mul_div_cancel' hdvd₃]
      have eY : (p ^ k) ^ 2 * (Y / p ^ k) ^ 2 = Y ^ 2 := by
        rw [← mul_pow, Nat.mul_div_cancel' hdvdY]
      calc (p ^ k) ^ 2 * ((X₁ / p ^ k) ^ 2 + (X₂ / p ^ k) ^ 2 + (X₃ / p ^ k) ^ 2)
          = (p ^ k) ^ 2 * (X₁ / p ^ k) ^ 2 + (p ^ k) ^ 2 * (X₂ / p ^ k) ^ 2 +
              (p ^ k) ^ 2 * (X₃ / p ^ k) ^ 2 := by ring
        _ = X₁ ^ 2 + X₂ ^ 2 + X₃ ^ 2 := by rw [e1, e2, e3]
        _ = Y ^ 2 := hnat
        _ = (p ^ k) ^ 2 * (Y / p ^ k) ^ 2 := eY.symm
    exact Nat.eq_of_mul_eq_mul_left hpos hmul
  · rw [dvd_div_pow_iff hp hX₁ne hkX₁, hfX₁]
    constructor
    · intro hlt
      by_contra hge
      have hv1eq : v₁ = M := by omega
      have ha1z : a₁.factorization p = 0 := coprime_factorization_zero hp h.coprime₁ (by omega)
      omega
    · intro hlt; omega
  · rw [dvd_div_pow_iff hp hX₂ne hkX₂, hfX₂]
    constructor
    · intro hlt
      by_contra hge
      have hv2eq : v₂ = M := by omega
      have ha2z : a₂.factorization p = 0 := coprime_factorization_zero hp h.coprime₂ (by omega)
      omega
    · intro hlt; omega
  · rw [dvd_div_pow_iff hp hX₃ne hkX₃, hfX₃]
    constructor
    · intro hlt
      by_contra hge
      have hv3eq : v₃ = M := by omega
      have ha3z : a₃.factorization p = 0 := coprime_factorization_zero hp h.coprime₃ (by omega)
      omega
    · intro hlt; omega
  · intro hndvd
    have hnotlt : ¬ k < Y.factorization p := by
      rwa [← dvd_div_pow_iff hp hYne hkY]
    have hkeq : Y.factorization p = k := by omega
    omega

/-- General prime unique-maximum theorem: if one denominator `b₁` has strictly larger `p`-adic
valuation than both `b₂` and `b₃`, then `v_p(concat3 b₁ b₂ b₃) = v_p(b₁) + v_p(concat3 a₁ a₂ a₃)`. -/
theorem concat_b_factorization_eq_of_unique_max₁ (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃)
    {p : ℕ} (hp : p.Prime)
    (h12 : b₂.factorization p < b₁.factorization p)
    (h13 : b₃.factorization p < b₁.factorization p) :
    (concat3 b₁ b₂ b₃).factorization p =
      b₁.factorization p + (concat3 a₁ a₂ a₃).factorization p := by
  have hM : max (b₁.factorization p) (max (b₂.factorization p) (b₃.factorization p)) =
      b₁.factorization p := by omega
  have hMpos : 0 < max (b₁.factorization p) (max (b₂.factorization p) (b₃.factorization p)) := by
    omega
  obtain ⟨x₁, x₂, x₃, y, heq, hx₁, hx₂, hx₃, hy⟩ := h.exists_reduced_at_prime hp hMpos
  have hnd₁ : ¬ p ∣ x₁ := by rw [hx₁, hM]; omega
  have hd₂ : p ∣ x₂ := by rw [hx₂, hM]; exact h12
  have hd₃ : p ∣ x₃ := by rw [hx₃, hM]; exact h13
  have hndy : ¬ p ∣ y := by
    intro hdy
    have hpy2 : p ∣ y ^ 2 := dvd_trans hdy (dvd_pow_self y (by decide))
    have hpx2 : p ∣ x₂ ^ 2 := dvd_trans hd₂ (dvd_pow_self x₂ (by decide))
    have hpx3 : p ∣ x₃ ^ 2 := dvd_trans hd₃ (dvd_pow_self x₃ (by decide))
    have hpx1 : p ∣ x₁ ^ 2 := by
      have : x₁ ^ 2 + (x₂ ^ 2 + x₃ ^ 2) = y ^ 2 := by linarith
      exact (Nat.dvd_add_left (dvd_add hpx2 hpx3)).mp (this ▸ hpy2)
    exact hnd₁ (hp.dvd_of_dvd_pow hpx1)
  simpa [hM] using hy hndy

theorem concat_b_factorization_eq_of_unique_max₂ (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃)
    {p : ℕ} (hp : p.Prime)
    (h21 : b₁.factorization p < b₂.factorization p)
    (h23 : b₃.factorization p < b₂.factorization p) :
    (concat3 b₁ b₂ b₃).factorization p =
      b₂.factorization p + (concat3 a₁ a₂ a₃).factorization p := by
  have hM : max (b₁.factorization p) (max (b₂.factorization p) (b₃.factorization p)) =
      b₂.factorization p := by omega
  have hMpos : 0 < max (b₁.factorization p) (max (b₂.factorization p) (b₃.factorization p)) := by
    omega
  obtain ⟨x₁, x₂, x₃, y, heq, hx₁, hx₂, hx₃, hy⟩ := h.exists_reduced_at_prime hp hMpos
  have hd₁ : p ∣ x₁ := by rw [hx₁, hM]; exact h21
  have hnd₂ : ¬ p ∣ x₂ := by rw [hx₂, hM]; omega
  have hd₃ : p ∣ x₃ := by rw [hx₃, hM]; exact h23
  have hndy : ¬ p ∣ y := by
    intro hdy
    have hpy2 : p ∣ y ^ 2 := dvd_trans hdy (dvd_pow_self y (by decide))
    have hpx1 : p ∣ x₁ ^ 2 := dvd_trans hd₁ (dvd_pow_self x₁ (by decide))
    have hpx3 : p ∣ x₃ ^ 2 := dvd_trans hd₃ (dvd_pow_self x₃ (by decide))
    have hpx2 : p ∣ x₂ ^ 2 := by
      have : x₂ ^ 2 + (x₁ ^ 2 + x₃ ^ 2) = y ^ 2 := by linarith
      exact (Nat.dvd_add_left (dvd_add hpx1 hpx3)).mp (this ▸ hpy2)
    exact hnd₂ (hp.dvd_of_dvd_pow hpx2)
  simpa [hM] using hy hndy

theorem concat_b_factorization_eq_of_unique_max₃ (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃)
    {p : ℕ} (hp : p.Prime)
    (h31 : b₁.factorization p < b₃.factorization p)
    (h32 : b₂.factorization p < b₃.factorization p) :
    (concat3 b₁ b₂ b₃).factorization p =
      b₃.factorization p + (concat3 a₁ a₂ a₃).factorization p := by
  have hM : max (b₁.factorization p) (max (b₂.factorization p) (b₃.factorization p)) =
      b₃.factorization p := by omega
  have hMpos : 0 < max (b₁.factorization p) (max (b₂.factorization p) (b₃.factorization p)) := by
    omega
  obtain ⟨x₁, x₂, x₃, y, heq, hx₁, hx₂, hx₃, hy⟩ := h.exists_reduced_at_prime hp hMpos
  have hd₁ : p ∣ x₁ := by rw [hx₁, hM]; exact h31
  have hd₂ : p ∣ x₂ := by rw [hx₂, hM]; exact h32
  have hnd₃ : ¬ p ∣ x₃ := by rw [hx₃, hM]; omega
  have hndy : ¬ p ∣ y := by
    intro hdy
    have hpy2 : p ∣ y ^ 2 := dvd_trans hdy (dvd_pow_self y (by decide))
    have hpx1 : p ∣ x₁ ^ 2 := dvd_trans hd₁ (dvd_pow_self x₁ (by decide))
    have hpx2 : p ∣ x₂ ^ 2 := dvd_trans hd₂ (dvd_pow_self x₂ (by decide))
    have hpx3 : p ∣ x₃ ^ 2 := by
      have : x₃ ^ 2 + (x₁ ^ 2 + x₂ ^ 2) = y ^ 2 := by linarith
      exact (Nat.dvd_add_left (dvd_add hpx1 hpx2)).mp (this ▸ hpy2)
    exact hnd₃ (hp.dvd_of_dvd_pow hpx3)
  simpa [hM] using hy hndy

/-! ### Complete 2-adic structural obstruction -/

private theorem sq_mod_four (n : ℕ) : n ^ 2 % 4 = n % 2 := by
  have h := Nat.mod_lt n (by decide : 0 < 4)
  have : n ^ 2 % 4 = (n % 4) ^ 2 % 4 := by
    rw [Nat.pow_mod]
  rw [this]
  have h2 : n % 2 = (n % 4) % 2 := by omega
  rw [h2]
  generalize n % 4 = r at h ⊢
  interval_cases r <;> decide

/-- If at least one denominator is even, then the maximum 2-adic valuation `M` among
`b₁, b₂, b₃` is attained at a STRICTLY UNIQUE index, `v₂(concat3 b₁ b₂ b₃) = M + v₂(concat3 a₁ a₂ a₃)`,
and `2 ∣ b₃`. -/
theorem two_adic_of_even_denom (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃)
    (heven : 0 < max (b₁.factorization 2) (max (b₂.factorization 2) (b₃.factorization 2))) :
    let v₁ := b₁.factorization 2
    let v₂ := b₂.factorization 2
    let v₃ := b₃.factorization 2
    let M := max v₁ (max v₂ v₃)
    ((v₁ = M ∧ v₂ < M ∧ v₃ < M) ∨
     (v₁ < M ∧ v₂ = M ∧ v₃ < M) ∨
     (v₁ < M ∧ v₂ < M ∧ v₃ = M)) ∧
    (concat3 b₁ b₂ b₃).factorization 2 = M + (concat3 a₁ a₂ a₃).factorization 2 ∧
    2 ∣ b₃ := by
  intro v₁ v₂ v₃ M
  obtain ⟨x₁, x₂, x₃, y, heq, hx₁, hx₂, hx₃, hy⟩ :=
    h.exists_reduced_at_prime Nat.prime_two heven
  have hmod : (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) % 4 = y ^ 2 % 4 := congrArg (· % 4) heq
  rw [Nat.add_mod, Nat.add_mod (x₁ ^ 2), sq_mod_four, sq_mod_four, sq_mod_four, sq_mod_four] at hmod
  have hsum : x₁ % 2 + x₂ % 2 + x₃ % 2 = 1 ∧ y % 2 = 1 := by
    have h1 : x₁ % 2 = 1 ∨ x₂ % 2 = 1 ∨ x₃ % 2 = 1 := by
      have : v₁ = M ∨ v₂ = M ∨ v₃ = M := by omega
      rcases this with h1 | h2 | h3
      · left; have : ¬ 2 ∣ x₁ := by rw [hx₁]; omega
        omega
      · right; left; have : ¬ 2 ∣ x₂ := by rw [hx₂]; omega
        omega
      · right; right; have : ¬ 2 ∣ x₃ := by rw [hx₃]; omega
        omega
    omega
  have hndy : ¬ 2 ∣ y := by omega
  have hvB : (concat3 b₁ b₂ b₃).factorization 2 = M + (concat3 a₁ a₂ a₃).factorization 2 := hy hndy
  have h2B : 2 ∣ concat3 b₁ b₂ b₃ :=
    Nat.dvd_of_factorization_pos (by omega)
  have h2b3 : 2 ∣ b₃ := by
    have hcon := concat3_modEq_last b₁ b₂ b₃
    have h10 : 2 ∣ 10 ^ numDigits b₃ :=
      dvd_trans (by decide : 2 ∣ 10) (dvd_pow_self 10 (Nat.ne_of_gt (numDigits_pos h.b₃_pos)))
    have hmod2 : concat3 b₁ b₂ b₃ % 2 = b₃ % 2 := hcon.of_dvd h10
    omega
  refine ⟨?_, hvB, h2b3⟩
  have huniq :
      (x₁ % 2 = 1 ∧ x₂ % 2 = 0 ∧ x₃ % 2 = 0) ∨
      (x₁ % 2 = 0 ∧ x₂ % 2 = 1 ∧ x₃ % 2 = 0) ∨
      (x₁ % 2 = 0 ∧ x₂ % 2 = 0 ∧ x₃ % 2 = 1) := by omega
  rcases huniq with ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩
  · left
    have n1 : ¬ 2 ∣ x₁ := by omega
    have d2 : 2 ∣ x₂ := by omega
    have d3 : 2 ∣ x₃ := by omega
    rw [hx₁] at n1; rw [hx₂] at d2; rw [hx₃] at d3
    omega
  · right; left
    have d1 : 2 ∣ x₁ := by omega
    have n2 : ¬ 2 ∣ x₂ := by omega
    have d3 : 2 ∣ x₃ := by omega
    rw [hx₁] at d1; rw [hx₂] at n2; rw [hx₃] at d3
    omega
  · right; right
    have d1 : 2 ∣ x₁ := by omega
    have d2 : 2 ∣ x₂ := by omega
    have n3 : ¬ 2 ∣ x₃ := by omega
    rw [hx₁] at d1; rw [hx₂] at d2; rw [hx₃] at n3
    omega

/-- Corollary: if any denominator `b₁, b₂, b₃` is even, then `b₃` must be even. -/
theorem two_dvd_b₃_of_even_denom (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃)
    (he : 2 ∣ b₁ ∨ 2 ∣ b₂ ∨ 2 ∣ b₃) : 2 ∣ b₃ := by
  have hpos : 0 < max (b₁.factorization 2) (max (b₂.factorization 2) (b₃.factorization 2)) := by
    rcases he with h1 | h2 | h3
    · have := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.ne_of_gt h.b₁_pos)).mp h1; omega
    · have := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.ne_of_gt h.b₂_pos)).mp h2; omega
    · have := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.ne_of_gt h.b₃_pos)).mp h3; omega
  exact (h.two_adic_of_even_denom hpos).2.2

/-- If all three denominators `b₁, b₂, b₃` are odd, then both `a₁` and `a₂` must be even. -/
theorem even_a₁_a₂_of_all_odd_denoms (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃)
    (hb₁ : b₁ % 2 = 1) (hb₂ : b₂ % 2 = 1) (hb₃ : b₃ % 2 = 1) :
    2 ∣ a₁ ∧ 2 ∣ a₂ := by
  have hBmod : concat3 b₁ b₂ b₃ % 2 = 1 := by
    have hcon := concat3_modEq_last b₁ b₂ b₃
    have h10 : 2 ∣ 10 ^ numDigits b₃ :=
      dvd_trans (by decide : 2 ∣ 10) (dvd_pow_self 10 (Nat.ne_of_gt (numDigits_pos h.b₃_pos)))
    have : concat3 b₁ b₂ b₃ % 2 = b₃ % 2 := hcon.of_dvd h10
    omega
  have hAmod : concat3 a₁ a₂ a₃ % 2 = a₃ % 2 := by
    have hcon := concat3_modEq_last a₁ a₂ a₃
    have h10 : 2 ∣ 10 ^ numDigits a₃ :=
      dvd_trans (by decide : 2 ∣ 10) (dvd_pow_self 10 (Nat.ne_of_gt (numDigits_pos h.a₃_pos)))
    exact hcon.of_dvd h10
  have hmod :
      ((a₁ * b₂ * b₃ * concat3 b₁ b₂ b₃) ^ 2 +
        (b₁ * a₂ * b₃ * concat3 b₁ b₂ b₃) ^ 2 +
        (b₁ * b₂ * a₃ * concat3 b₁ b₂ b₃) ^ 2) % 4 =
      (b₁ * b₂ * b₃ * concat3 a₁ a₂ a₃) ^ 2 % 4 :=
    congrArg (· % 4) h.nat_eq
  rw [Nat.add_mod, Nat.add_mod (_ ^ 2), sq_mod_four, sq_mod_four, sq_mod_four, sq_mod_four] at hmod
  have e1 : (a₁ * b₂ * b₃ * concat3 b₁ b₂ b₃) % 2 = a₁ % 2 := by
    simp [Nat.mul_mod, hb₂, hb₃, hBmod]
  have e2 : (b₁ * a₂ * b₃ * concat3 b₁ b₂ b₃) % 2 = a₂ % 2 := by
    simp [Nat.mul_mod, hb₁, hb₃, hBmod]
  have e3 : (b₁ * b₂ * a₃ * concat3 b₁ b₂ b₃) % 2 = a₃ % 2 := by
    simp [Nat.mul_mod, hb₁, hb₂, hBmod]
  have e4 : (b₁ * b₂ * b₃ * concat3 a₁ a₂ a₃) % 2 = a₃ % 2 := by
    simp [Nat.mul_mod, hb₁, hb₂, hb₃, hAmod]
  rw [e1, e2, e3, e4] at hmod
  constructor <;> omega

/-! ### 3-adic two-way tie obstruction -/

private theorem sq_mod_three (n : ℕ) : n ^ 2 % 3 = if 3 ∣ n then 0 else 1 := by
  have h := Nat.mod_lt n (by decide : 0 < 3)
  rw [Nat.pow_mod]
  simp only [Nat.dvd_iff_mod_eq_zero]
  generalize n % 3 = r at h ⊢
  interval_cases r <;> decide

/-- At `p = 3`, a two-way tie for the positive maximum 3-adic valuation among `b₁, b₂, b₃`
is impossible (since `1 + 1 + 0 ≡ 2 (mod 3)` is a quadratic non-residue mod 3). -/
theorem three_adic_no_two_way_tie (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃)
    (h3 : 0 < max (b₁.factorization 3) (max (b₂.factorization 3) (b₃.factorization 3))) :
    let v₁ := b₁.factorization 3
    let v₂ := b₂.factorization 3
    let v₃ := b₃.factorization 3
    let M := max v₁ (max v₂ v₃)
    ¬ ((v₁ = M ∧ v₂ = M ∧ v₃ < M) ∨
       (v₁ = M ∧ v₂ < M ∧ v₃ = M) ∨
       (v₁ < M ∧ v₂ = M ∧ v₃ = M)) := by
  intro v₁ v₂ v₃ M htie
  obtain ⟨x₁, x₂, x₃, y, heq, hx₁, hx₂, hx₃, _⟩ :=
    h.exists_reduced_at_prime Nat.prime_three h3
  have hmod : (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) % 3 = y ^ 2 % 3 := congrArg (· % 3) heq
  rw [Nat.add_mod, Nat.add_mod (x₁ ^ 2), sq_mod_three, sq_mod_three, sq_mod_three, sq_mod_three] at hmod
  rcases htie with ⟨e1, e2, l3⟩ | ⟨e1, l2, e3⟩ | ⟨l1, e2, e3⟩
  · have n1 : ¬ 3 ∣ x₁ := by rw [hx₁]; omega
    have n2 : ¬ 3 ∣ x₂ := by rw [hx₂]; omega
    have d3 : 3 ∣ x₃ := by rw [hx₃]; exact l3
    simp only [n1, n2, d3, ↓reduceIte] at hmod
    by_cases hy : 3 ∣ y <;> simp [hy] at hmod
  · have n1 : ¬ 3 ∣ x₁ := by rw [hx₁]; omega
    have d2 : 3 ∣ x₂ := by rw [hx₂]; exact l2
    have n3 : ¬ 3 ∣ x₃ := by rw [hx₃]; omega
    simp only [n1, d2, n3, ↓reduceIte] at hmod
    by_cases hy : 3 ∣ y <;> simp [hy] at hmod
  · have d1 : 3 ∣ x₁ := by rw [hx₁]; exact l1
    have n2 : ¬ 3 ∣ x₂ := by rw [hx₂]; omega
    have n3 : ¬ 3 ∣ x₃ := by rw [hx₃]; omega
    simp only [d1, n2, n3, ↓reduceIte] at hmod
    by_cases hy : 3 ∣ y <;> simp [hy] at hmod

end IsSolution

end ConcatConjecture
