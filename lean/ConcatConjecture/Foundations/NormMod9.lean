import ConcatConjecture.Foundations.Core
namespace ConcatConjecture

/-- The decimal discriminant `Δ_dec = (b₁*10^(n₂+n₃))² + (b₂*10^n₃)² + b₃² - β²` in `ℤ`. -/
def deltaDec (a₂ a₃ b₁ b₂ b₃ : ℕ) : ℤ :=
  ((b₁ * 10 ^ (numDigits a₂ + numDigits a₃) : ℕ) : ℤ) ^ 2 +
    ((b₂ * 10 ^ numDigits a₃ : ℕ) : ℤ) ^ 2 +
    (b₃ : ℤ) ^ 2 -
    (concat3 b₁ b₂ b₃ : ℤ) ^ 2

private theorem even_factorization_sq_add_sq {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) :
    ∀ {m : ℕ} {u v : ℤ}, m ≠ 0 → (m : ℤ) = u ^ 2 + v ^ 2 → Even (m.factorization p) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro u v hm heq
    by_cases hdvd : p ∣ m
    · have hz : (p : ℤ) ∣ u ^ 2 + v ^ 2 := by
        rw [← heq]; exact Int.natCast_dvd_natCast.mpr hdvd
      obtain ⟨⟨u', hu'⟩, ⟨v', hv'⟩⟩ := dvd_and_dvd_of_dvd_sq_add_sq_int hp hp4 hz
      have hmul : (m : ℤ) = (p ^ 2 : ℕ) * (u' ^ 2 + v' ^ 2) := by
        rw [heq, hu', hv']; push_cast; ring
      have hnn : 0 ≤ u' ^ 2 + v' ^ 2 := by positivity
      set m' := (u' ^ 2 + v' ^ 2).natAbs
      have hm'z : (m' : ℤ) = u' ^ 2 + v' ^ 2 := Int.natAbs_of_nonneg hnn
      have hmnat : m = p ^ 2 * m' := by
        have : (m : ℤ) = ((p ^ 2 * m' : ℕ) : ℤ) := by
          push_cast; rw [hm'z]; exact hmul
        exact_mod_cast this
      have hm'ne : m' ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hmnat; exact hm hmnat
      have hm'lt : m' < m := by
        have hp2 : 1 < p ^ 2 := by nlinarith [hp.two_le]
        rw [hmnat]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm'ne) hp2
      have hfac : m.factorization p = 2 + m'.factorization p := by
        rw [hmnat, Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) hm'ne]
        simp [hp]
      rw [hfac]
      obtain ⟨k, hk⟩ := ih m' hm'lt hm'ne hm'z
      exact ⟨k + 1, by omega⟩
    · rw [Nat.factorization_eq_zero_of_not_dvd hdvd]
      exact ⟨0, rfl⟩

namespace IsSolution

variable {a₁ a₂ a₃ b₁ b₂ b₃ : ℕ}

/-! ### Theorem 4a: Gaussian Norm Identity & `(D-norm)` -/

theorem exists_gaussian_norm_eq (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    ∃ u v s : ℤ, 0 < s ∧ u ^ 2 + v ^ 2 = deltaDec a₂ a₃ b₁ b₂ b₃ * s ^ 2 := by
  set t₁ : ℤ := ((b₁ * 10 ^ (numDigits a₂ + numDigits a₃) : ℕ) : ℤ)
  set t₂ : ℤ := ((b₂ * 10 ^ numDigits a₃ : ℕ) : ℤ)
  set t₃ : ℤ := (b₃ : ℤ)
  set β : ℤ := (concat3 b₁ b₂ b₃ : ℤ)
  set H : ℤ := (sphereH a₁ a₂ a₃ b₁ b₂ b₃ : ℤ)
  set y₁ : ℤ := (sphereY₁ a₁ b₁ b₂ b₃ : ℤ)
  set y₂ : ℤ := (sphereY₂ a₂ b₁ b₂ b₃ : ℤ)
  set y₃ : ℤ := (sphereY₃ a₃ b₁ b₂ b₃ : ℤ)
  set s : ℤ := H + y₃
  set u : ℤ := (β + t₃) * y₁ - t₁ * s
  set v : ℤ := (β + t₃) * y₂ - t₂ * s
  have hs : 0 < s := by
    have hH : (0 : ℤ) < H := Nat.cast_pos.mpr h.sphereH_pos
    have hy3 : (0 : ℤ) < y₃ := Nat.cast_pos.mpr h.sphereY₃_pos
    linarith
  have hsph : H ^ 2 - y₁ ^ 2 - y₂ ^ 2 - y₃ ^ 2 = 0 := by
    have hnat : sphereY₁ a₁ b₁ b₂ b₃ ^ 2 + sphereY₂ a₂ b₁ b₂ b₃ ^ 2 +
        sphereY₃ a₃ b₁ b₂ b₃ ^ 2 = sphereH a₁ a₂ a₃ b₁ b₂ b₃ ^ 2 := h.sphere_eq
    have hz : y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 = H ^ 2 := by
      simp only [y₁, y₂, y₃, H]; exact_mod_cast hnat
    linarith
  have hlin : β * H - t₁ * y₁ - t₂ * y₂ - t₃ * y₃ = 0 := by
    have hnat :
        b₁ * 10 ^ (numDigits a₂ + numDigits a₃) * sphereY₁ a₁ b₁ b₂ b₃ +
          b₂ * 10 ^ numDigits a₃ * sphereY₂ a₂ b₁ b₂ b₃ +
          b₃ * sphereY₃ a₃ b₁ b₂ b₃ =
        concat3 b₁ b₂ b₃ * sphereH a₁ a₂ a₃ b₁ b₂ b₃ := by
      have e1 : b₁ * 10 ^ (numDigits a₂ + numDigits a₃) * sphereY₁ a₁ b₁ b₂ b₃ =
          qLcm b₁ b₂ b₃ * (a₁ * 10 ^ (numDigits a₂ + numDigits a₃)) := by
        calc b₁ * 10 ^ (numDigits a₂ + numDigits a₃) * sphereY₁ a₁ b₁ b₂ b₃
            = (sphereY₁ a₁ b₁ b₂ b₃ * b₁) * 10 ^ (numDigits a₂ + numDigits a₃) := by ring
          _ = qLcm b₁ b₂ b₃ * a₁ * 10 ^ (numDigits a₂ + numDigits a₃) := by rw [sphereY₁_mul_b₁]
          _ = qLcm b₁ b₂ b₃ * (a₁ * 10 ^ (numDigits a₂ + numDigits a₃)) := by ring
      have e2 : b₂ * 10 ^ numDigits a₃ * sphereY₂ a₂ b₁ b₂ b₃ =
          qLcm b₁ b₂ b₃ * (a₂ * 10 ^ numDigits a₃) := by
        calc b₂ * 10 ^ numDigits a₃ * sphereY₂ a₂ b₁ b₂ b₃
            = (sphereY₂ a₂ b₁ b₂ b₃ * b₂) * 10 ^ numDigits a₃ := by ring
          _ = qLcm b₁ b₂ b₃ * a₂ * 10 ^ numDigits a₃ := by rw [sphereY₂_mul_b₂]
          _ = qLcm b₁ b₂ b₃ * (a₂ * 10 ^ numDigits a₃) := by ring
      have e3 : b₃ * sphereY₃ a₃ b₁ b₂ b₃ = qLcm b₁ b₂ b₃ * a₃ := by
        rw [mul_comm, sphereY₃_mul_b₃]
      rw [e1, e2, e3, ← mul_add, ← mul_add, ← concat3_eq, h.word_eq, mul_comm]
    have hz : t₁ * y₁ + t₂ * y₂ + t₃ * y₃ = β * H := by
      simp only [t₁, t₂, t₃, y₁, y₂, y₃, β, H]; exact_mod_cast hnat
    linarith
  refine ⟨u, v, s, hs, ?_⟩
  have hid :
      u ^ 2 + v ^ 2 - deltaDec a₂ a₃ b₁ b₂ b₃ * s ^ 2 =
        -(β + t₃) ^ 2 * (H ^ 2 - y₁ ^ 2 - y₂ ^ 2 - y₃ ^ 2) +
          2 * (β + t₃) * s * (β * H - t₁ * y₁ - t₂ * y₂ - t₃ * y₃) := by
    simp only [u, v, s, deltaDec, t₁, t₂, t₃, β]
    ring
  rw [hsph, hlin] at hid
  linarith

theorem deltaDec_nonneg (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    0 ≤ deltaDec a₂ a₃ b₁ b₂ b₃ := by
  obtain ⟨u, v, s, hs, heq⟩ := h.exists_gaussian_norm_eq
  have hs2 : 0 < s ^ 2 := by nlinarith
  have hnn : 0 ≤ u ^ 2 + v ^ 2 := by positivity
  nlinarith

theorem even_factorization_deltaDec (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃)
    {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (hne : deltaDec a₂ a₃ b₁ b₂ b₃ ≠ 0) :
    Even ((deltaDec a₂ a₃ b₁ b₂ b₃).natAbs.factorization p) := by
  obtain ⟨u, v, s, hs, heq⟩ := h.exists_gaussian_norm_eq
  set d := (deltaDec a₂ a₃ b₁ b₂ b₃).natAbs
  have hd_eq : (d : ℤ) = deltaDec a₂ a₃ b₁ b₂ b₃ := Int.natAbs_of_nonneg h.deltaDec_nonneg
  have hdne : d ≠ 0 := by intro h0; apply hne; rw [← hd_eq, h0]; rfl
  have hsne : s.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (ne_of_gt hs)
  set m := d * s.natAbs ^ 2
  have hmne : m ≠ 0 := mul_ne_zero hdne (pow_ne_zero 2 hsne)
  have hmz : (m : ℤ) = u ^ 2 + v ^ 2 := by
    simp only [m]
    push_cast
    rw [hd_eq, sq_abs]
    exact heq.symm
  have heven := even_factorization_sq_add_sq hp hp4 hmne hmz
  have hfac : m.factorization p = d.factorization p + 2 * s.natAbs.factorization p := by
    simp only [m]
    rw [Nat.factorization_mul hdne (pow_ne_zero 2 hsne), Nat.factorization_pow]
    simp
  rw [hfac] at heven
  obtain ⟨k, hk⟩ := heven
  exact ⟨k - s.natAbs.factorization p, by omega⟩

/-! ### Theorem 4b: `(D9-general)` Mod-9 Obstruction & Same-Base / Power-of-10 Exclusion -/

private theorem ten_pow_mod_nine_nat (k : ℕ) : 10 ^ k % 9 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem ten_pow_mod_nine_int (k : ℕ) : ((10 ^ k : ℕ) : ℤ) ≡ 1 [ZMOD 9] := by
  change ((10 ^ k : ℕ) : ℤ) % ((9 : ℕ) : ℤ) = ((1 : ℕ) : ℤ) % ((9 : ℕ) : ℤ)
  rw [← Int.natCast_emod, ← Int.natCast_emod, ten_pow_mod_nine_nat]

theorem mod_nine_obstruction (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    let j := min (b₁.factorization 3) (min (b₂.factorization 3) (b₃.factorization 3))
    let c₁ := b₁ / 3 ^ j
    let c₂ := b₂ / 3 ^ j
    let c₃ := b₃ / 3 ^ j
    (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) % 9 ≠ 3 ∧ (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) % 9 ≠ 6 := by
  intro j c₁ c₂ c₃
  have h3p : Nat.Prime 3 := Nat.prime_three
  have hd1 : 3 ^ j ∣ b₁ :=
    (h3p.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.b₁_pos)).mpr (min_le_left _ _)
  have hd2 : 3 ^ j ∣ b₂ :=
    (h3p.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.b₂_pos)).mpr
      (le_trans (min_le_right _ _) (min_le_left _ _))
  have hd3 : 3 ^ j ∣ b₃ :=
    (h3p.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.b₃_pos)).mpr
      (le_trans (min_le_right _ _) (min_le_right _ _))
  have hb1eq : (b₁ : ℤ) = ((3 ^ j : ℕ) : ℤ) * (c₁ : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hd1).symm
  have hb2eq : (b₂ : ℤ) = ((3 ^ j : ℕ) : ℤ) * (c₂ : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hd2).symm
  have hb3eq : (b₃ : ℤ) = ((3 ^ j : ℕ) : ℤ) * (c₃ : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hd3).symm
  set D : ℤ :=
    ((c₁ * 10 ^ (numDigits a₂ + numDigits a₃) : ℕ) : ℤ) ^ 2 +
      ((c₂ * 10 ^ numDigits a₃ : ℕ) : ℤ) ^ 2 +
      (c₃ : ℤ) ^ 2 -
      ((c₁ * 10 ^ (numDigits b₂ + numDigits b₃) + c₂ * 10 ^ numDigits b₃ + c₃ : ℕ) : ℤ) ^ 2
  have hΔeq : deltaDec a₂ a₃ b₁ b₂ b₃ = ((3 ^ (2 * j) : ℕ) : ℤ) * D := by
    unfold deltaDec
    rw [concat3_eq]
    simp only [D]
    push_cast
    rw [hb1eq, hb2eq, hb3eq]
    push_cast
    have hpow : (3 : ℤ) ^ (2 * j) = ((3 : ℤ) ^ j) ^ 2 := by rw [mul_comm, pow_mul]
    rw [hpow]
    ring
  have hDnn : 0 ≤ D := by
    have hnn := h.deltaDec_nonneg
    rw [hΔeq] at hnn
    have hp : (0 : ℤ) < ((3 ^ (2 * j) : ℕ) : ℤ) := by positivity
    nlinarith
  have hDmod : D % 9 = (-2 * ((c₁ * c₂ + c₁ * c₃ + c₂ * c₃ : ℕ) : ℤ)) % 9 := by
    have hmod_eq :
        D ≡ ((c₁ : ℤ) ^ 2 + (c₂ : ℤ) ^ 2 + (c₃ : ℤ) ^ 2 -
              ((c₁ : ℤ) + (c₂ : ℤ) + (c₃ : ℤ)) ^ 2) [ZMOD 9] := by
      simp only [D]
      push_cast
      have p1 : ((10 ^ (numDigits a₂ + numDigits a₃) : ℕ) : ℤ) ≡ 1 [ZMOD 9] :=
        ten_pow_mod_nine_int _
      have p2 : ((10 ^ numDigits a₃ : ℕ) : ℤ) ≡ 1 [ZMOD 9] := ten_pow_mod_nine_int _
      have p3 : ((10 ^ (numDigits b₂ + numDigits b₃) : ℕ) : ℤ) ≡ 1 [ZMOD 9] :=
        ten_pow_mod_nine_int _
      have p4 : ((10 ^ numDigits b₃ : ℕ) : ℤ) ≡ 1 [ZMOD 9] := ten_pow_mod_nine_int _
      have m1 : (c₁ : ℤ) * ((10 ^ (numDigits a₂ + numDigits a₃) : ℕ) : ℤ) ≡ (c₁ : ℤ) [ZMOD 9] := by
        simpa using (Int.ModEq.refl (c₁ : ℤ)).mul p1
      have m2 : (c₂ : ℤ) * ((10 ^ numDigits a₃ : ℕ) : ℤ) ≡ (c₂ : ℤ) [ZMOD 9] := by
        simpa using (Int.ModEq.refl (c₂ : ℤ)).mul p2
      have m3 : (c₁ : ℤ) * ((10 ^ (numDigits b₂ + numDigits b₃) : ℕ) : ℤ) ≡ (c₁ : ℤ) [ZMOD 9] := by
        simpa using (Int.ModEq.refl (c₁ : ℤ)).mul p3
      have m4 : (c₂ : ℤ) * ((10 ^ numDigits b₃ : ℕ) : ℤ) ≡ (c₂ : ℤ) [ZMOD 9] := by
        simpa using (Int.ModEq.refl (c₂ : ℤ)).mul p4
      exact (((m1.pow 2).add (m2.pow 2)).add (Int.ModEq.refl _)).sub
        (((m3.add m4).add (Int.ModEq.refl _)).pow 2)
    have hring :
        (c₁ : ℤ) ^ 2 + (c₂ : ℤ) ^ 2 + (c₃ : ℤ) ^ 2 - ((c₁ : ℤ) + (c₂ : ℤ) + (c₃ : ℤ)) ^ 2 =
          -2 * ((c₁ * c₂ + c₁ * c₃ + c₂ * c₃ : ℕ) : ℤ) := by
      push_cast; ring
    rw [hring] at hmod_eq
    exact hmod_eq
  have elim : ∀ r : ℕ, (r = 3 ∨ r = 6) → (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) % 9 ≠ r := by
    intro r hr hrem
    have hDrem : D % 9 = 3 ∨ D % 9 = 6 := by
      have h1 : ((c₁ * c₂ + c₁ * c₃ + c₂ * c₃ : ℕ) : ℤ) % 9 = (r : ℤ) := by
        have := congrArg (fun n : ℕ => (n : ℤ)) hrem
        simpa [Int.natCast_emod] using this
      rw [hDmod, Int.mul_emod, h1]
      rcases hr with rfl | rfl <;> decide
    have hDne : D ≠ 0 := by omega
    have hΔne : deltaDec a₂ a₃ b₁ b₂ b₃ ≠ 0 := by
      rw [hΔeq]; exact mul_ne_zero (by positivity) hDne
    have hDabs : (D.natAbs : ℤ) = D := Int.natAbs_of_nonneg hDnn
    have hDabs_ne : D.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hDne
    have hDabs_mod : D.natAbs % 9 = 3 ∨ D.natAbs % 9 = 6 := by
      have : ((D.natAbs % 9 : ℕ) : ℤ) = D % 9 := by
        rw [Int.natCast_emod, hDabs]; rfl
      omega
    have hvD : D.natAbs.factorization 3 = 1 := by
      have hd3' : 3 ∣ D.natAbs := by omega
      have hnd9 : ¬ 3 ^ 2 ∣ D.natAbs := by omega
      have hge : 1 ≤ D.natAbs.factorization 3 :=
        (h3p.dvd_iff_one_le_factorization hDabs_ne).mp hd3'
      have hlt : ¬ 2 ≤ D.natAbs.factorization 3 := fun hle =>
        hnd9 ((h3p.pow_dvd_iff_le_factorization hDabs_ne).mpr hle)
      omega
    have hnatAbs : (deltaDec a₂ a₃ b₁ b₂ b₃).natAbs = 3 ^ (2 * j) * D.natAbs := by
      rw [hΔeq, Int.natAbs_mul, Int.natAbs_natCast]
    have hvΔ : (deltaDec a₂ a₃ b₁ b₂ b₃).natAbs.factorization 3 = 2 * j + 1 := by
      rw [hnatAbs, Nat.factorization_mul (pow_ne_zero _ (by decide)) hDabs_ne]
      simp [h3p, hvD]
    have heven := h.even_factorization_deltaDec h3p (by decide) hΔne
    rw [hvΔ] at heven
    obtain ⟨k, hk⟩ := heven
    omega
  exact ⟨elim 3 (Or.inl rfl), elim 6 (Or.inr rfl)⟩

private theorem mod_nine_fin_aux :
    ∀ r₁ r₂ r₃ : Fin 9,
      r₁.val % 3 = r₂.val % 3 → r₂.val % 3 = r₃.val % 3 → r₁.val % 3 ≠ 0 →
      (r₁.val * r₂.val + r₁.val * r₃.val + r₂.val * r₃.val) % 9 ≠ 3 →
      (r₁.val * r₂.val + r₁.val * r₃.val + r₂.val * r₃.val) % 9 ≠ 6 →
      (r₁.val ^ 2 + r₂.val ^ 2 + r₃.val ^ 2) % 9 = 0 ∧
      (r₁.val + r₂.val + r₃.val) % 9 = (6 * r₁.val) % 9 := by
  decide

/-- Theorem 4b Corollary 1 (C06 equal `v₃` and equal mod 3). -/
theorem mod_nine_equal_mod_three (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    let j := min (b₁.factorization 3) (min (b₂.factorization 3) (b₃.factorization 3))
    let c₁ := b₁ / 3 ^ j
    let c₂ := b₂ / 3 ^ j
    let c₃ := b₃ / 3 ^ j
    c₁ % 3 = c₂ % 3 → c₂ % 3 = c₃ % 3 → c₁ % 3 ≠ 0 →
      (c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2) % 9 = 0 ∧ (c₁ + c₂ + c₃) % 9 = (6 * c₁) % 9 := by
  intro j c₁ c₂ c₃ h12 h23 hne0
  have ⟨hn3, hn6⟩ := h.mod_nine_obstruction
  let r₁ : Fin 9 := ⟨c₁ % 9, Nat.mod_lt _ (by decide)⟩
  let r₂ : Fin 9 := ⟨c₂ % 9, Nat.mod_lt _ (by decide)⟩
  let r₃ : Fin 9 := ⟨c₃ % 9, Nat.mod_lt _ (by decide)⟩
  have hrem : (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) % 9 =
      (r₁.val * r₂.val + r₁.val * r₃.val + r₂.val * r₃.val) % 9 := by
    simp [r₁, r₂, r₃, Nat.add_mod, Nat.mul_mod]
  have hsq : (c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2) % 9 =
      (r₁.val ^ 2 + r₂.val ^ 2 + r₃.val ^ 2) % 9 := by
    simp [r₁, r₂, r₃, Nat.add_mod, Nat.pow_mod]
  have hsum : (c₁ + c₂ + c₃) % 9 = (r₁.val + r₂.val + r₃.val) % 9 := by
    simp [r₁, r₂, r₃, Nat.add_mod]
  have h6 : (6 * c₁) % 9 = (6 * r₁.val) % 9 := by simp [r₁, Nat.mul_mod]
  rw [hsq, hsum, h6]
  exact mod_nine_fin_aux r₁ r₂ r₃ (by simp only [r₁, r₂]; omega)
    (by simp only [r₂, r₃]; omega) (by simp only [r₁]; omega)
    (hrem ▸ hn3) (hrem ▸ hn6)

/-- Theorem 4b Corollary 2: No solution has `(b₁, b₂, b₃) = (b * 10^e₁, b * 10^e₂, b * 10^e₃)`. -/
theorem not_same_base_pow_ten (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) (b e₁ e₂ e₃ : ℕ) :
    ¬ (b₁ = b * 10 ^ e₁ ∧ b₂ = b * 10 ^ e₂ ∧ b₃ = b * 10 ^ e₃) := by
  rintro ⟨hb1, hb2, hb3⟩
  have hbne : b ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hb1; exact Nat.ne_of_gt h.b₁_pos hb1
  have h10_3 : ∀ e : ℕ, (10 ^ e).factorization 3 = 0 := fun e => by
    rw [Nat.factorization_pow]
    simp [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 10)]
  have hv1 : b₁.factorization 3 = b.factorization 3 := by
    rw [hb1, Nat.factorization_mul hbne (pow_ne_zero _ (by decide))]
    simp only [Finsupp.coe_add, Pi.add_apply, h10_3, add_zero]
  have hv2 : b₂.factorization 3 = b.factorization 3 := by
    rw [hb2, Nat.factorization_mul hbne (pow_ne_zero _ (by decide))]
    simp only [Finsupp.coe_add, Pi.add_apply, h10_3, add_zero]
  have hv3 : b₃.factorization 3 = b.factorization 3 := by
    rw [hb3, Nat.factorization_mul hbne (pow_ne_zero _ (by decide))]
    simp only [Finsupp.coe_add, Pi.add_apply, h10_3, add_zero]
  set j := b.factorization 3
  have hj : min (b₁.factorization 3) (min (b₂.factorization 3) (b₃.factorization 3)) = j := by
    rw [hv1, hv2, hv3]; simp [j]
  set c := b / 3 ^ j
  have hdvd : 3 ^ j ∣ b := Nat.ordProj_dvd b 3
  have hnd3 : ¬ 3 ∣ c := by
    intro h3c
    have hmul : 3 ^ (j + 1) ∣ b := by
      rw [pow_succ]
      rcases h3c with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      calc b = 3 ^ j * c := (Nat.mul_div_cancel' hdvd).symm
        _ = 3 ^ j * (3 * k) := by rw [hk]
        _ = 3 ^ j * 3 * k := by ring
    have := (Nat.prime_three.pow_dvd_iff_le_factorization hbne).mp hmul
    omega
  have hc_div : ∀ e : ℕ, (b * 10 ^ e) / 3 ^ j = c * 10 ^ e := fun e =>
    (Nat.div_mul_right_comm hdvd (10 ^ e)).symm
  have hc_mod9 : ∀ e : ℕ, (c * 10 ^ e) % 9 = c % 9 := fun e => by
    rw [Nat.mul_mod, ten_pow_mod_nine_nat, mul_one, Nat.mod_mod]
  have ⟨hn3, _⟩ := h.mod_nine_obstruction
  rw [hj] at hn3
  rw [hb1, hb2, hb3] at hn3
  simp only [hc_div] at hn3
  have hcalc : (c * 10 ^ e₁ * (c * 10 ^ e₂) + c * 10 ^ e₁ * (c * 10 ^ e₃) +
      c * 10 ^ e₂ * (c * 10 ^ e₃)) % 9 = (3 * (c % 9) ^ 2) % 9 := by
    have : (c * 10 ^ e₁ * (c * 10 ^ e₂) + c * 10 ^ e₁ * (c * 10 ^ e₃) +
        c * 10 ^ e₂ * (c * 10 ^ e₃)) % 9 =
        ((c * 10 ^ e₁) % 9 * ((c * 10 ^ e₂) % 9) +
         (c * 10 ^ e₁) % 9 * ((c * 10 ^ e₃) % 9) +
         (c * 10 ^ e₂) % 9 * ((c * 10 ^ e₃) % 9)) % 9 := by
      simp [Nat.add_mod, Nat.mul_mod]
    rw [this, hc_mod9, hc_mod9, hc_mod9]
    have hring : c % 9 * (c % 9) + c % 9 * (c % 9) + c % 9 * (c % 9) = 3 * (c % 9) ^ 2 := by ring
    rw [hring]
  rw [hcalc] at hn3
  have hm := Nat.mod_lt c (by decide : 0 < 9)
  have h3r : (c % 9) % 3 ≠ 0 := by omega
  generalize c % 9 = r at hm h3r hn3
  interval_cases r <;> simp_all

theorem not_all_denoms_eq (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    ¬ (b₁ = b₂ ∧ b₂ = b₃) := by
  rintro ⟨h12, h23⟩
  exact h.not_same_base_pow_ten b₁ 0 0 0 ⟨by simp, by simp [h12], by simp [h12, h23]⟩

/-! ### Theorem 5 (C07): Exclusion of `b₁ = b₂ = 1`, `b₃ ≤ 9` -/

private theorem sq_mod_two (n : ℕ) : n ^ 2 % 2 = n % 2 := by
  have hm := Nat.mod_lt n (by decide : 0 < 2)
  rw [Nat.pow_mod]
  generalize n % 2 = r at hm ⊢
  interval_cases r <;> decide

theorem not_b₁_one_b₂_one_b₃_le_nine (h : IsSolution a₁ a₂ a₃ b₁ b₂ b₃) :
    ¬ (b₁ = 1 ∧ b₂ = 1 ∧ b₃ ≤ 9) := by
  rintro ⟨rfl, rfl, hb3le⟩
  have hb3pos := h.b₃_pos
  have hm3 : numDigits b₃ = 1 := (numDigits_eq_iff (by decide : 1 ≤ 1)).mpr ⟨hb3pos, by omega⟩
  have hq : qLcm 1 1 b₃ = b₃ := by simp [qLcm]
  have hβ : concat3 1 1 b₃ = 110 + b₃ := by
    rw [concat3_eq, hm3, show numDigits 1 = 1 by decide]; ring
  have hw : b₃ * concat3 a₁ a₂ a₃ = sphereH a₁ a₂ a₃ 1 1 b₃ * (110 + b₃) := by
    have := h.word_eq; rwa [hq, hβ] at this
  have hsph : (b₃ * a₁) ^ 2 + (b₃ * a₂) ^ 2 + a₃ ^ 2 = sphereH a₁ a₂ a₃ 1 1 b₃ ^ 2 := by
    have := h.sphere_eq
    unfold sphereY₁ sphereY₂ sphereY₃ at this
    rw [hq, Nat.div_one, Nat.div_self hb3pos, one_mul] at this
    exact this
  have hcop3 : Nat.Coprime a₃ b₃ := h.coprime₃
  have ha3pos := h.a₃_pos
  have hαmod : concat3 a₁ a₂ a₃ % 10 = a₃ % 10 := by
    have hcon := concat3_modEq_last a₁ a₂ a₃
    have h10 : 10 ∣ 10 ^ numDigits a₃ := dvd_pow_self 10 (Nat.ne_of_gt (numDigits_pos ha3pos))
    exact hcon.of_dvd h10
  interval_cases b₃
  · exact h.not_all_denoms_eq ⟨rfl, rfl⟩
  · -- b₃ = 2: compare v₂ on 2 * α = H * 112
    have ha3odd : a₃ % 2 = 1 := by
      have : ¬ 2 ∣ a₃ := fun hd => Nat.prime_two.not_dvd_one (hcop3 ▸ Nat.dvd_gcd hd dvd_rfl)
      omega
    have hHodd : sphereH a₁ a₂ a₃ 1 1 2 % 2 = 1 := by
      have hm := congrArg (· % 2) hsph
      rw [Nat.add_mod, Nat.add_mod ((2 * a₁) ^ 2), sq_mod_two, sq_mod_two, sq_mod_two, sq_mod_two] at hm
      omega
    have hαodd : concat3 a₁ a₂ a₃ % 2 = 1 := by omega
    have h4 : (2 * concat3 a₁ a₂ a₃) % 4 = (sphereH a₁ a₂ a₃ 1 1 2 * (110 + 2)) % 4 :=
      congrArg (· % 4) hw
    omega
  · -- b₃ = 3: 3 ∣ 113 contradiction
    have h3a3 : ¬ 3 ∣ a₃ := fun hd => Nat.prime_three.not_dvd_one (hcop3 ▸ Nat.dvd_gcd hd dvd_rfl)
    have h3H : ¬ 3 ∣ sphereH a₁ a₂ a₃ 1 1 3 := by
      intro hd
      have h1 : 3 ∣ a₃ ^ 2 := by
        have hH2 : 3 ∣ sphereH a₁ a₂ a₃ 1 1 3 ^ 2 := dvd_trans hd (dvd_pow_self _ (by decide))
        rw [← hsph] at hH2
        have d12 : 3 ∣ (3 * a₁) ^ 2 + (3 * a₂) ^ 2 := by
          refine ⟨3 * (a₁ ^ 2 + a₂ ^ 2), ?_⟩; ring
        exact (Nat.dvd_add_right d12).mp hH2
      exact h3a3 (Nat.prime_three.dvd_of_dvd_pow h1)
    have h3rhs : 3 ∣ sphereH a₁ a₂ a₃ 1 1 3 * (110 + 3) := ⟨concat3 a₁ a₂ a₃, hw.symm⟩
    have := (Nat.prime_three.dvd_mul.mp h3rhs).resolve_left h3H
    omega
  · -- b₃ = 4: 4 * α = H * 114
    have ha3odd : a₃ % 2 = 1 := by
      have : ¬ 2 ∣ a₃ := fun hd =>
        Nat.prime_two.not_dvd_one (hcop3 ▸ Nat.dvd_gcd hd (by decide : 2 ∣ 4))
      omega
    have hHodd : sphereH a₁ a₂ a₃ 1 1 4 % 2 = 1 := by
      have hm := congrArg (· % 2) hsph
      rw [Nat.add_mod, Nat.add_mod ((4 * a₁) ^ 2), sq_mod_two, sq_mod_two, sq_mod_two, sq_mod_two] at hm
      omega
    have h4 := congrArg (· % 4) hw
    omega
  · -- b₃ = 5: 5 * α = H * 115 ⇒ α = 23 * H
    have hαeq : concat3 a₁ a₂ a₃ = 23 * sphereH a₁ a₂ a₃ 1 1 5 := by omega
    have h5a3 : ¬ 5 ∣ a₃ := fun hd =>
      (by decide : Nat.Prime 5).not_dvd_one (hcop3 ▸ Nat.dvd_gcd hd dvd_rfl)
    have hmodα : a₃ % 5 = (23 * sphereH a₁ a₂ a₃ 1 1 5) % 5 := by
      have h5 : concat3 a₁ a₂ a₃ % 5 = a₃ % 5 := by omega
      rw [← h5, hαeq]
    have hmodsq : (a₃ ^ 2) % 5 = (sphereH a₁ a₂ a₃ 1 1 5 ^ 2) % 5 := by
      have hm := congrArg (· % 5) hsph
      have h1 : ((5 * a₁) ^ 2 + (5 * a₂) ^ 2 + a₃ ^ 2) % 5 = a₃ ^ 2 % 5 := by
        have : (5 * a₁) ^ 2 + (5 * a₂) ^ 2 + a₃ ^ 2 = a₃ ^ 2 + 5 * (5 * a₁ ^ 2 + 5 * a₂ ^ 2) := by
          ring
        rw [this, Nat.add_mul_mod_self_left]
      rwa [h1] at hm
    have h5H := Nat.mod_lt (sphereH a₁ a₂ a₃ 1 1 5) (by decide : 0 < 5)
    have h5a := Nat.mod_lt a₃ (by decide : 0 < 5)
    have hsq1 : a₃ ^ 2 % 5 = (a₃ % 5) ^ 2 % 5 := by rw [Nat.pow_mod]
    have hsq2 : sphereH a₁ a₂ a₃ 1 1 5 ^ 2 % 5 = (sphereH a₁ a₂ a₃ 1 1 5 % 5) ^ 2 % 5 := by
      rw [Nat.pow_mod]
    have h23 : (23 * sphereH a₁ a₂ a₃ 1 1 5) % 5 = (3 * (sphereH a₁ a₂ a₃ 1 1 5 % 5)) % 5 := by
      rw [Nat.mul_mod]
    rw [h23] at hmodα
    rw [hsq1, hsq2] at hmodsq
    have hne0 : a₃ % 5 ≠ 0 := by omega
    generalize sphereH a₁ a₂ a₃ 1 1 5 % 5 = rH at h5H hmodα hmodsq
    generalize a₃ % 5 = ra at h5a hne0 hmodα hmodsq
    interval_cases rH <;> interval_cases ra <;> omega
  · -- b₃ = 6: 3 ∣ 116 contradiction
    have h3a3 : ¬ 3 ∣ a₃ := fun hd =>
      Nat.prime_three.not_dvd_one (hcop3 ▸ Nat.dvd_gcd hd (by decide : 3 ∣ 6))
    have h3H : ¬ 3 ∣ sphereH a₁ a₂ a₃ 1 1 6 := by
      intro hd
      have h1 : 3 ∣ a₃ ^ 2 := by
        have hH2 : 3 ∣ sphereH a₁ a₂ a₃ 1 1 6 ^ 2 := dvd_trans hd (dvd_pow_self _ (by decide))
        rw [← hsph] at hH2
        have d12 : 3 ∣ (6 * a₁) ^ 2 + (6 * a₂) ^ 2 := by
          refine ⟨12 * (a₁ ^ 2 + a₂ ^ 2), ?_⟩; ring
        exact (Nat.dvd_add_right d12).mp hH2
      exact h3a3 (Nat.prime_three.dvd_of_dvd_pow h1)
    have h3rhs : 3 ∣ sphereH a₁ a₂ a₃ 1 1 6 * (110 + 6) := by
      refine ⟨2 * concat3 a₁ a₂ a₃, ?_⟩; linarith
    have := (Nat.prime_three.dvd_mul.mp h3rhs).resolve_left h3H
    omega
  · -- b₃ = 7: 7 ∣ 117 contradiction
    have h7p : Nat.Prime 7 := by decide
    have h7a3 : ¬ 7 ∣ a₃ := fun hd => h7p.not_dvd_one (hcop3 ▸ Nat.dvd_gcd hd dvd_rfl)
    have h7H : ¬ 7 ∣ sphereH a₁ a₂ a₃ 1 1 7 := by
      intro hd
      have h1 : 7 ∣ a₃ ^ 2 := by
        have hH2 : 7 ∣ sphereH a₁ a₂ a₃ 1 1 7 ^ 2 := dvd_trans hd (dvd_pow_self _ (by decide))
        rw [← hsph] at hH2
        have d12 : 7 ∣ (7 * a₁) ^ 2 + (7 * a₂) ^ 2 := by
          refine ⟨7 * (a₁ ^ 2 + a₂ ^ 2), ?_⟩; ring
        exact (Nat.dvd_add_right d12).mp hH2
      exact h7a3 (h7p.dvd_of_dvd_pow h1)
    have h7rhs : 7 ∣ sphereH a₁ a₂ a₃ 1 1 7 * (110 + 7) := ⟨concat3 a₁ a₂ a₃, hw.symm⟩
    have := (h7p.dvd_mul.mp h7rhs).resolve_left h7H
    omega
  · -- b₃ = 8: 8 * α = H * 118
    have ha3odd : a₃ % 2 = 1 := by
      have : ¬ 2 ∣ a₃ := fun hd =>
        Nat.prime_two.not_dvd_one (hcop3 ▸ Nat.dvd_gcd hd (by decide : 2 ∣ 8))
      omega
    have hHodd : sphereH a₁ a₂ a₃ 1 1 8 % 2 = 1 := by
      have hm := congrArg (· % 2) hsph
      rw [Nat.add_mod, Nat.add_mod ((8 * a₁) ^ 2), sq_mod_two, sq_mod_two, sq_mod_two, sq_mod_two] at hm
      omega
    have h4 := congrArg (· % 4) hw
    omega
  · -- b₃ = 9: 3 ∣ 119 contradiction
    have h3a3 : ¬ 3 ∣ a₃ := fun hd =>
      Nat.prime_three.not_dvd_one (hcop3 ▸ Nat.dvd_gcd hd (by decide : 3 ∣ 9))
    have h3H : ¬ 3 ∣ sphereH a₁ a₂ a₃ 1 1 9 := by
      intro hd
      have h1 : 3 ∣ a₃ ^ 2 := by
        have hH2 : 3 ∣ sphereH a₁ a₂ a₃ 1 1 9 ^ 2 := dvd_trans hd (dvd_pow_self _ (by decide))
        rw [← hsph] at hH2
        have d12 : 3 ∣ (9 * a₁) ^ 2 + (9 * a₂) ^ 2 := by
          refine ⟨27 * (a₁ ^ 2 + a₂ ^ 2), ?_⟩; ring
        exact (Nat.dvd_add_right d12).mp hH2
      exact h3a3 (Nat.prime_three.dvd_of_dvd_pow h1)
    have h3rhs : 3 ∣ sphereH a₁ a₂ a₃ 1 1 9 * (110 + 9) := by
      refine ⟨3 * concat3 a₁ a₂ a₃, ?_⟩; linarith
    have := (Nat.prime_three.dvd_mul.mp h3rhs).resolve_left h3H
    omega

end IsSolution

end ConcatConjecture
