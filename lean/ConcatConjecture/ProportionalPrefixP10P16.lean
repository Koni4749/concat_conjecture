import ConcatConjecture.ProportionalPrefixP5P6

/-!
# Proportional Prefix (`a₁ = a₂, b₁ = b₂`, Case B): Theorems P10–P16

Formalizes the unconditional zero-computation theorems from
`docs/PROPORTIONAL_PREFIX.md` directly on top of
`ConcatConjecture.ProportionalPrefixP5P6`:

- **Stage 1**:
  1. **Theorem P10(1)** (`proportional_prefix_s3_upper_bound`):
     Symbolic elimination of the top boundary `s₃ = (e - 1) / 2` for ALL odd `e ≥ 3`,
     yielding `2 * s₃ + 3 ≤ e` (`0 ≤ s₃ ≤ (e - 3) / 2`) and `4 ≤ (e + 5) / 2 ≤ L₂`.
  2. **Theorem P10(3)** (`proportional_prefix_p10_5adic_and_m_identity`):
     Universal 5-adic divisibility `r₀ = E * k₀ - 5^(N - 1) = 5^e * r₁` with
     `v₅(r₀) = e`, `r₁ % 8 = 7`, `7 ≤ r₁`, `5^(N - 1) < b * k₀`,
     and the `e`-only 2-adic inverse identity `5^(e + 1) * m + 2^M₂ * q_B = 5 * E² + 1`
     with `2 * e < M₂ → v₂(5^(e + 1) * m - 1) = 2 * e`.
-/

namespace ConcatConjecture

/-! ### Shared arithmetic helper lemmas -/

private lemma pp10_pow5_even_mod8 {n : ℕ} (hn : Even n) : 5 ^ n % 8 = 1 := by
  rcases hn with ⟨r, rfl⟩
  rw [show r + r = 2 * r by omega, pow_mul]
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    norm_num

private lemma pp10_v2_pow10 (n : ℕ) : (10 ^ n).factorization 2 = n := by
  rw [show (10 : ℕ) = 2 * 5 by rfl, mul_pow,
    Nat.factorization_mul (by positivity) (by positivity),
    Finsupp.add_apply, Nat.prime_two.factorization_pow,
    (by decide : Nat.Prime 5).factorization_pow,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide), add_zero]

private lemma pp10_v5_pow10 (n : ℕ) : (10 ^ n).factorization 5 = n := by
  rw [show (10 : ℕ) = 2 * 5 by rfl, mul_pow,
    Nat.factorization_mul (by positivity) (by positivity),
    Finsupp.add_apply, Nat.prime_two.factorization_pow,
    (by decide : Nat.Prime 5).factorization_pow,
    Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_same, zero_add]

private lemma pp10_fact_sub_of_lt {p x y : ℕ} (hp : p.Prime) (hx : x ≠ 0) (hy : y ≠ 0)
    (hlt : x.factorization p < y.factorization p) (hyle : y ≤ x) :
    (x - y).factorization p = x.factorization p := by
  have hxy : x - y ≠ 0 := by
    intro h0
    have heq : x = y := by omega
    rw [heq] at hlt; omega
  set k := x.factorization p
  have hpk_x : p ^ k ∣ x := Nat.ordProj_dvd x p
  have hpk1_y : p ^ (k + 1) ∣ y := (hp.pow_dvd_iff_le_factorization hy).mpr (by omega)
  have hpk_y : p ^ k ∣ y := dvd_trans (pow_dvd_pow p (Nat.le_succ k)) hpk1_y
  have hpk_sub : p ^ k ∣ x - y := Nat.dvd_sub hpk_x hpk_y
  have hge : k ≤ (x - y).factorization p := (hp.pow_dvd_iff_le_factorization hxy).mp hpk_sub
  have hnot : ¬ p ^ (k + 1) ∣ x - y := by
    intro hd
    have hx_eq : x = (x - y) + y := (Nat.sub_add_cancel hyle).symm
    have hdx : p ^ (k + 1) ∣ x := hx_eq ▸ dvd_add hd hpk1_y
    have := (hp.pow_dvd_iff_le_factorization hx).mp hdx
    omega
  have hlt' : (x - y).factorization p < k + 1 := by
    by_contra hge'
    push Not at hge'
    exact hnot ((hp.pow_dvd_iff_le_factorization hxy).mpr hge')
  omega

/-! ### 1. Theorem P10(1): Symbolic Elimination of `s₃ = (e - 1) / 2` -/

/-- **Theorem P10(1) (Symbolic Elimination of the Top Boundary `s₃ = (e - 1) / 2`)**:
For every Base-10 coprime proportional-prefix solution `IsSolution a a a₃ b b b₃`,
the top boundary `s₃ = (e - 1) / 2` is impossible for ALL odd `e ≥ 3`.
Hence `2 * s₃ + 3 ≤ e` (`0 ≤ s₃ ≤ (e - 3) / 2`) and
`4 ≤ (e + 5) / 2 ≤ m₃ - s₃ - 2 + a.factorization 2`. -/
theorem proportional_prefix_s3_upper_bound {a a₃ b b₃ : ℕ} (h : IsSolution a a a₃ b b b₃) :
    let e := numDigits b
    let m₃ := numDigits b₃
    let n₃ := numDigits a₃
    let s₃ := n₃ - m₃
    let L₂ := m₃ - s₃ - 2 + a.factorization 2
    s₃ ≠ (e - 1) / 2 ∧ 2 * s₃ + 3 ≤ e ∧ s₃ ≤ (e - 3) / 2 ∧
    (e + 5) / 2 ≤ L₂ ∧ 4 ≤ L₂ := by
  set e := numDigits b
  set m₃ := numDigits b₃
  set n₃ := numDigits a₃
  set s₃ := n₃ - m₃
  set k := b₃ / b
  set v₅ := k.factorization 5
  set k₀ := k / (2 ^ (m₃ - 1) * 5 ^ v₅)
  set N := m₃ - v₅
  set E := 10 ^ e
  set M := 10 ^ m₃
  set R := 10 ^ s₃
  set L₂ := m₃ - s₃ - 2 + a.factorization 2
  have ⟨hb_dvd, _, _⟩ := proportional_prefix_b_dvd_b3 h
  have ⟨hd_eq, hm₃_le_n₃⟩ := proportional_prefix_d_eq_e_add_one_and_s3_nonneg h
  have ⟨_, hm₃_ge, hs3_lt, _, _, _, ⟨_, hv5_le, _⟩, _, _, _, _, _⟩ :=
    proportional_prefix_padic_and_odd_k_mod4 h
  have ⟨he_ge3, he_odd⟩ := proportional_prefix_odd_e_ge_three h
  have ⟨⟨hk_eq, _, _, hN_ge4, _, _, _, _, _, _⟩, _, ⟨_, hEk0_247, _, _, _, _⟩, _⟩ :=
    proportional_prefix_caseB_locks h
  change e + 3 ≤ m₃ at hm₃_ge
  change 2 * s₃ < e at hs3_lt
  change 3 * v₅ ≤ m₃ at hv5_le
  change 3 ≤ e at he_ge3
  change k = 2 ^ (m₃ - 1) * 5 ^ v₅ * k₀ at hk_eq
  change 247 * (E * k₀) < 250 * 5 ^ (N - 1) at hEk0_247
  -- Rule out s₃ = (e - 1) / 2 via Proof A (exact rational inequality)
  have hs3_ne : s₃ ≠ (e - 1) / 2 := by
    intro hs3_eq
    have he_2s3 : 2 * s₃ + 1 = e := by
      rcases he_odd with ⟨r, hr⟩
      omega
    have hR2_eq : 10 * R ^ 2 = E := by
      dsimp [R, E]
      rw [← pow_mul, mul_comm s₃ 2, ← pow_succ', he_2s3]
    have hb₃_eq : b * k = b₃ := Nat.mul_div_cancel' hb_dvd
    have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd h.b₃_pos hb_dvd) h.b₁_pos
    have hE_ge1000 : 1000 ≤ E :=
      le_trans (by decide : 1000 ≤ 10 ^ 3) (Nat.pow_le_pow_right (by decide) he_ge3)
    -- Digit bounds: E ≤ a, b ≤ E - 1, M ≤ 10 * b₃, a₃ < M * R
    have ha_lo : E ≤ a := by
      have := ten_pow_numDigits_sub_one_le h.a₁_pos
      rw [hd_eq] at this; exact this
    have hb_hi : b ≤ E - 1 := by
      have : b < E := lt_ten_pow_numDigits b; omega
    have hb₃_lo : M ≤ 10 * b₃ := by
      have h1 : 10 ^ (m₃ - 1) ≤ b₃ := ten_pow_numDigits_sub_one_le h.b₃_pos
      have h2 : 10 * 10 ^ (m₃ - 1) = M := by
        dsimp [M]; rw [← pow_succ']; congr 1; omega
      have := Nat.mul_le_mul_left 10 h1
      omega
    have ha₃_hi : a₃ < M * R := by
      have h1 := lt_ten_pow_numDigits a₃
      have h2 : 10 ^ n₃ = M * R := by
        dsimp [M, R]; rw [← pow_add]; congr 1; omega
      rw [h2] at h1; exact h1
    -- From 247 * E * k₀ < 250 * 5^(N - 1), deduce 247 * E * k < 25 * M
    have hk_upper : 247 * E * k < 25 * M := by
      have hpow_M : 25 * M = 2 ^ (m₃ - 1) * 5 ^ v₅ * (250 * 5 ^ (N - 1)) := by
        dsimp [M]
        rw [show (10 : ℕ) = 2 * 5 by decide, mul_pow]
        have h2m : 2 ^ m₃ = 2 ^ (m₃ - 1) * 2 := by rw [← pow_succ]; congr 1; omega
        have h5m : 5 ^ m₃ = 5 ^ v₅ * 5 ^ (N - 1) * 5 := by
          rw [← pow_add, ← pow_succ]; congr 1
          change m₃ = v₅ + (m₃ - v₅ - 1) + 1; omega
        rw [h2m, h5m]; ring
      have h1 : 247 * E * k = 2 ^ (m₃ - 1) * 5 ^ v₅ * (247 * (E * k₀)) := by
        rw [hk_eq]; ring
      rw [h1, hpow_M]
      exact Nat.mul_lt_mul_of_pos_left hEk0_247 (by positivity)
    -- Cast to ℚ and set up X/x and Y/x
    set A := concat3 a a a₃
    set B := concat3 b b b₃
    have hA_eq : A = a * (10 * E + 1) * M * R + a₃ := by
      dsimp [A]; rw [concat3_eq, hd_eq, pow_add]
      have hn3 : 10 ^ n₃ = M * R := by dsimp [M, R]; rw [← pow_add]; congr 1; omega
      have hpow : 10 ^ (e + 1) = 10 * E := by dsimp [E]; rw [pow_succ']
      change a * (10 ^ (e + 1) * 10 ^ n₃) + a * 10 ^ n₃ + a₃ = a * (10 * E + 1) * M * R + a₃
      rw [hn3, hpow]; ring
    have hB_eq : B = b * (E + 1) * M + b₃ := by
      dsimp [B]; rw [concat3_eq]; ring
    set x : ℚ := (a : ℚ) / (b : ℚ)
    set X : ℚ := (a₃ : ℚ) / (b₃ : ℚ)
    set Y : ℚ := (A : ℚ) / (B : ℚ)
    have hx_pos : (0 : ℚ) < x := div_pos (by exact_mod_cast h.a₁_pos) (by exact_mod_cast h.b₁_pos)
    have hX_pos : (0 : ℚ) < X := div_pos (by exact_mod_cast h.a₃_pos) (by exact_mod_cast h.b₃_pos)
    have hY_pos : (0 : ℚ) < Y := div_pos (by exact_mod_cast h.concat_a_pos) (by exact_mod_cast h.concat_b_pos)
    have hYsq : (Y / x) ^ 2 = 2 + (X / x) ^ 2 := by
      have h1 : Y ^ 2 = 2 * x ^ 2 + X ^ 2 := by have := h.eq_rat; linarith only [this]
      field_simp; linarith only [h1]
    have ha_q : (0 : ℚ) < a := by exact_mod_cast h.a₁_pos
    have hb_q : (0 : ℚ) < b := by exact_mod_cast h.b₁_pos
    have hk_q : (0 : ℚ) < k := by exact_mod_cast hk_pos
    have hE_q : (1000 : ℚ) ≤ E := by exact_mod_cast hE_ge1000
    have hM_q : (0 : ℚ) < M := by positivity
    have hR_q : (0 : ℚ) < R := by positivity
    have hB_q_pos : (0 : ℚ) < B := by exact_mod_cast h.concat_b_pos
    -- Upper bound on X/x: X/x < 10 * R * (E - 1) / E
    have hXx_lt : X / x < 10 * (R : ℚ) * ((E : ℚ) - 1) / (E : ℚ) := by
      have hXx_eq : X / x = (a₃ : ℚ) / ((k : ℚ) * (a : ℚ)) := by
        dsimp [X, x]; rw [← hb₃_eq]; push_cast; field_simp
      rw [hXx_eq, div_lt_div_iff₀ (mul_pos hk_q ha_q) (by linarith only [hE_q])]
      have h1 : (M : ℚ) ≤ 10 * ((E : ℚ) - 1) * (k : ℚ) := by
        have hnat : M ≤ 10 * (E - 1) * k := by
          calc M ≤ 10 * b₃ := hb₃_lo
            _ = 10 * (b * k) := by rw [hb₃_eq]
            _ = 10 * b * k := by ring
            _ ≤ 10 * (E - 1) * k := by gcongr
        have hq : (M : ℚ) ≤ ((10 * (E - 1) * k : ℕ) : ℚ) := by exact_mod_cast hnat
        have hsub : ((E - 1 : ℕ) : ℚ) = (E : ℚ) - 1 := Nat.cast_sub (by omega)
        push_cast at hq; rw [hsub] at hq; linarith only [hq]
      have ha_lo_q : (E : ℚ) ≤ a := by exact_mod_cast ha_lo
      have ha₃_hi_q : (a₃ : ℚ) < (M : ℚ) * (R : ℚ) := by exact_mod_cast ha₃_hi
      have h2 : (M : ℚ) * (R : ℚ) * (E : ℚ) ≤ 10 * (R : ℚ) * ((E : ℚ) - 1) * ((k : ℚ) * (a : ℚ)) := by
        have h3 : (M : ℚ) * (E : ℚ) ≤ 10 * ((E : ℚ) - 1) * ((k : ℚ) * (a : ℚ)) := by
          nlinarith only [h1, ha_lo_q, hk_q, hE_q]
        nlinarith only [h3, hR_q]
      nlinarith only [ha₃_hi_q, h2, hE_q]
    -- Lower bound on Y/x: R * (10 * E - 4) / (E + 1/2) < Y/x
    have hYx_gt : (R : ℚ) * (10 * (E : ℚ) - 4) / ((E : ℚ) + 1 / 2) < Y / x := by
      have hYx_eq : Y / x = (A : ℚ) * (b : ℚ) / ((B : ℚ) * (a : ℚ)) := by dsimp [Y, x]; field_simp
      rw [hYx_eq, div_lt_div_iff₀ (by linarith only [hE_q]) (mul_pos hB_q_pos ha_q)]
      have hA_gt : (a : ℚ) * (10 * (E : ℚ) + 1) * (M : ℚ) * (R : ℚ) < (A : ℚ) := by
        have hAq : (A : ℚ) = (a : ℚ) * (10 * (E : ℚ) + 1) * (M : ℚ) * (R : ℚ) + (a₃ : ℚ) := by
          exact_mod_cast hA_eq
        have ha₃_q : (0 : ℚ) < a₃ := by exact_mod_cast h.a₃_pos
        linarith only [hAq, ha₃_q]
      have hk_upper_q : 247 * (E : ℚ) * (k : ℚ) < 25 * (M : ℚ) := by exact_mod_cast hk_upper
      have hB_lt : (B : ℚ) < (b : ℚ) * (M : ℚ) * ((E : ℚ) + 1 + 25 / (247 * (E : ℚ))) := by
        have hBq : (B : ℚ) = (b : ℚ) * ((E : ℚ) + 1) * (M : ℚ) + (b : ℚ) * (k : ℚ) := by
          rw [← hb₃_eq] at hB_eq; exact_mod_cast hB_eq
        have hk_div : (k : ℚ) < (M : ℚ) * (25 / (247 * (E : ℚ))) := by
          rw [← mul_div_assoc, lt_div_iff₀ (by linarith only [hE_q])]
          linarith only [hk_upper_q]
        nlinarith only [hBq, hk_div, hb_q]
      have hcross : (10 * (E : ℚ) - 4) * ((E : ℚ) + 1 + 25 / (247 * (E : ℚ))) <
          (10 * (E : ℚ) + 1) * ((E : ℚ) + 1 / 2) := by
        have hEne : (E : ℚ) ≠ 0 := by linarith only [hE_q]
        have hpos : (0 : ℚ) < 247 * (E : ℚ) := by linarith only [hE_q]
        have hdiff : (10 * (E : ℚ) + 1) * ((E : ℚ) + 1 / 2) -
            (10 * (E : ℚ) - 4) * ((E : ℚ) + 1 + 25 / (247 * (E : ℚ))) =
            (1723 * (E : ℚ) + 200) / (494 * (E : ℚ)) := by
          field_simp; ring
        have hgt0 : (0 : ℚ) < (1723 * (E : ℚ) + 200) / (494 * (E : ℚ)) := by positivity
        linarith only [hdiff, hgt0]
      have h1 : (R : ℚ) * (10 * (E : ℚ) - 4) * ((B : ℚ) * (a : ℚ)) <
          (R : ℚ) * (10 * (E : ℚ) - 4) *
            (((b : ℚ) * (M : ℚ) * ((E : ℚ) + 1 + 25 / (247 * (E : ℚ)))) * (a : ℚ)) := by
        have hcoef : (0 : ℚ) < (R : ℚ) * (10 * (E : ℚ) - 4) := by nlinarith only [hR_q, hE_q]
        exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hB_lt ha_q) hcoef
      have h2 : (R : ℚ) * (10 * (E : ℚ) - 4) *
            (((b : ℚ) * (M : ℚ) * ((E : ℚ) + 1 + 25 / (247 * (E : ℚ)))) * (a : ℚ)) <
          ((a : ℚ) * (10 * (E : ℚ) + 1) * (M : ℚ) * (R : ℚ)) * (b : ℚ) * ((E : ℚ) + 1 / 2) := by
        have hpos : (0 : ℚ) < (a : ℚ) * (b : ℚ) * (M : ℚ) * (R : ℚ) := by positivity
        nlinarith only [hcross, hpos]
      have h3 : ((a : ℚ) * (10 * (E : ℚ) + 1) * (M : ℚ) * (R : ℚ)) * (b : ℚ) * ((E : ℚ) + 1 / 2) <
          (A : ℚ) * (b : ℚ) * ((E : ℚ) + 1 / 2) := by
        have hpos : (0 : ℚ) < (b : ℚ) * ((E : ℚ) + 1 / 2) := by nlinarith only [hb_q, hE_q]
        nlinarith only [hA_gt, hpos]
      linarith only [h1, h2, h3]
    -- Square both bounds and contradict (Y/x)^2 - (X/x)^2 = 2
    have hR2_q : (R : ℚ) ^ 2 = (E : ℚ) / 10 := by
      have hq : 10 * (R : ℚ) ^ 2 = (E : ℚ) := by exact_mod_cast hR2_eq
      linarith only [hq]
    have hsq_Y : ((R : ℚ) * (10 * (E : ℚ) - 4) / ((E : ℚ) + 1 / 2)) ^ 2 < (Y / x) ^ 2 := by
      have hpos : (0 : ℚ) < (R : ℚ) * (10 * (E : ℚ) - 4) / ((E : ℚ) + 1 / 2) := by
        apply div_pos <;> nlinarith only [hR_q, hE_q]
      nlinarith only [hYx_gt, hpos]
    have hsq_X : (X / x) ^ 2 < (10 * (R : ℚ) * ((E : ℚ) - 1) / (E : ℚ)) ^ 2 := by
      have hpos : (0 : ℚ) < X / x := div_pos hX_pos hx_pos
      nlinarith only [hXx_lt, hpos]
    have hgap : (0 : ℚ) < ((R : ℚ) * (10 * (E : ℚ) - 4) / ((E : ℚ) + 1 / 2)) ^ 2 -
        (10 * (R : ℚ) * ((E : ℚ) - 1) / (E : ℚ)) ^ 2 - 2 := by
      have hEne : (E : ℚ) ≠ 0 := by linarith only [hE_q]
      have hE12 : (E : ℚ) + 1 / 2 ≠ 0 := by linarith only [hE_q]
      have hid : ((R : ℚ) * (10 * (E : ℚ) - 4) / ((E : ℚ) + 1 / 2)) ^ 2 -
          (10 * (R : ℚ) * ((E : ℚ) - 1) / (E : ℚ)) ^ 2 - 2 =
          (284 * (E : ℚ) ^ 2 - 220 * (E : ℚ) - 100) / (10 * (E : ℚ) * (2 * (E : ℚ) + 1) ^ 2) := by
        have hstep : ((R : ℚ) * (10 * (E : ℚ) - 4) / ((E : ℚ) + 1 / 2)) ^ 2 =
            (R : ℚ) ^ 2 * (10 * (E : ℚ) - 4) ^ 2 / ((E : ℚ) + 1 / 2) ^ 2 := by
          rw [div_pow, mul_pow]
        have hstep2 : (10 * (R : ℚ) * ((E : ℚ) - 1) / (E : ℚ)) ^ 2 =
            100 * (R : ℚ) ^ 2 * ((E : ℚ) - 1) ^ 2 / (E : ℚ) ^ 2 := by
          rw [div_pow, mul_pow, mul_pow]; norm_num
        rw [hstep, hstep2, hR2_q]
        field_simp
        ring
      rw [hid]
      apply div_pos
      · nlinarith only [hE_q]
      · positivity
    linarith only [hYsq, hsq_Y, hsq_X, hgap]
  -- Deduce 2 * s₃ + 3 ≤ e and L₂ bounds
  have h2s3_le : 2 * s₃ + 3 ≤ e := by
    rcases he_odd with ⟨r, hr⟩
    omega
  have hs3_le : s₃ ≤ (e - 3) / 2 := by omega
  have hL2_ge : (e + 5) / 2 ≤ L₂ := by
    dsimp [L₂]; omega
  have hL2_ge4 : 4 ≤ L₂ := by omega
  exact ⟨hs3_ne, h2s3_le, hs3_le, hL2_ge, hL2_ge4⟩

/-! ### 2. Theorem P10(3): Universal 5-Adic Divisibility & `e`-Only 2-Adic Inverse Identity -/

/-- **Theorem P10(3) (Universal 5-Adic Divisibility & `m`-Identity)**:
For every Base-10 coprime proportional-prefix solution `IsSolution a a a₃ b b b₃`,
setting `r₀ := E * k₀ - 5^(N - 1)`, `r₁ := 2^e * k₀ - 5^(N - 1 - e)`, and `m := r₁ * t₀ - 2^e`:
1. `e + 2 ≤ N - 1`, `r₀ = 5^e * r₁`, `r₀.factorization 5 = e`, `r₁ % 8 = 7`, `7 ≤ r₁`;
2. `5^(N - 1) < b * k₀` (strict) and `(E - b) * k₀ < r₀`;
3. `0 < m`, `(E - b - 1) * 2^e < m`, and `5^(e + 1) * m + 2^M₂ * q_B = 5 * E² + 1`;
4. If `2 * e < M₂`, then `(5^(e + 1) * m - 1).factorization 2 = 2 * e` (exact). -/
theorem proportional_prefix_p10_5adic_and_m_identity {a a₃ b b₃ : ℕ} (h : IsSolution a a a₃ b b b₃) :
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
    let M₂ := m₃ + s₃ - 1 + a.factorization 2
    let q_B := (5 ^ N * t₀ + 1) / 2 ^ M₂
    let r₀ := E * k₀ - 5 ^ (N - 1)
    let r₁ := 2 ^ e * k₀ - 5 ^ (N - 1 - e)
    let m := r₁ * t₀ - 2 ^ e
    e + 2 ≤ N - 1 ∧
    r₀ = 5 ^ e * r₁ ∧
    r₀.factorization 5 = e ∧
    r₁ % 8 = 7 ∧
    7 ≤ r₁ ∧
    5 ^ (N - 1) < b * k₀ ∧
    (E - b) * k₀ < r₀ ∧
    0 < m ∧
    (E - b - 1) * 2 ^ e < m ∧
    5 ^ (e + 1) * m + 2 ^ M₂ * q_B = 5 * E ^ 2 + 1 ∧
    (2 * e < M₂ → (5 ^ (e + 1) * m - 1).factorization 2 = 2 * e) := by
  set e := numDigits b
  set m₃ := numDigits b₃
  set n₃ := numDigits a₃
  set s₃ := n₃ - m₃
  set k := b₃ / b
  set v₅ := k.factorization 5
  set k₀ := k / (2 ^ (m₃ - 1) * 5 ^ v₅)
  set E := 10 ^ e
  set t₀ := (E + 1) / k₀
  set N := m₃ - v₅
  set M₂ := m₃ + s₃ - 1 + a.factorization 2
  set q_B := (5 ^ N * t₀ + 1) / 2 ^ M₂
  set r₀ := E * k₀ - 5 ^ (N - 1)
  set r₁ := 2 ^ e * k₀ - 5 ^ (N - 1 - e)
  set m := r₁ * t₀ - 2 ^ e
  have ⟨hb_dvd, _, _⟩ := proportional_prefix_b_dvd_b3 h
  have ⟨_, hm₃_ge, _, _, _, _, ⟨_, hv5_le, _⟩, _, _, _, _, _⟩ :=
    proportional_prefix_padic_and_odd_k_mod4 h
  have ⟨he_ge3, he_odd⟩ := proportional_prefix_odd_e_ge_three h
  have ⟨⟨hk_eq, hk0_t0, hev_N, hN_ge4, _, hk0_mod8, ht0_mod8, _, hk0_ge7, ht0_ge7⟩,
    _, ⟨h5N_lo, hEk0_247, _, _, _, _⟩, ⟨_, _, _, hqB_odd, hqB_mul, _⟩⟩ :=
    proportional_prefix_caseB_locks h
  have ⟨_, hk0_cop10_raw, _, _, _, _, _⟩ := pp_5adic_valuation_and_unit_lock h
  have ⟨hv2_caseB, _⟩ := proportional_prefix_caseB_forced h
  change e + 3 ≤ m₃ at hm₃_ge
  change 3 * v₅ ≤ m₃ at hv5_le
  change 3 ≤ e at he_ge3
  change k = 2 ^ (m₃ - 1) * 5 ^ v₅ * k₀ at hk_eq
  change k₀ * t₀ = E + 1 at hk0_t0
  change Even N at hev_N
  change 4 ≤ N at hN_ge4
  change k₀ % 8 = 7 at hk0_mod8
  change t₀ % 8 = 7 at ht0_mod8
  change 7 ≤ k₀ at hk0_ge7
  change 7 ≤ t₀ at ht0_ge7
  change 5 ^ (N - 1) < E * k₀ at h5N_lo
  change 247 * (E * k₀) < 250 * 5 ^ (N - 1) at hEk0_247
  change Odd q_B at hqB_odd
  change 2 ^ M₂ * q_B = 5 ^ N * t₀ + 1 at hqB_mul
  have hk0_cop10 : Nat.Coprime k₀ 10 := by
    change Nat.Coprime (k / (2 ^ k.factorization 2 * 5 ^ v₅)) 10 at hk0_cop10_raw
    change k.factorization 2 = m₃ - 1 at hv2_caseB
    rw [hv2_caseB] at hk0_cop10_raw
    exact hk0_cop10_raw
  -- (1) e + 2 ≤ N - 1
  have hN_ge_e3 : e + 2 ≤ N - 1 := by
    have h2e : 8 ≤ 2 ^ e := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) he_ge3)
    have hE_eq : E = 2 ^ e * 5 ^ e := by dsimp [E]; rw [show (10 : ℕ) = 2 * 5 by decide, mul_pow]
    have hlo : 250 * 5 ^ (e + 2) < 247 * (E * k₀) := by
      have h1 : 56 * 5 ^ e ≤ E * k₀ := by
        rw [hE_eq]
        have h2 : 8 * 7 ≤ 2 ^ e * k₀ := Nat.mul_le_mul h2e hk0_ge7
        calc 56 * 5 ^ e = (8 * 7) * 5 ^ e := by norm_num
          _ ≤ (2 ^ e * k₀) * 5 ^ e := Nat.mul_le_mul_right (5 ^ e) h2
          _ = 2 ^ e * 5 ^ e * k₀ := by ring
      have hpow : 5 ^ (e + 2) = 25 * 5 ^ e := by rw [pow_add]; ring
      rw [hpow]
      nlinarith only [h1, show 0 < 5 ^ e by positivity]
    have hlt : 5 ^ (e + 2) < 5 ^ (N - 1) := by nlinarith only [hlo, hEk0_247]
    have hexp : e + 2 < N - 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 5)).mp hlt
    omega
  -- r₀ = 5^e * r₁
  have hE_fac : E = 5 ^ e * 2 ^ e := by dsimp [E]; rw [show (10 : ℕ) = 5 * 2 by decide, mul_pow]
  have h5N_split : 5 ^ (N - 1) = 5 ^ e * 5 ^ (N - 1 - e) := by
    rw [← pow_add]; congr 1; omega
  have hr0_eq : r₀ = 5 ^ e * r₁ := by
    dsimp [r₀, r₁]
    rw [hE_fac, mul_assoc, h5N_split, ← Nat.mul_sub_left_distrib]
  have hr1_pos : 0 < r₁ := by
    have hlt : 5 ^ e * 5 ^ (N - 1 - e) < 5 ^ e * (2 ^ e * k₀) := by
      rw [← h5N_split, ← mul_assoc, ← hE_fac]; exact h5N_lo
    have hlt' : 5 ^ (N - 1 - e) < 2 ^ e * k₀ := lt_of_mul_lt_mul_left hlt (Nat.zero_le _)
    dsimp [r₁]; omega
  -- v₅(r₀) = e
  have hp5 : Nat.Prime 5 := by decide
  have h5_not_r1 : ¬ 5 ∣ r₁ := by
    intro h5r1
    have h5_pow : 5 ∣ 5 ^ (N - 1 - e) := dvd_pow_self 5 (by omega)
    have h5_2k : 5 ∣ 2 ^ e * k₀ := by
      have heq : 2 ^ e * k₀ = r₁ + 5 ^ (N - 1 - e) := by
        dsimp [r₁]
        have hle : 5 ^ (N - 1 - e) ≤ 2 ^ e * k₀ := by
          have hlt : 5 ^ e * 5 ^ (N - 1 - e) < 5 ^ e * (2 ^ e * k₀) := by
            rw [← h5N_split, ← mul_assoc, ← hE_fac]; exact h5N_lo
          exact le_of_lt (lt_of_mul_lt_mul_left hlt (Nat.zero_le _))
        exact (Nat.sub_add_cancel hle).symm
      rw [heq]; exact dvd_add h5r1 h5_pow
    rcases hp5.dvd_mul.mp h5_2k with h52 | h5k0
    · have := hp5.dvd_of_dvd_pow h52; omega
    · have : 5 ∣ Nat.gcd k₀ 10 := Nat.dvd_gcd h5k0 (by decide)
      rw [hk0_cop10.gcd_eq_one] at this; omega
  have hv5_r0 : r₀.factorization 5 = e := by
    rw [hr0_eq, Nat.factorization_mul (by positivity) (Nat.ne_of_gt hr1_pos),
      Finsupp.add_apply, hp5.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h5_not_r1, add_zero]
  -- r₁ % 8 = 7 and 7 ≤ r₁
  have hr1_mod8 : r₁ % 8 = 7 := by
    have hev_diff : Even (N - 1 - e) := by
      rcases hev_N with ⟨a1, ha1⟩
      rcases he_odd with ⟨a2, ha2⟩
      exact ⟨a1 - a2 - 1, by omega⟩
    have h5mod8 : 5 ^ (N - 1 - e) % 8 = 1 := pp10_pow5_even_mod8 hev_diff
    have h8_dvd : 8 ∣ 2 ^ e := dvd_trans (by decide : 8 ∣ 2 ^ 3) (pow_dvd_pow 2 he_ge3)
    have h2k_mod8 : (2 ^ e * k₀) % 8 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h8_dvd k₀)
    have hadd : r₁ + 5 ^ (N - 1 - e) = 2 ^ e * k₀ := by
      dsimp [r₁]
      have hle : 5 ^ (N - 1 - e) ≤ 2 ^ e * k₀ := by
        have hlt : 5 ^ e * 5 ^ (N - 1 - e) < 5 ^ e * (2 ^ e * k₀) := by
          rw [← h5N_split, ← mul_assoc, ← hE_fac]; exact h5N_lo
        exact le_of_lt (lt_of_mul_lt_mul_left hlt (Nat.zero_le _))
      exact Nat.sub_add_cancel hle
    have hmod := congrArg (· % 8) hadd
    rw [Nat.add_mod, h5mod8, h2k_mod8] at hmod
    omega
  have hr1_ge7 : 7 ≤ r₁ := by omega
  -- (2) 5^(N - 1) < b * k₀ and (E - b) * k₀ < r₀
  have hbk0_gt : 5 ^ (N - 1) < b * k₀ := by
    have hb₃_eq : b * k = b₃ := Nat.mul_div_cancel' hb_dvd
    have hb₃_lo : 10 ^ (m₃ - 1) ≤ b * k := by
      rw [hb₃_eq]; exact ten_pow_numDigits_sub_one_le h.b₃_pos
    have hpow : 10 ^ (m₃ - 1) = 2 ^ (m₃ - 1) * 5 ^ v₅ * 5 ^ (N - 1) := by
      rw [show (10 : ℕ) = 2 * 5 by decide, mul_pow, mul_assoc, ← pow_add]
      congr 2; change m₃ - 1 = v₅ + (m₃ - v₅ - 1); omega
    have hle : 5 ^ (N - 1) ≤ b * k₀ := by
      have h1 : 2 ^ (m₃ - 1) * 5 ^ v₅ * 5 ^ (N - 1) ≤ 2 ^ (m₃ - 1) * 5 ^ v₅ * (b * k₀) := by
        calc 2 ^ (m₃ - 1) * 5 ^ v₅ * 5 ^ (N - 1) = 10 ^ (m₃ - 1) := hpow.symm
          _ ≤ b * k := hb₃_lo
          _ = 2 ^ (m₃ - 1) * 5 ^ v₅ * (b * k₀) := by rw [hk_eq]; ring
      exact le_of_mul_le_mul_left h1 (by positivity)
    by_contra hnot
    have heq : b * k₀ = 5 ^ (N - 1) := by omega
    have hk0_dvd5 : k₀ ∣ 5 ^ (N - 1) := ⟨b, by rw [mul_comm]; exact heq.symm⟩
    have hcop5 : Nat.Coprime k₀ 5 := hk0_cop10.coprime_dvd_right (by decide : 5 ∣ 10)
    have hcop5p : Nat.Coprime k₀ (5 ^ (N - 1)) := hcop5.pow_right (N - 1)
    have hk0_1 : k₀ = 1 := Nat.eq_one_of_dvd_one (hcop5p.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl k₀) hk0_dvd5)
    omega
  have hb_lt_E : b < E := lt_ten_pow_numDigits b
  have hr0_gt : (E - b) * k₀ < r₀ := by
    have hsub : (E - b) * k₀ + b * k₀ = E * k₀ := by
      rw [← add_mul, Nat.sub_add_cancel (le_of_lt hb_lt_E)]
    dsimp [r₀]; omega
  -- (3) m > 0, (E - b - 1) * 2^e < m, and 5^(e + 1) * m + 2^M₂ * q_B = 5 * E^2 + 1
  have hr0t0_gt : (E - b - 1) * E + E < r₀ * t₀ := by
    have h1 : ((E - b) * k₀ + 1) * t₀ ≤ r₀ * t₀ := Nat.mul_le_mul_right t₀ hr0_gt
    have h2 : ((E - b) * k₀ + 1) * t₀ = (E - b) * (E + 1) + t₀ := by
      rw [add_mul, mul_assoc, hk0_t0, one_mul]
    have h3 : (E - b) * (E + 1) = (E - b - 1) * E + E + (E - b) := by
      set d := E - b - 1
      have hsplit : E - b = d + 1 := by omega
      rw [hsplit]; ring
    omega
  have hm_gt : (E - b - 1) * 2 ^ e < m := by
    have hmul : 5 ^ e * ((E - b - 1) * 2 ^ e + 2 ^ e) < 5 ^ e * (r₁ * t₀) := by
      calc 5 ^ e * ((E - b - 1) * 2 ^ e + 2 ^ e)
          = (E - b - 1) * (5 ^ e * 2 ^ e) + 5 ^ e * 2 ^ e := by ring
        _ = (E - b - 1) * E + E := by rw [← hE_fac]
        _ < r₀ * t₀ := hr0t0_gt
        _ = 5 ^ e * (r₁ * t₀) := by rw [hr0_eq, mul_assoc]
    have hlt : (E - b - 1) * 2 ^ e + 2 ^ e < r₁ * t₀ := lt_of_mul_lt_mul_left hmul (Nat.zero_le _)
    dsimp [m]; omega
  have hm_pos : 0 < m := by omega
  have hm_id : 5 ^ (e + 1) * m + 2 ^ M₂ * q_B = 5 * E ^ 2 + 1 := by
    have h2e_le : 2 ^ e ≤ r₁ * t₀ := by
      have hmul : 5 ^ e * 2 ^ e < 5 ^ e * (r₁ * t₀) := by
        calc 5 ^ e * 2 ^ e = E := hE_fac.symm
          _ ≤ (E - b - 1) * E + E := Nat.le_add_left E _
          _ < r₀ * t₀ := hr0t0_gt
          _ = 5 ^ e * (r₁ * t₀) := by rw [hr0_eq, mul_assoc]
      exact le_of_lt (lt_of_mul_lt_mul_left hmul (Nat.zero_le _))
    have h5N_eq : 5 * 5 ^ (N - 1) = 5 ^ N := by
      rw [← pow_succ']; congr 1; omega
    have hZ : ((5 ^ (e + 1) * m + 2 ^ M₂ * q_B : ℕ) : ℤ) = ((5 * E ^ 2 + 1 : ℕ) : ℤ) := by
      have h1 : (5 ^ (e + 1) * m : ℤ) = 5 * ((r₀ : ℤ) * t₀ - E) := by
        have hsub : ((m : ℕ) : ℤ) = (r₁ : ℤ) * t₀ - 2 ^ e := by
          dsimp [m]; exact_mod_cast Int.ofNat_sub h2e_le
        have hr0Z : (r₀ : ℤ) = 5 ^ e * r₁ := by exact_mod_cast hr0_eq
        have hEZ : (E : ℤ) = 5 ^ e * 2 ^ e := by exact_mod_cast hE_fac
        rw [hsub, pow_succ', hr0Z, hEZ]; ring
      have hr0_defZ : (r₀ : ℤ) = (E : ℤ) * k₀ - 5 ^ (N - 1) := by
        dsimp [r₀]; exact_mod_cast Int.ofNat_sub (le_of_lt h5N_lo)
      have hk0t0Z : (k₀ : ℤ) * t₀ = (E : ℤ) + 1 := by exact_mod_cast hk0_t0
      have h5NZ : (5 : ℤ) * 5 ^ (N - 1) = 5 ^ N := by exact_mod_cast h5N_eq
      have hqBZ : (2 : ℤ) ^ M₂ * q_B = 5 ^ N * t₀ + 1 := by exact_mod_cast hqB_mul
      push_cast
      rw [h1, hr0_defZ, hqBZ]
      calc 5 * (((E : ℤ) * k₀ - 5 ^ (N - 1)) * t₀ - E) + (5 ^ N * t₀ + 1)
          = 5 * ((E : ℤ) * ((k₀ : ℤ) * t₀) - E) - ((5 : ℤ) * 5 ^ (N - 1)) * t₀ + 5 ^ N * t₀ + 1 := by ring
        _ = 5 * ((E : ℤ) * ((E : ℤ) + 1) - E) - 5 ^ N * t₀ + 5 ^ N * t₀ + 1 := by rw [hk0t0Z, h5NZ]
        _ = 5 * (E : ℤ) ^ 2 + 1 := by ring
    exact_mod_cast hZ
  -- (4) If 2 * e < M₂, then v₂(5^(e + 1) * m - 1) = 2 * e
  have hv2_m : 2 * e < M₂ → (5 ^ (e + 1) * m - 1).factorization 2 = 2 * e := by
    intro hM2_gt
    have hsub_eq : 5 ^ (e + 1) * m - 1 = 5 * E ^ 2 - 2 ^ M₂ * q_B := by omega
    have hle : 2 ^ M₂ * q_B ≤ 5 * E ^ 2 := by
      have : 1 ≤ 5 ^ (e + 1) * m := Nat.mul_pos (by positivity) hm_pos
      omega
    have hv2_5E2 : (5 * E ^ 2).factorization 2 = 2 * e := by
      rw [Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 5), zero_add,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, pp10_v2_pow10 e]
    have hqB_pos : 0 < q_B := by
      rcases hqB_odd with ⟨r, hr⟩; omega
    have h2_not_qB : ¬ 2 ∣ q_B := by
      rcases hqB_odd with ⟨r, hr⟩; omega
    have hv2_2M2qB : (2 ^ M₂ * q_B).factorization 2 = M₂ := by
      rw [Nat.factorization_mul (by positivity) (Nat.ne_of_gt hqB_pos), Finsupp.add_apply,
        Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd h2_not_qB, add_zero]
    rw [hsub_eq, pp10_fact_sub_of_lt Nat.prime_two (by positivity) (by positivity) (by omega) hle,
      hv2_5E2]
  exact ⟨hN_ge_e3, hr0_eq, hv5_r0, hr1_mod8, hr1_ge7, hbk0_gt, hr0_gt, hm_pos, hm_gt, hm_id, hv2_m⟩

/-! ### 3. Theorem P11: Universal Quadratic Reciprocity Law & Global Sealing -/

private lemma pp11_pow10_mod3 (e : ℕ) : (10 ^ e + 1) % 3 = 2 := by
  have h10 : ∀ n : ℕ, 10 ^ n % 3 = 1 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
  rw [Nat.add_mod, h10 e]

private lemma pp11_coprime_E1_10E1 (e : ℕ) :
    Nat.Coprime (10 ^ e + 1) (10 * 10 ^ e + 1) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set d := Nat.gcd (10 ^ e + 1) (10 * 10 ^ e + 1)
  have hd1 : d ∣ 10 ^ e + 1 := Nat.gcd_dvd_left _ _
  have hd2 : d ∣ 10 * 10 ^ e + 1 := Nat.gcd_dvd_right _ _
  have hd9 : d ∣ 9 := by
    have hsub : 10 * (10 ^ e + 1) - (10 * 10 ^ e + 1) = 9 := by omega
    rw [← hsub]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right hd1 10) hd2
  have hnot3 : ¬ 3 ∣ 10 ^ e + 1 := by
    have := pp11_pow10_mod3 e; omega
  have hle : d ≤ 9 := Nat.le_of_dvd (by decide) hd9
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (by positivity)
  interval_cases d <;> first
    | rfl
    | exact absurd hd9 (by decide)
    | exact absurd (dvd_trans (by decide : 3 ∣ 3) hd1) hnot3
    | exact absurd (dvd_trans (by decide : 3 ∣ 9) hd1) hnot3

private lemma pp11_odd_sq_mod8 {n : ℕ} (hn : Odd n) : n ^ 2 % 8 = 1 := by
  have hlt : n % 8 < 8 := Nat.mod_lt n (by decide)
  have hodd : n % 2 = 1 := Nat.odd_iff.mp hn
  rw [Nat.pow_mod]
  interval_cases h8 : n % 8 <;> omega

private lemma pp11_pow5_mod8 (n : ℕ) :
    (Even n → 5 ^ n % 8 = 1) ∧ (Odd n → 5 ^ n % 8 = 5) := by
  constructor
  · exact pp10_pow5_even_mod8
  · intro ⟨r, hr⟩
    rw [hr, pow_succ, Nat.mul_mod, pp10_pow5_even_mod8 ⟨r, by omega⟩]

private lemma pp11_jacobi_modEq {a b : ℤ} {n : ℕ} (h : (n : ℤ) ∣ a - b) :
    jacobiSym a n = jacobiSym b n := by
  rw [jacobiSym.mod_left a n, jacobiSym.mod_left b n]
  congr 1
  rcases h with ⟨q, hq⟩
  have ha : a = b + (n : ℤ) * q := by linarith
  rw [ha, Int.add_mul_emod_self_left]

private lemma pp11_jacobi_sq_eq_one {k d : ℕ} (hd : Odd d) (hcop : Nat.Coprime k d) :
    jacobiSym (k : ℤ) d * jacobiSym (k : ℤ) d = 1 := by
  have hgen : ∀ n : ℕ, Odd n → Nat.Coprime k n → jacobiSym (k : ℤ) n * jacobiSym (k : ℤ) n = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn_odd hcop_n
      by_cases h1 : n = 1
      · subst h1; simp
      · have hn_pos : 0 < n := by rcases hn_odd with ⟨r, hr⟩; omega
        obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
        rcases hpn with ⟨m, rfl⟩
        have hm_pos : 0 < m := by
          by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; rw [h0, mul_zero] at hn_pos; omega
        have hm_lt : m < p * m := lt_mul_of_one_lt_left hm_pos hp.one_lt
        have hm_odd : Odd m := (Nat.odd_mul.mp hn_odd).2
        have hcop_p : Nat.Coprime k p := hcop_n.coprime_dvd_right (dvd_mul_right p m)
        have hcop_m : Nat.Coprime k m := hcop_n.coprime_dvd_right (dvd_mul_left m p)
        have hp_sq : jacobiSym (k : ℤ) p * jacobiSym (k : ℤ) p = 1 := by
          have : Fact p.Prime := ⟨hp⟩
          rw [← jacobiSym.legendreSym.to_jacobiSym]
          have hne0 : (((k : ℤ) : ℤ) : ZMod p) ≠ 0 := by
            intro h0
            have hk_z : ((k : ℕ) : ZMod p) = 0 := by simpa using h0
            have hpdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp hk_z
            have : p ∣ Nat.gcd k p := Nat.dvd_gcd hpdvd (dvd_refl p)
            rw [hcop_p.gcd_eq_one] at this
            have hle := Nat.le_of_dvd Nat.one_pos this
            have := hp.one_lt; omega
          by_cases hsq : IsSquare (((k : ℤ) : ℤ) : ZMod p)
          · rw [(legendreSym.eq_one_iff p hne0).mpr hsq]; norm_num
          · rw [(legendreSym.eq_neg_one_iff p).mpr hsq]; norm_num
        have : NeZero p := ⟨hp.ne_zero⟩
        have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
        rw [jacobiSym.mul_right]
        have hm_sq := ih m hm_lt hm_odd hcop_m
        calc (jacobiSym (k : ℤ) p * jacobiSym (k : ℤ) m) *
              (jacobiSym (k : ℤ) p * jacobiSym (k : ℤ) m)
            = (jacobiSym (k : ℤ) p * jacobiSym (k : ℤ) p) *
              (jacobiSym (k : ℤ) m * jacobiSym (k : ℤ) m) := by ring
          _ = 1 * 1 := by rw [hp_sq, hm_sq]
          _ = 1 := one_mul 1
  exact hgen d hd hcop

private lemma pp11_jacobi_mul_sq {a : ℤ} {k d : ℕ} (hd : Odd d) (hcop : Nat.Coprime k d) :
    jacobiSym (a * (k : ℤ) ^ 2) d = jacobiSym a d := by
  rw [jacobiSym.mul_left, sq, jacobiSym.mul_left, pp11_jacobi_sq_eq_one hd hcop, mul_one]


private lemma pp11_jacobi_neg_t0_and_recip {N M₂ t₀ q_B d : ℕ}
    (hev_N : Even N) (hN_pos : 0 < N) (hqB_odd : Odd q_B)
    (hqB_mul : 2 ^ M₂ * q_B = 5 ^ N * t₀ + 1) (ht0_mod4 : t₀ % 4 = 3)
    (hd_pos : 0 < d) (hd_dvd : d ∣ q_B) :
    jacobiSym (-(t₀ : ℤ)) d = 1 ∧ jacobiSym (d : ℤ) t₀ = 1 := by
  have hj1 : jacobiSym (-(t₀ : ℤ)) d = 1 := by
    have hgen : ∀ n : ℕ, 0 < n → n ∣ q_B → jacobiSym (-(t₀ : ℤ)) n = 1 := by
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
          have hm_lt : m < p * m := lt_mul_of_one_lt_left hm_pos hp.one_lt
          have hpd : p ∣ q_B := dvd_trans (dvd_mul_right p m) hd
          have hmd : m ∣ q_B := dvd_trans (dvd_mul_left m p) hd
          have hp_ne5_ok : p ≠ 5 := by
            intro h5; subst h5
            have h5N : 5 ∣ 5 ^ N := dvd_pow_self 5 (by omega)
            have h5_sum : 5 ∣ 5 ^ N * t₀ + 1 := by
              rw [← hqB_mul]; exact dvd_mul_of_dvd_right hpd _
            have h5t : 5 ∣ 5 ^ N * t₀ := dvd_mul_of_dvd_left h5N t₀
            rcases h5_sum with ⟨s, hs⟩; rcases h5t with ⟨u, hu⟩; omega
          have hjp : jacobiSym (-(t₀ : ℤ)) p = 1 := by
            -- Reuse prime lemma (N > 0 guarantees p ≠ 5)
            have : N ≠ 0 := by omega
            -- inline call
            have hp_ne2 : p ≠ 2 := by
              intro h2; subst h2
              rcases hqB_odd with ⟨r, hr⟩; rcases hpd with ⟨s, hs⟩; omega
            have hp_dvd_sum : p ∣ 5 ^ N * t₀ + 1 := by
              rw [← hqB_mul]; exact dvd_mul_of_dvd_right hpd _
            have : Fact p.Prime := ⟨hp⟩
            rw [← jacobiSym.legendreSym.to_jacobiSym]
            rcases hev_N with ⟨r, hr⟩
            have h5_ne0 : ((5 : ZMod p) ^ r) ≠ 0 := by
              apply pow_ne_zero
              intro h0
              have h5z : ((5 : ℕ) : ZMod p) = 0 := by simpa using h0
              have hp5 : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp h5z
              have hle := Nat.le_of_dvd (by decide) hp5
              have hge2 := hp.two_le
              interval_cases p <;> first | exact hp_ne5_ok rfl | exact absurd hp (by decide) | exact absurd hp5 (by decide)
            have hmod0 : ((5 ^ N * t₀ + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd_sum
            push_cast at hmod0
            have h5N_eq : (5 : ZMod p) ^ N = ((5 : ZMod p) ^ r) ^ 2 := by
              rw [hr, ← pow_mul, show r * 2 = r + r by omega]
            have hsq : (((-(t₀ : ℤ)) : ℤ) : ZMod p) = (((5 : ZMod p) ^ r)⁻¹) ^ 2 := by
              have h1 : ((5 : ZMod p) ^ r) ^ 2 * (t₀ : ZMod p) = -1 := by
                rw [← h5N_eq]; exact eq_neg_of_add_eq_zero_left hmod0
              have h2 : (((5 : ZMod p) ^ r)⁻¹) ^ 2 * (((5 : ZMod p) ^ r) ^ 2 * (t₀ : ZMod p)) =
                  (((5 : ZMod p) ^ r)⁻¹) ^ 2 * (-1) := congrArg _ h1
              have hinv : (((5 : ZMod p) ^ r)⁻¹) ^ 2 * ((5 : ZMod p) ^ r) ^ 2 = 1 := by
                rw [← mul_pow, inv_mul_cancel₀ h5_ne0, one_pow]
              rw [← mul_assoc, hinv, one_mul] at h2
              have h3 : -(t₀ : ZMod p) = (((5 : ZMod p) ^ r)⁻¹) ^ 2 := by
                calc -(t₀ : ZMod p) = -((((5 : ZMod p) ^ r)⁻¹) ^ 2 * (-1)) := by rw [h2]
                  _ = (((5 : ZMod p) ^ r)⁻¹) ^ 2 := by ring
              simpa using h3
            have hne0 : (((-(t₀ : ℤ)) : ℤ) : ZMod p) ≠ 0 := by
              rw [hsq]; exact pow_ne_zero 2 (inv_ne_zero h5_ne0)
            rw [legendreSym.eq_one_iff p hne0]
            exact ⟨((5 : ZMod p) ^ r)⁻¹, by rw [hsq, sq]⟩
          have : NeZero p := ⟨hp.ne_zero⟩
          have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
          rw [jacobiSym.mul_right, hjp, ih m hm_lt hm_pos hmd, mul_one]
    exact hgen d hd_pos hd_dvd
  have hd_odd : Odd d := by
    rcases hd_dvd with ⟨u, hu⟩
    exact (Nat.odd_mul.mp (hu ▸ hqB_odd)).1
  have ht0_odd : Odd t₀ := Nat.odd_iff.mpr (by omega)
  have hj2 : jacobiSym (d : ℤ) t₀ = 1 := by
    have hneg_mul : jacobiSym (-(t₀ : ℤ)) d = jacobiSym (-1 : ℤ) d * jacobiSym (t₀ : ℤ) d := by
      rw [show (-(t₀ : ℤ)) = (-1 : ℤ) * (t₀ : ℤ) by ring, jacobiSym.mul_left]
    have hd_mod4 : d % 4 = 1 ∨ d % 4 = 3 := by
      rcases hd_odd with ⟨r, hr⟩; omega
    rcases hd_mod4 with h1 | h3
    · have hrec := jacobiSym.quadratic_reciprocity_one_mod_four h1 ht0_odd
      have hneg1 : jacobiSym (-1 : ℤ) d = 1 := by
        rw [jacobiSym.at_neg_one hd_odd, ZMod.χ₄_nat_mod_four, h1]; decide
      rw [hneg_mul, hneg1, one_mul] at hj1
      rw [hrec, hj1]
    · have hrec := jacobiSym.quadratic_reciprocity_three_mod_four h3 ht0_mod4
      have hneg1 : jacobiSym (-1 : ℤ) d = -1 := by
        rw [jacobiSym.at_neg_one hd_odd, ZMod.χ₄_nat_mod_four, h3]; decide
      rw [hneg_mul, hneg1] at hj1
      linarith
  exact ⟨hj1, hj2⟩

private lemma pp11_jacobi_qB_of_dvd_t0 {N M₂ t₀ q_B d : ℕ}
    (hqB_mul : 2 ^ M₂ * q_B = 5 ^ N * t₀ + 1) (hd_dvd : d ∣ t₀) (hd_odd : Odd d) :
    jacobiSym (q_B : ℤ) d = jacobiSym 2 d ^ M₂ := by
  have hmod : (d : ℤ) ∣ ((2 ^ M₂ * q_B : ℕ) : ℤ) - 1 := by
    rcases hd_dvd with ⟨r, hr⟩
    refine ⟨(5 ^ N * r : ℕ), ?_⟩
    have hZ : ((2 ^ M₂ * q_B : ℕ) : ℤ) = (5 ^ N : ℤ) * t₀ + 1 := by exact_mod_cast hqB_mul
    have hrZ : (t₀ : ℤ) = (d : ℤ) * r := by exact_mod_cast hr
    rw [hZ, hrZ]; push_cast; ring
  have hj : jacobiSym ((2 ^ M₂ * q_B : ℕ) : ℤ) d = 1 := by
    rw [pp11_jacobi_modEq hmod]; simp
  have hsplit : jacobiSym ((2 ^ M₂ * q_B : ℕ) : ℤ) d =
      jacobiSym 2 d ^ M₂ * jacobiSym (q_B : ℤ) d := by
    push_cast
    rw [jacobiSym.mul_left, jacobiSym.pow_left]
  rw [hsplit] at hj
  have h2sq : jacobiSym 2 d * jacobiSym 2 d = 1 :=
    pp11_jacobi_sq_eq_one hd_odd (Nat.coprime_two_left.mpr hd_odd)
  have hpow_sq : jacobiSym 2 d ^ M₂ * jacobiSym 2 d ^ M₂ = 1 := by
    rw [← mul_pow, h2sq, one_pow]
  calc jacobiSym (q_B : ℤ) d = 1 * jacobiSym (q_B : ℤ) d := (one_mul _).symm
    _ = (jacobiSym 2 d ^ M₂ * jacobiSym 2 d ^ M₂) * jacobiSym (q_B : ℤ) d := by rw [hpow_sq]
    _ = jacobiSym 2 d ^ M₂ * (jacobiSym 2 d ^ M₂ * jacobiSym (q_B : ℤ) d) := by ring
    _ = jacobiSym 2 d ^ M₂ * 1 := by rw [hj]
    _ = jacobiSym 2 d ^ M₂ := mul_one _

private lemma pp11_jacobi_10E1_of_dvd_t0 {e t₀ d : ℕ}
    (ht0_dvd : t₀ ∣ 10 ^ e + 1) (hd_dvd : d ∣ t₀) (hd_odd : Odd d) :
    jacobiSym ((10 * 10 ^ e + 1 : ℕ) : ℤ) d = jacobiSym (-1 : ℤ) d := by
  have hd_E1 : d ∣ 10 ^ e + 1 := dvd_trans hd_dvd ht0_dvd
  have hmod : (d : ℤ) ∣ ((10 * 10 ^ e + 1 : ℕ) : ℤ) - (-9 : ℤ) := by
    rcases hd_E1 with ⟨r, hr⟩
    refine ⟨10 * (r : ℤ), ?_⟩
    have hrZ : (10 ^ e + 1 : ℤ) = (d : ℤ) * r := by exact_mod_cast hr
    push_cast; linarith
  have hnot3 : ¬ 3 ∣ d := by
    intro h3d
    have h3E1 : 3 ∣ 10 ^ e + 1 := dvd_trans h3d hd_E1
    have := pp11_pow10_mod3 e
    omega
  have hcop3 : Nat.Coprime 3 d := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hnot3
  rw [pp11_jacobi_modEq hmod, show (-9 : ℤ) = (-1 : ℤ) * (3 : ℕ) ^ 2 by norm_num]
  exact pp11_jacobi_mul_sq hd_odd hcop3

set_option maxHeartbeats 600000 in
/-- **Theorem P11 (Universal Quadratic Reciprocity Law & Global Sealing)**:
For every Base-10 coprime proportional-prefix solution `IsSolution a a a₃ b b b₃`,
augmenting the Case B square-splitting (`proportional_prefix_caseB_square_splitting`) with
`u₁ := t₀ / aX` and `u₂ := q_B / aY`:
1. **Unit-divisor locks**:
   `Coprime (E + 1) (10 * E + 1)`, `gcd W_pos W_neg = gcd aY u₂`,
   `gcd aY u₂ ∣ gcd q_B (10 * E + 1)`,
   `Coprime u₁ aX ∧ Coprime u₁ kX ∧ Coprime u₁ u₂ ∧ Coprime u₂ kY`, and
   `∀ p, p.Prime → p ∣ gcd q_B (10 * E + 1) → p ∣ gcd aY u₂ ∧ p^2 ∣ q_B ∧ p ∣ aY ∧ p ∣ a`.
2. **QR lock for all divisors of `q_B`**:
   `∀ d ∣ q_B, 0 < d → J(-t₀ | d) = 1 ∧ J(d | t₀) = 1`
   (in particular `J(aY | t₀) = 1` and `J(u₂ | t₀) = 1`).
3. **Universal QR laws**:
   `J(2 | aX) = (-1)^(N/2 + s₃ + 1)`, `J(2 | u₂) = -1`, and `u₂ % 8 = 3 ∨ u₂ % 8 = 5`.
4. **Immediate zero-computation global sealing (ALL odd `e ≥ 3 → ∞`)**:
   `¬ IsSquare u₂`, `u₂ ≠ 1`, `aY ≠ q_B`, `q_B ≠ 1`, `3 ≤ u₂`, `u₂ ≤ q_B`, `3 * aY ≤ q_B`, and
   `J(2 | aX) = 1 → Odd (N/2 + s₃) ∧ (u₂ * aX) % 8 = 5`. -/
theorem proportional_prefix_p11_universal_qr {a a₃ b b₃ : ℕ} (h : IsSolution a a a₃ b b b₃) :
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
      let u₁ := t₀ / aX
      let u₂ := q_B / aY
      -- Case B square-splitting data from Theorem P6(5)
      (0 < X ∧ 0 < Y ∧ Nat.Coprime X (2 * Y) ∧
        H_red + a3_red = 4 * Y ^ 2 ∧ H_red - a3_red = 2 * X ^ 2 ∧
        a_red = 2 ^ a.factorization 2 * 5 ^ ((m₃ - 3 * v₅) / 2) * a_prime ∧
        Nat.Coprime a_prime 10 ∧
        k₀ = kX * kY ∧ a_prime = aX * aY ∧ Nat.Coprime (kX * aX) (kY * aY) ∧
        X = 5 ^ (N / 2) * kX * aX ∧ Y = 2 ^ (m₃ - 2 + a.factorization 2) * kY * aY ∧
        aX ∣ t₀ ∧ aY ∣ q_B ∧
        u₁ * aX = t₀ ∧ u₂ * aY = q_B ∧
        W_pos = u₁ * kY ^ 2 * aY ∧ W_neg = u₂ * kX ^ 2 * aX ∧
        W_pos * W_neg = t₀ * q_B * k₀ ^ 2 ∧
        5 ^ (N / 2 + s₃) * (10 * E + 1) = 2 ^ (m₃ - s₃ - 2 + a.factorization 2) * W_pos + W_neg) ∧
      -- (1) Unit-divisor locks
      (Nat.Coprime (E + 1) (10 * E + 1) ∧
        Nat.gcd W_pos W_neg = Nat.gcd aY u₂ ∧
        Nat.gcd aY u₂ ∣ Nat.gcd q_B (10 * E + 1) ∧
        Nat.Coprime u₁ aX ∧ Nat.Coprime u₁ kX ∧ Nat.Coprime u₁ u₂ ∧ Nat.Coprime u₂ kY ∧
        (∀ p : ℕ, p.Prime → p ∣ Nat.gcd q_B (10 * E + 1) →
          p ∣ Nat.gcd aY u₂ ∧ p ^ 2 ∣ q_B ∧ p ∣ aY ∧ p ∣ a)) ∧
      -- (2) QR lock for every divisor d ∣ q_B
      ((∀ d : ℕ, 0 < d → d ∣ q_B → jacobiSym (-(t₀ : ℤ)) d = 1 ∧ jacobiSym (d : ℤ) t₀ = 1) ∧
        jacobiSym (aY : ℤ) t₀ = 1 ∧ jacobiSym (u₂ : ℤ) t₀ = 1) ∧
      -- (3) Universal QR laws
      (jacobiSym 2 aX = (-1 : ℤ) ^ (N / 2 + s₃ + 1) ∧
        jacobiSym 2 u₂ = -1 ∧
        (u₂ % 8 = 3 ∨ u₂ % 8 = 5)) ∧
      -- (4) Immediate global sealing
      (¬ IsSquare u₂ ∧ u₂ ≠ 1 ∧ aY ≠ q_B ∧ q_B ≠ 1 ∧
        3 ≤ u₂ ∧ u₂ ≤ q_B ∧ 3 * aY ≤ q_B ∧
        (jacobiSym 2 aX = 1 → Odd (N / 2 + s₃) ∧ (u₂ * aX) % 8 = 5)) := by
  set e := numDigits b
  set m₃ := numDigits b₃
  set n₃ := numDigits a₃
  set s₃ := n₃ - m₃
  set k := b₃ / b
  set v₅ := k.factorization 5
  set k₀ := k / (2 ^ (m₃ - 1) * 5 ^ v₅)
  set E := 10 ^ e
  set t₀ := (E + 1) / k₀
  set N := m₃ - v₅
  set g := Nat.gcd a a₃
  set H_red := sphereH a a a₃ b b b₃ / g
  set a_red := a / g
  set a3_red := a₃ / g
  set M₂ := m₃ + s₃ - 1 + a.factorization 2
  set q_B := (5 ^ N * t₀ + 1) / 2 ^ M₂
  set a_prime := a_red / (2 ^ a.factorization 2 * 5 ^ ((m₃ - 3 * v₅) / 2))
  set L₂ := m₃ - s₃ - 2 + a.factorization 2
  have ⟨he_ge3, he_odd⟩ := proportional_prefix_odd_e_ge_three h
  have ⟨_, _, _, _, hL2_ge4⟩ := proportional_prefix_s3_upper_bound h
  have ⟨⟨_, hk0_t0, hev_N, hN_ge4, _, _, ht0_mod8, hmod40, hk0_ge7, ht0_ge7⟩,
    _, _, ⟨_, _, _, hqB_odd, hqB_mul, _⟩⟩ := proportional_prefix_caseB_locks h
  obtain ⟨X, Y, kX, kY, aX, aY, W_pos, W_neg,
    hX_pos, hY_pos, hcop_X_2Y, hH_sum, hH_diff, ha_red_eq, hap_cop10,
    hk0_split, hap_split, hcop_kXaX_kYaY, hX_eq, hY_eq,
    haX_dvd_t0, haY_dvd_qB, hWpos_pos, hWneg_pos, hWpos_mul, hWneg_mul,
    hW_prod, hW_lin, hmod8⟩ := proportional_prefix_caseB_square_splitting h
  change k₀ * t₀ = E + 1 at hk0_t0
  change Even N at hev_N
  change 4 ≤ N at hN_ge4
  change t₀ % 8 = 7 at ht0_mod8
  change (k₀ % 40 = 7 ∧ t₀ % 40 = 23) ∨ (k₀ % 40 = 23 ∧ t₀ % 40 = 7) at hmod40
  change 7 ≤ k₀ at hk0_ge7
  change 7 ≤ t₀ at ht0_ge7
  change Odd q_B at hqB_odd
  change 2 ^ M₂ * q_B = 5 ^ N * t₀ + 1 at hqB_mul
  change 4 ≤ L₂ at hL2_ge4
  change a_red = 2 ^ a.factorization 2 * 5 ^ ((m₃ - 3 * v₅) / 2) * a_prime at ha_red_eq
  change k₀ = kX * kY at hk0_split
  change a_prime = aX * aY at hap_split
  change aX ∣ t₀ at haX_dvd_t0
  change aY ∣ q_B at haY_dvd_qB
  change W_pos * aX = t₀ * kY ^ 2 * aY at hWpos_mul
  change W_neg * aY = q_B * kX ^ 2 * aX at hWneg_mul
  change W_pos * W_neg = t₀ * q_B * k₀ ^ 2 at hW_prod
  change 5 ^ (N / 2 + s₃) * (10 * E + 1) = 2 ^ L₂ * W_pos + W_neg at hW_lin
  change (q_B * a_prime) % 8 = 5 ^ (N / 2 + s₃) % 8 at hmod8
  set u₁ := t₀ / aX
  set u₂ := q_B / aY
  have haX_pos : 0 < aX := by
    by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0
    rw [h0, mul_zero] at hX_eq; omega
  have haY_pos : 0 < aY := by
    by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0
    rw [h0, mul_zero] at hY_eq; omega
  have hkX_pos : 0 < kX := by
    by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0
    rw [h0, zero_mul] at hk0_split; omega
  have hkY_pos : 0 < kY := by
    by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0
    rw [h0, mul_zero] at hk0_split; omega
  have hu1_mul : u₁ * aX = t₀ := Nat.div_mul_cancel haX_dvd_t0
  have hu2_mul : u₂ * aY = q_B := Nat.div_mul_cancel haY_dvd_qB
  have hqB_pos : 0 < q_B := by rcases hqB_odd with ⟨r, hr⟩; omega
  have hu1_pos : 0 < u₁ := by
    by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0
    rw [h0, zero_mul] at hu1_mul; omega
  have hu2_pos : 0 < u₂ := by
    by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0
    rw [h0, zero_mul] at hu2_mul; omega
  have hWpos_eq : W_pos = u₁ * kY ^ 2 * aY := by
    have h1 : W_pos * aX = (u₁ * kY ^ 2 * aY) * aX := by
      rw [hWpos_mul, ← hu1_mul]; ring
    exact mul_right_cancel₀ (Nat.ne_of_gt haX_pos) h1
  have hWneg_eq : W_neg = u₂ * kX ^ 2 * aX := by
    have h1 : W_neg * aY = (u₂ * kX ^ 2 * aX) * aY := by
      rw [hWneg_mul, ← hu2_mul]; ring
    exact mul_right_cancel₀ (Nat.ne_of_gt haY_pos) h1
  -- Basic oddness & coprimality
  have ht0_odd : Odd t₀ := Nat.odd_iff.mpr (by omega)
  have ⟨hu1_odd, haX_odd⟩ : Odd u₁ ∧ Odd aX := Nat.odd_mul.mp (hu1_mul.symm ▸ ht0_odd)
  have ⟨hu2_odd, haY_odd⟩ : Odd u₂ ∧ Odd aY := Nat.odd_mul.mp (hu2_mul.symm ▸ hqB_odd)
  have : NeZero u₁ := ⟨Nat.ne_of_gt hu1_pos⟩
  have : NeZero aX := ⟨Nat.ne_of_gt haX_pos⟩
  have : NeZero u₂ := ⟨Nat.ne_of_gt hu2_pos⟩
  have hcop_E1_10E1 : Nat.Coprime (E + 1) (10 * E + 1) := pp11_coprime_E1_10E1 e
  -- (1) Unit-divisor locks
  have hcop_W_10 : Nat.Coprime (Nat.gcd W_pos W_neg) 10 := by
    have hcop_t0_10 : Nat.Coprime t₀ 10 := by
      have h2 : Nat.Coprime t₀ 2 := Nat.coprime_two_right.mpr ht0_odd
      have h5 : Nat.Coprime t₀ 5 := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (by
        intro h5; rcases h5 with ⟨r, hr⟩; rcases hmod40 with ⟨_, h23⟩ | ⟨_, h7⟩ <;> omega) |>.symm
      exact h2.mul_right h5
    have hcop_k0_10 : Nat.Coprime k₀ 10 := by
      have h2 : Nat.Coprime k₀ 2 := Nat.coprime_two_right.mpr (by
        rcases hmod40 with ⟨h7, _⟩ | ⟨h23, _⟩ <;> exact Nat.odd_iff.mpr (by omega))
      have h5 : Nat.Coprime k₀ 5 := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (by
        intro h5; rcases h5 with ⟨r, hr⟩; rcases hmod40 with ⟨h7, _⟩ | ⟨h23, _⟩ <;> omega) |>.symm
      exact h2.mul_right h5
    have hcop_qB_10 : Nat.Coprime q_B 10 := by
      have h2 : Nat.Coprime q_B 2 := Nat.coprime_two_right.mpr hqB_odd
      have h5 : Nat.Coprime q_B 5 := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (by
        intro h5q
        have h5_sum : 5 ∣ 5 ^ N * t₀ + 1 := by rw [← hqB_mul]; exact dvd_mul_of_dvd_right h5q _
        have h5t : 5 ∣ 5 ^ N * t₀ := dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega)) t₀
        rcases h5_sum with ⟨s, hs⟩; rcases h5t with ⟨u, hu⟩; omega) |>.symm
      exact h2.mul_right h5
    have hcop_prod : Nat.Coprime (W_pos * W_neg) 10 := by
      rw [hW_prod]
      exact (hcop_t0_10.mul_left hcop_qB_10).mul_left (hcop_k0_10.pow_left 2)
    exact hcop_prod.coprime_dvd_left (dvd_trans (Nat.gcd_dvd_left W_pos W_neg) (dvd_mul_right W_pos W_neg))
  have hgcdW_dvd_10E1 : Nat.gcd W_pos W_neg ∣ 10 * E + 1 := by
    have hd : Nat.gcd W_pos W_neg ∣ 5 ^ (N / 2 + s₃) * (10 * E + 1) := by
      rw [hW_lin]
      exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left W_pos W_neg) _)
        (Nat.gcd_dvd_right W_pos W_neg)
    have hcop5 : Nat.Coprime (Nat.gcd W_pos W_neg) (5 ^ (N / 2 + s₃)) :=
      (hcop_W_10.coprime_dvd_right (by decide : 5 ∣ 10)).pow_right _
    exact hcop5.dvd_of_dvd_mul_left hd
  have hcop_gcdW_E1 : Nat.Coprime (Nat.gcd W_pos W_neg) (E + 1) :=
    hcop_E1_10E1.symm.coprime_dvd_left hgcdW_dvd_10E1
  have hu1_dvd_E1 : u₁ ∣ E + 1 := dvd_trans ⟨aX, by rw [hu1_mul]⟩ ⟨k₀, by rw [← hk0_t0]; ring⟩
  have haX_dvd_E1 : aX ∣ E + 1 := dvd_trans haX_dvd_t0 ⟨k₀, by rw [← hk0_t0]; ring⟩
  have hkX_dvd_E1 : kX ∣ E + 1 := dvd_trans ⟨kY, hk0_split⟩ ⟨t₀, hk0_t0.symm⟩
  have hkY_dvd_E1 : kY ∣ E + 1 := dvd_trans ⟨kX, by rw [hk0_split, mul_comm]⟩ ⟨t₀, hk0_t0.symm⟩
  have hcop_u1_Wneg : Nat.Coprime u₁ W_neg := by
    have hd : Nat.gcd u₁ W_neg ∣ Nat.gcd W_pos W_neg := by
      apply Nat.dvd_gcd
      · exact dvd_trans (Nat.gcd_dvd_left u₁ W_neg) (by rw [hWpos_eq]; exact ⟨kY ^ 2 * aY, by ring⟩)
      · exact Nat.gcd_dvd_right u₁ W_neg
    have h1 : Nat.gcd u₁ W_neg ∣ Nat.gcd (Nat.gcd W_pos W_neg) (E + 1) :=
      Nat.dvd_gcd hd (dvd_trans (Nat.gcd_dvd_left u₁ W_neg) hu1_dvd_E1)
    rw [hcop_gcdW_E1.gcd_eq_one] at h1
    exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one h1)
  have hcop_u1_aX : Nat.Coprime u₁ aX := hcop_u1_Wneg.coprime_dvd_right (by rw [hWneg_eq]; exact dvd_mul_left _ _)
  have hcop_u1_kX : Nat.Coprime u₁ kX :=
    hcop_u1_Wneg.coprime_dvd_right (by rw [hWneg_eq]; exact ⟨u₂ * kX * aX, by ring⟩)
  have hcop_u1_u2 : Nat.Coprime u₁ u₂ :=
    hcop_u1_Wneg.coprime_dvd_right (by rw [hWneg_eq]; exact ⟨kX ^ 2 * aX, by ring⟩)
  have hcop_kY_Wneg : Nat.Coprime kY W_neg := by
    have hd : Nat.gcd kY W_neg ∣ Nat.gcd W_pos W_neg := by
      apply Nat.dvd_gcd
      · exact dvd_trans (Nat.gcd_dvd_left kY W_neg) (by rw [hWpos_eq]; exact ⟨u₁ * kY * aY, by ring⟩)
      · exact Nat.gcd_dvd_right kY W_neg
    have h1 : Nat.gcd kY W_neg ∣ Nat.gcd (Nat.gcd W_pos W_neg) (E + 1) :=
      Nat.dvd_gcd hd (dvd_trans (Nat.gcd_dvd_left kY W_neg) hkY_dvd_E1)
    rw [hcop_gcdW_E1.gcd_eq_one] at h1
    exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one h1)
  have hcop_u2_kY : Nat.Coprime u₂ kY :=
    (hcop_kY_Wneg.coprime_dvd_right (by rw [hWneg_eq]; exact ⟨kX ^ 2 * aX, by ring⟩)).symm
  have hcop_kX_aY : Nat.Coprime kX aY :=
    (hcop_kXaX_kYaY.coprime_dvd_left (dvd_mul_right kX aX)).coprime_dvd_right (dvd_mul_left aY kY)
  have hcop_aX_aY : Nat.Coprime aX aY :=
    (hcop_kXaX_kYaY.coprime_dvd_left (dvd_mul_left aX kX)).coprime_dvd_right (dvd_mul_left aY kY)
  have hgcdW_eq : Nat.gcd W_pos W_neg = Nat.gcd aY u₂ := by
    apply Nat.dvd_antisymm
    · set d := Nat.gcd W_pos W_neg
      have hd_Wpos : d ∣ u₁ * kY ^ 2 * aY := hWpos_eq ▸ Nat.gcd_dvd_left W_pos W_neg
      have hd_Wneg : d ∣ u₂ * kX ^ 2 * aX := hWneg_eq ▸ Nat.gcd_dvd_right W_pos W_neg
      have hcop_d_u1 : Nat.Coprime d u₁ := hcop_gcdW_E1.coprime_dvd_right hu1_dvd_E1
      have hcop_d_kY : Nat.Coprime d kY := hcop_gcdW_E1.coprime_dvd_right hkY_dvd_E1
      have hcop_d_kX : Nat.Coprime d kX := hcop_gcdW_E1.coprime_dvd_right hkX_dvd_E1
      have hcop_d_aX : Nat.Coprime d aX := hcop_gcdW_E1.coprime_dvd_right haX_dvd_E1
      have hd_aY : d ∣ aY := (hcop_d_u1.mul_right (hcop_d_kY.pow_right 2)).dvd_of_dvd_mul_left hd_Wpos
      have hd_u2 : d ∣ u₂ := by
        have hre : u₂ * kX ^ 2 * aX = u₂ * (kX ^ 2 * aX) := by ring
        rw [hre] at hd_Wneg
        exact ((hcop_d_kX.pow_right 2).mul_right hcop_d_aX).dvd_of_dvd_mul_right hd_Wneg
      exact Nat.dvd_gcd hd_aY hd_u2
    · apply Nat.dvd_gcd
      · exact dvd_trans (Nat.gcd_dvd_left aY u₂) (by rw [hWpos_eq]; exact dvd_mul_left _ _)
      · exact dvd_trans (Nat.gcd_dvd_right aY u₂) (by rw [hWneg_eq]; exact ⟨kX ^ 2 * aX, by ring⟩)
  have hgcd_aY_u2_dvd : Nat.gcd aY u₂ ∣ Nat.gcd q_B (10 * E + 1) := by
    apply Nat.dvd_gcd
    · exact dvd_trans (Nat.gcd_dvd_left aY u₂) haY_dvd_qB
    · exact hgcdW_eq ▸ hgcdW_dvd_10E1
  have hp_gcd_qB_10E1 : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd q_B (10 * E + 1) →
      p ∣ Nat.gcd aY u₂ ∧ p ^ 2 ∣ q_B ∧ p ∣ aY ∧ p ∣ a := by
    intro p hp hp_dvd
    have hp_qB : p ∣ q_B := dvd_trans hp_dvd (Nat.gcd_dvd_left _ _)
    have hp_10E1 : p ∣ 10 * E + 1 := dvd_trans hp_dvd (Nat.gcd_dvd_right _ _)
    have hp_not_E1 : ¬ p ∣ E + 1 := by
      intro hpe
      have : p ∣ Nat.gcd (E + 1) (10 * E + 1) := Nat.dvd_gcd hpe hp_10E1
      rw [hcop_E1_10E1.gcd_eq_one] at this
      have hle := Nat.le_of_dvd Nat.one_pos this
      have := hp.one_lt; omega
    have hp_ne2 : p ≠ 2 := by
      intro h2; subst h2; rcases hqB_odd with ⟨r, hr⟩; rcases hp_qB with ⟨s, hs⟩; omega
    have hp_not_u1 : ¬ p ∣ u₁ := fun h1 => hp_not_E1 (dvd_trans h1 hu1_dvd_E1)
    have hp_not_aX : ¬ p ∣ aX := fun h1 => hp_not_E1 (dvd_trans h1 haX_dvd_E1)
    have hp_not_kX : ¬ p ∣ kX := fun h1 => hp_not_E1 (dvd_trans h1 hkX_dvd_E1)
    have hp_not_kY : ¬ p ∣ kY := fun h1 => hp_not_E1 (dvd_trans h1 hkY_dvd_E1)
    have hp_sum : p ∣ 2 ^ L₂ * W_pos + W_neg := by
      rw [← hW_lin]; exact dvd_mul_of_dvd_right hp_10E1 _
    have hboth : p ∣ aY ∧ p ∣ u₂ := by
      rw [← hu2_mul] at hp_qB
      rcases hp.dvd_mul.mp hp_qB with hp_u2 | hp_aY
      · have hp_Wneg : p ∣ W_neg := by
          rw [hWneg_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp_u2 _) _
        have hp_2Wpos : p ∣ 2 ^ L₂ * W_pos := (Nat.dvd_add_left hp_Wneg).mp hp_sum
        have hp_Wpos : p ∣ W_pos := (hp.dvd_mul.mp hp_2Wpos).resolve_left (fun h2 => hp_ne2 (hp.dvd_of_dvd_pow h2 |> fun h2' => by
          have := Nat.le_of_dvd (by decide) h2'; have := hp.two_le; omega))
        rw [hWpos_eq] at hp_Wpos
        have hp_aY : p ∣ aY := by
          rcases hp.dvd_mul.mp hp_Wpos with h12 | haY
          · rcases hp.dvd_mul.mp h12 with hu1 | hkY2
            · exact absurd hu1 hp_not_u1
            · exact absurd (hp.dvd_of_dvd_pow hkY2) hp_not_kY
          · exact haY
        exact ⟨hp_aY, hp_u2⟩
      · have hp_Wpos : p ∣ W_pos := by rw [hWpos_eq]; exact dvd_mul_of_dvd_right hp_aY _
        have hp_Wneg : p ∣ W_neg := (Nat.dvd_add_right (dvd_mul_of_dvd_right hp_Wpos _)).mp hp_sum
        rw [hWneg_eq] at hp_Wneg
        have hp_u2 : p ∣ u₂ := by
          rcases hp.dvd_mul.mp hp_Wneg with h12 | haX
          · rcases hp.dvd_mul.mp h12 with hu2 | hkX2
            · exact hu2
            · exact absurd (hp.dvd_of_dvd_pow hkX2) hp_not_kX
          · exact absurd haX hp_not_aX
        exact ⟨hp_aY, hp_u2⟩
    have hp2_qB : p ^ 2 ∣ q_B := by
      rw [← hu2_mul, sq]; exact mul_dvd_mul hboth.2 hboth.1
    have hp_a : p ∣ a := by
      have ha_dvd : aY ∣ a_red := by rw [ha_red_eq, hap_split]; exact ⟨2 ^ a.factorization 2 * 5 ^ ((m₃ - 3 * v₅) / 2) * aX, by ring⟩
      exact dvd_trans hboth.1 (dvd_trans ha_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left a a₃)))
    exact ⟨Nat.dvd_gcd hboth.1 hboth.2, hp2_qB, hboth.1, hp_a⟩
  -- (2) QR lock for every divisor d ∣ q_B
  have hqr_qB : ∀ d : ℕ, 0 < d → d ∣ q_B → jacobiSym (-(t₀ : ℤ)) d = 1 ∧ jacobiSym (d : ℤ) t₀ = 1 :=
    fun d hd_pos hd_dvd =>
      pp11_jacobi_neg_t0_and_recip hev_N (by omega) hqB_odd hqB_mul (by omega) hd_pos hd_dvd
  have hjaY_t0 : jacobiSym (aY : ℤ) t₀ = 1 := (hqr_qB aY haY_pos haY_dvd_qB).2
  have hju2_t0 : jacobiSym (u₂ : ℤ) t₀ = 1 := (hqr_qB u₂ hu2_pos ⟨aY, hu2_mul.symm⟩).2
  -- (3) Universal QR laws: J(2 | aX) = (-1)^(N/2 + s₃ + 1) and J(2 | u₂) = -1
  have ht0_dvd_E1 : t₀ ∣ 10 ^ e + 1 := ⟨k₀, by rw [mul_comm]; exact hk0_t0.symm⟩
  -- Equation modulo u₁: 5^(N/2+s₃)*(10*E+1) ≡ u₂ * kX^2 * aX (mod u₁)
  have hj_u1 : jacobiSym 5 u₁ ^ (N / 2 + s₃) * jacobiSym (-1 : ℤ) u₁ =
      jacobiSym (u₂ : ℤ) u₁ * jacobiSym (aX : ℤ) u₁ := by
    have hmod : (u₁ : ℤ) ∣ ((5 ^ (N / 2 + s₃) * (10 * E + 1) : ℕ) : ℤ) - ((u₂ * kX ^ 2 * aX : ℕ) : ℤ) := by
      refine ⟨((2 ^ L₂ * kY ^ 2 * aY : ℕ) : ℤ), ?_⟩
      have hZ : ((5 ^ (N / 2 + s₃) * (10 * E + 1) : ℕ) : ℤ) =
          ((2 ^ L₂ * W_pos + W_neg : ℕ) : ℤ) := by exact_mod_cast hW_lin
      rw [hZ, hWpos_eq, hWneg_eq]; push_cast; ring
    have heq := pp11_jacobi_modEq hmod
    have hlhs : jacobiSym ((5 ^ (N / 2 + s₃) * (10 * E + 1) : ℕ) : ℤ) u₁ =
        jacobiSym 5 u₁ ^ (N / 2 + s₃) * jacobiSym (-1 : ℤ) u₁ := by
      push_cast
      rw [jacobiSym.mul_left, jacobiSym.pow_left]
      congr 1
      exact_mod_cast pp11_jacobi_10E1_of_dvd_t0 ht0_dvd_E1 ⟨aX, hu1_mul.symm⟩ hu1_odd
    have hrhs : jacobiSym ((u₂ * kX ^ 2 * aX : ℕ) : ℤ) u₁ =
        jacobiSym (u₂ : ℤ) u₁ * jacobiSym (aX : ℤ) u₁ := by
      have hre : ((u₂ * kX ^ 2 * aX : ℕ) : ℤ) = ((u₂ * aX : ℕ) : ℤ) * (kX : ℤ) ^ 2 := by push_cast; ring
      rw [hre, pp11_jacobi_mul_sq hu1_odd hcop_u1_kX.symm]
      push_cast; rw [jacobiSym.mul_left]
    rw [hlhs, hrhs] at heq
    exact heq
  -- Equation modulo aX: 5^(N/2+s₃)*(10*E+1) ≡ 2^L₂ * u₁ * kY^2 * aY (mod aX)
  have hj_aX : jacobiSym 5 aX ^ (N / 2 + s₃) * jacobiSym (-1 : ℤ) aX =
      jacobiSym 2 aX ^ L₂ * jacobiSym (u₁ : ℤ) aX * jacobiSym (aY : ℤ) aX := by
    have hmod : (aX : ℤ) ∣ ((5 ^ (N / 2 + s₃) * (10 * E + 1) : ℕ) : ℤ) - ((2 ^ L₂ * u₁ * kY ^ 2 * aY : ℕ) : ℤ) := by
      refine ⟨((u₂ * kX ^ 2 : ℕ) : ℤ), ?_⟩
      have hZ : ((5 ^ (N / 2 + s₃) * (10 * E + 1) : ℕ) : ℤ) =
          ((2 ^ L₂ * W_pos + W_neg : ℕ) : ℤ) := by exact_mod_cast hW_lin
      rw [hZ, hWpos_eq, hWneg_eq]; push_cast; ring
    have heq := pp11_jacobi_modEq hmod
    have hlhs : jacobiSym ((5 ^ (N / 2 + s₃) * (10 * E + 1) : ℕ) : ℤ) aX =
        jacobiSym 5 aX ^ (N / 2 + s₃) * jacobiSym (-1 : ℤ) aX := by
      push_cast
      rw [jacobiSym.mul_left, jacobiSym.pow_left]
      congr 1
      exact_mod_cast pp11_jacobi_10E1_of_dvd_t0 ht0_dvd_E1 haX_dvd_t0 haX_odd
    have hcop_kY_aX : Nat.Coprime kY aX :=
      ((hcop_kXaX_kYaY.coprime_dvd_left (dvd_mul_left aX kX)).coprime_dvd_right (dvd_mul_right kY aY)).symm
    have hrhs : jacobiSym ((2 ^ L₂ * u₁ * kY ^ 2 * aY : ℕ) : ℤ) aX =
        jacobiSym 2 aX ^ L₂ * jacobiSym (u₁ : ℤ) aX * jacobiSym (aY : ℤ) aX := by
      have hre : ((2 ^ L₂ * u₁ * kY ^ 2 * aY : ℕ) : ℤ) =
          ((2 ^ L₂ * u₁ * aY : ℕ) : ℤ) * (kY : ℤ) ^ 2 := by push_cast; ring
      rw [hre, pp11_jacobi_mul_sq haX_odd hcop_kY_aX]
      push_cast
      rw [jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.pow_left]
    rw [hlhs, hrhs] at heq
    exact heq
  -- Multiply hj_u1 and hj_aX
  have hprod_lhs : (jacobiSym 5 u₁ ^ (N / 2 + s₃) * jacobiSym (-1 : ℤ) u₁) *
      (jacobiSym 5 aX ^ (N / 2 + s₃) * jacobiSym (-1 : ℤ) aX) = (-1 : ℤ) ^ (N / 2 + s₃ + 1) := by
    have h5_t0 : jacobiSym 5 t₀ = -1 := by
      have hrec := jacobiSym.quadratic_reciprocity_one_mod_four (a := 5) (b := t₀) (by decide : 5 % 4 = 1) ht0_odd
      norm_cast at hrec
      rw [hrec, jacobiSym.mod_left (t₀ : ℤ) 5]
      rcases hmod40 with ⟨_, h23⟩ | ⟨_, h7⟩
      · have h5 : (t₀ : ℤ) % (5 : ℕ) = 3 := by omega
        rw [h5]
        have h35 := jacobiSym.quadratic_reciprocity_one_mod_four (a := 5) (b := 3) (by decide : 5 % 4 = 1) (by decide : Odd 3)
        norm_cast at h35
        rw [← h35, jacobiSym.mod_left 5 3, show (5 : ℤ) % (3 : ℕ) = 2 by decide, jacobiSym.at_two (by decide : Odd 3)]
        decide
      · have h5 : (t₀ : ℤ) % (5 : ℕ) = 2 := by omega
        rw [h5, jacobiSym.at_two (by decide : Odd 5)]; decide
    have hneg1_t0 : jacobiSym (-1 : ℤ) t₀ = -1 := by
      rw [jacobiSym.at_neg_one ht0_odd, ZMod.χ₄_nat_mod_four]
      have : t₀ % 4 = 3 := by omega
      rw [this]; decide
    calc (jacobiSym 5 u₁ ^ (N / 2 + s₃) * jacobiSym (-1 : ℤ) u₁) *
          (jacobiSym 5 aX ^ (N / 2 + s₃) * jacobiSym (-1 : ℤ) aX)
        = (jacobiSym 5 u₁ * jacobiSym 5 aX) ^ (N / 2 + s₃) *
          (jacobiSym (-1 : ℤ) u₁ * jacobiSym (-1 : ℤ) aX) := by rw [mul_pow]; ring
      _ = jacobiSym 5 (u₁ * aX) ^ (N / 2 + s₃) * jacobiSym (-1 : ℤ) (u₁ * aX) := by
          rw [jacobiSym.mul_right, jacobiSym.mul_right]
      _ = jacobiSym 5 t₀ ^ (N / 2 + s₃) * jacobiSym (-1 : ℤ) t₀ := by rw [hu1_mul]
      _ = (-1 : ℤ) ^ (N / 2 + s₃) * (-1) := by rw [h5_t0, hneg1_t0]
      _ = (-1 : ℤ) ^ (N / 2 + s₃ + 1) := by rw [pow_succ]
  have hrec_u1_aX : jacobiSym (aX : ℤ) u₁ * jacobiSym (u₁ : ℤ) aX = 1 := by
    have hu1_m4 : u₁ % 4 = 1 ∨ u₁ % 4 = 3 := by rcases hu1_odd with ⟨r, hr⟩; omega
    have haX_m4 : aX % 4 = 1 ∨ aX % 4 = 3 := by rcases haX_odd with ⟨r, hr⟩; omega
    have hprod_m4 : (u₁ * aX) % 4 = 3 := by rw [hu1_mul]; omega
    rcases hu1_m4 with hu1 | hu3 <;> rcases haX_m4 with ha1 | ha3
    · rw [Nat.mul_mod, hu1, ha1] at hprod_m4; omega
    · have hrec := jacobiSym.quadratic_reciprocity_one_mod_four hu1 haX_odd
      rw [← hrec]; exact pp11_jacobi_sq_eq_one haX_odd hcop_u1_aX
    · have hrec := jacobiSym.quadratic_reciprocity_one_mod_four ha1 hu1_odd
      rw [hrec]; exact pp11_jacobi_sq_eq_one haX_odd hcop_u1_aX
    · rw [Nat.mul_mod, hu3, ha3] at hprod_m4; omega
  have hju2_eq : jacobiSym (u₂ : ℤ) u₁ = jacobiSym (u₂ : ℤ) aX := by
    have h1 : jacobiSym (u₂ : ℤ) u₁ * jacobiSym (u₂ : ℤ) aX = 1 := by
      rw [← jacobiSym.mul_right, hu1_mul]; exact hju2_t0
    have hsq : jacobiSym (u₂ : ℤ) aX * jacobiSym (u₂ : ℤ) aX = 1 := by
      have hcop_u2_aX : Nat.Coprime u₂ aX := by
        -- u₂ ∣ q_B and aX ∣ t₀ and 2^M₂ * q_B = 5^N * t₀ + 1
        have hcop_qB_t0 : Nat.Coprime q_B t₀ := by
          rw [Nat.coprime_iff_gcd_eq_one]
          set d := Nat.gcd q_B t₀
          have hd1 : d ∣ 2 ^ M₂ * q_B := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
          have hd2 : d ∣ 5 ^ N * t₀ := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
          rw [hqB_mul] at hd1
          have hd_one : d ∣ 1 := (Nat.dvd_add_right hd2).mp hd1
          exact Nat.eq_one_of_dvd_one hd_one
        exact (hcop_qB_t0.coprime_dvd_left ⟨aY, hu2_mul.symm⟩).coprime_dvd_right haX_dvd_t0
      exact pp11_jacobi_sq_eq_one haX_odd hcop_u2_aX
    calc jacobiSym (u₂ : ℤ) u₁ = jacobiSym (u₂ : ℤ) u₁ * 1 := (mul_one _).symm
      _ = jacobiSym (u₂ : ℤ) u₁ * (jacobiSym (u₂ : ℤ) aX * jacobiSym (u₂ : ℤ) aX) := by rw [hsq]
      _ = (jacobiSym (u₂ : ℤ) u₁ * jacobiSym (u₂ : ℤ) aX) * jacobiSym (u₂ : ℤ) aX := by ring
      _ = 1 * jacobiSym (u₂ : ℤ) aX := by rw [h1]
      _ = jacobiSym (u₂ : ℤ) aX := one_mul _
  have hj_2_aX : jacobiSym 2 aX = (-1 : ℤ) ^ (N / 2 + s₃ + 1) := by
    have hmul_eq : (jacobiSym 5 u₁ ^ (N / 2 + s₃) * jacobiSym (-1 : ℤ) u₁) *
        (jacobiSym 5 aX ^ (N / 2 + s₃) * jacobiSym (-1 : ℤ) aX) =
        (jacobiSym (u₂ : ℤ) u₁ * jacobiSym (aX : ℤ) u₁) *
        (jacobiSym 2 aX ^ L₂ * jacobiSym (u₁ : ℤ) aX * jacobiSym (aY : ℤ) aX) := by
      rw [hj_u1, hj_aX]
    rw [hprod_lhs] at hmul_eq
    have hqB_aX : jacobiSym (u₂ : ℤ) aX * jacobiSym (aY : ℤ) aX = jacobiSym 2 aX ^ M₂ := by
      rw [← jacobiSym.mul_left]
      have hcast : (u₂ : ℤ) * (aY : ℤ) = (q_B : ℤ) := by exact_mod_cast hu2_mul
      rw [hcast]
      exact pp11_jacobi_qB_of_dvd_t0 hqB_mul haX_dvd_t0 haX_odd
    have hodd_LM : Odd (L₂ + M₂) := by
      have ⟨_, hm₃_ge, hs3_lt, _, _, _, _, _, _, _, _, _⟩ := proportional_prefix_padic_and_odd_k_mod4 h
      have h1 : e + 3 ≤ m₃ := hm₃_ge
      have h2 : 2 * s₃ < e := hs3_lt
      have hsum : ∀ x y z : ℕ, y + 2 ≤ x → (x - y - 2 + z) + (x + y - 1 + z) = 2 * (x + z - 2) + 1 := by
        intro x y z hxy; omega
      exact ⟨m₃ + a.factorization 2 - 2, hsum m₃ s₃ (a.factorization 2) (by omega)⟩
    have h2_pow_odd : jacobiSym 2 aX ^ (L₂ + M₂) = jacobiSym 2 aX := by
      rcases hodd_LM with ⟨r, hr⟩
      have h2sq : jacobiSym 2 aX * jacobiSym 2 aX = 1 := by
        simpa using pp11_jacobi_sq_eq_one haX_odd (Nat.coprime_two_left.mpr haX_odd)
      rw [hr, pow_succ, pow_mul, sq, h2sq, one_pow, one_mul]
    have hrhs_simp : (jacobiSym (u₂ : ℤ) u₁ * jacobiSym (aX : ℤ) u₁) *
        (jacobiSym 2 aX ^ L₂ * jacobiSym (u₁ : ℤ) aX * jacobiSym (aY : ℤ) aX) =
        jacobiSym 2 aX := by
      calc (jacobiSym (u₂ : ℤ) u₁ * jacobiSym (aX : ℤ) u₁) *
            (jacobiSym 2 aX ^ L₂ * jacobiSym (u₁ : ℤ) aX * jacobiSym (aY : ℤ) aX)
          = (jacobiSym (aX : ℤ) u₁ * jacobiSym (u₁ : ℤ) aX) *
            jacobiSym 2 aX ^ L₂ * (jacobiSym (u₂ : ℤ) u₁ * jacobiSym (aY : ℤ) aX) := by ring
        _ = 1 * jacobiSym 2 aX ^ L₂ * (jacobiSym (u₂ : ℤ) aX * jacobiSym (aY : ℤ) aX) := by
            rw [hrec_u1_aX, hju2_eq]
        _ = jacobiSym 2 aX ^ L₂ * jacobiSym 2 aX ^ M₂ := by rw [one_mul, hqB_aX]
        _ = jacobiSym 2 aX ^ (L₂ + M₂) := (pow_add _ _ _).symm
        _ = jacobiSym 2 aX := h2_pow_odd
    rw [hrhs_simp] at hmul_eq
    exact hmul_eq.symm
  -- Mod 8 lock: (u₂ * aX) % 8 = 5^(N/2 + s₃) % 8, hence J(2 | u₂) = -1
  have hu2aX_mod8 : (u₂ * aX) % 8 = 5 ^ (N / 2 + s₃) % 8 := by
    have hqBa : q_B * a_prime = (u₂ * aX) * aY ^ 2 := by
      rw [← hu2_mul, hap_split]; ring
    rw [hqBa, Nat.mul_mod, pp11_odd_sq_mod8 haY_odd, mul_one, Nat.mod_mod] at hmod8
    exact hmod8
  have hj_2_u2aX : jacobiSym 2 (u₂ * aX) = (-1 : ℤ) ^ (N / 2 + s₃) := by
    have hodd_prod : Odd (u₂ * aX) := hu2_odd.mul haX_odd
    rw [jacobiSym.at_two hodd_prod, ZMod.χ₈_nat_mod_eight, hu2aX_mod8]
    rcases Nat.even_or_odd (N / 2 + s₃) with hev | hodd
    · rw [(pp11_pow5_mod8 _).1 hev, hev.neg_one_pow]; decide
    · rw [(pp11_pow5_mod8 _).2 hodd, hodd.neg_one_pow]; decide
  have hj_2_u2 : jacobiSym 2 u₂ = -1 := by
    rw [jacobiSym.mul_right, hj_2_aX] at hj_2_u2aX
    have hpow : (-1 : ℤ) ^ (N / 2 + s₃ + 1) = -((-1 : ℤ) ^ (N / 2 + s₃)) := by rw [pow_succ]; ring
    rw [hpow] at hj_2_u2aX
    rcases Nat.even_or_odd (N / 2 + s₃) with hev | hodd
    · rw [hev.neg_one_pow] at hj_2_u2aX; linarith
    · rw [hodd.neg_one_pow] at hj_2_u2aX; linarith
  have hu2_mod8 : u₂ % 8 = 3 ∨ u₂ % 8 = 5 := by
    have h1 := hj_2_u2
    rw [jacobiSym.at_two hu2_odd, ZMod.χ₈_nat_mod_eight] at h1
    have hlt8 : u₂ % 8 < 8 := Nat.mod_lt u₂ (by decide)
    interval_cases h8 : u₂ % 8 <;> first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | (norm_num [ZMod.χ₈] at h1)
  -- (4) Immediate global sealing
  have hu2_not_sq : ¬ IsSquare u₂ := by
    rintro ⟨r, hr⟩
    have hr_odd : Odd r := (Nat.odd_mul.mp (hr ▸ hu2_odd)).1
    have hmod := pp11_odd_sq_mod8 hr_odd
    rw [sq, ← hr] at hmod
    rcases hu2_mod8 with h3 | h5 <;> omega
  have hu2_ne1 : u₂ ≠ 1 := by rcases hu2_mod8 with h3 | h5 <;> omega
  have haY_ne_qB : aY ≠ q_B := by
    intro heq
    have h1 : u₂ * aY = 1 * aY := by rw [hu2_mul, heq, one_mul]
    exact hu2_ne1 (mul_right_cancel₀ (Nat.ne_of_gt haY_pos) h1)
  have hu2_ge3 : 3 ≤ u₂ := by rcases hu2_mod8 with h3 | h5 <;> omega
  have hu2_le_qB : u₂ ≤ q_B := by rw [← hu2_mul]; exact Nat.le_mul_of_pos_right u₂ haY_pos
  have hqB_ne1 : q_B ≠ 1 := by omega
  have h3aY_le_qB : 3 * aY ≤ q_B := by rw [← hu2_mul]; exact Nat.mul_le_mul_right aY hu2_ge3
  have haX_plus1 : jacobiSym 2 aX = 1 → Odd (N / 2 + s₃) ∧ (u₂ * aX) % 8 = 5 := by
    intro hj1
    rw [hj_2_aX] at hj1
    have hodd : Odd (N / 2 + s₃) := by
      rcases Nat.even_or_odd (N / 2 + s₃) with hev | hodd
      · exfalso
        have : Odd (N / 2 + s₃ + 1) := hev.add_one
        rw [this.neg_one_pow] at hj1; omega
      · exact hodd
    exact ⟨hodd, by rw [hu2aX_mod8, (pp11_pow5_mod8 _).2 hodd]⟩
  exact ⟨X, Y, kX, kY, aX, aY, W_pos, W_neg,
    ⟨hX_pos, hY_pos, hcop_X_2Y, hH_sum, hH_diff, ha_red_eq, hap_cop10,
      hk0_split, hap_split, hcop_kXaX_kYaY, hX_eq, hY_eq,
      haX_dvd_t0, haY_dvd_qB, hu1_mul, hu2_mul, hWpos_eq, hWneg_eq, hW_prod, hW_lin⟩,
    ⟨hcop_E1_10E1, hgcdW_eq, hgcd_aY_u2_dvd, hcop_u1_aX, hcop_u1_kX, hcop_u1_u2, hcop_u2_kY,
      hp_gcd_qB_10E1⟩,
    ⟨hqr_qB, hjaY_t0, hju2_t0⟩,
    ⟨hj_2_aX, hj_2_u2, hu2_mod8⟩,
    ⟨hu2_not_sq, hu2_ne1, haY_ne_qB, hqB_ne1, hu2_ge3, hu2_le_qB, h3aY_le_qB, haX_plus1⟩⟩

/-- **Corollary of Theorem P11 (`proportional_prefix_qB_ge_three`)**:
Global sealing of `q_B = 1` (i.e. `5^N * t₀ + 1 = 2^M₂` is impossible for ALL odd `e ≥ 3 → ∞`);
always `q_B ≠ 1` and `3 ≤ q_B`. -/
theorem proportional_prefix_qB_ge_three {a a₃ b b₃ : ℕ} (h : IsSolution a a a₃ b b b₃) :
    let e := numDigits b
    let m₃ := numDigits b₃
    let n₃ := numDigits a₃
    let s₃ := n₃ - m₃
    let k := b₃ / b
    let v₅ := k.factorization 5
    let k₀ := k / (2 ^ (m₃ - 1) * 5 ^ v₅)
    let t₀ := (10 ^ e + 1) / k₀
    let N := m₃ - v₅
    let M₂ := m₃ + s₃ - 1 + a.factorization 2
    let q_B := (5 ^ N * t₀ + 1) / 2 ^ M₂
    q_B ≠ 1 ∧ 3 ≤ q_B := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hqB_ne1, hu2_ge3, hu2_le_qB, _, _⟩ :=
    proportional_prefix_p11_universal_qr h
  exact ⟨hqB_ne1, le_trans hu2_ge3 hu2_le_qB⟩

/-! ### 4. Theorem P12(1), (2), (5): Universal Mod-3, Mod-16, and Sharp X-Size Lock (`Q > 1`) -/

private lemma pp12_pow_mod3_of_mod2 {b n : ℕ} (hb : b % 3 = 2) :
    (Even n → b ^ n % 3 = 1) ∧ (Odd n → b ^ n % 3 = 2) := by
  have hgen : ∀ m : ℕ, (Even m → b ^ m % 3 = 1) ∧ (Odd m → b ^ m % 3 = 2) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun _ => rfl, fun hodd => ?_⟩
      rcases hodd with ⟨r, hr⟩; omega
    | succ m ih =>
      constructor
      · intro hev
        have hodd : Odd m := by rcases hev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
        rw [pow_succ, Nat.mul_mod, ih.2 hodd, hb]
      · intro hodd
        have hev : Even m := by rcases hodd with ⟨r, hr⟩; exact ⟨r, by omega⟩
        rw [pow_succ, Nat.mul_mod, ih.1 hev, hb]
  exact hgen n

private lemma pp12_pow10_mod3 (n : ℕ) : 10 ^ n % 3 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma pp12_pow5_even_mod16 {N : ℕ} (hev : Even N) :
    (4 ∣ N → 5 ^ N % 16 = 1) ∧ (N % 4 = 2 → 5 ^ N % 16 = 9) := by
  have h25 : ∀ r : ℕ, (Even r → 25 ^ r % 16 = 1) ∧ (Odd r → 25 ^ r % 16 = 9) := by
    intro r
    induction r with
    | zero =>
      refine ⟨fun _ => rfl, fun hodd => ?_⟩
      rcases hodd with ⟨s, hs⟩; omega
    | succ r ih =>
      constructor
      · intro hr
        have hodd : Odd r := by rcases hr with ⟨s, hs⟩; exact ⟨s - 1, by omega⟩
        rw [pow_succ, Nat.mul_mod, ih.2 hodd]
      · intro hr
        have hev_r : Even r := by rcases hr with ⟨s, hs⟩; exact ⟨s, by omega⟩
        rw [pow_succ, Nat.mul_mod, ih.1 hev_r]
  rcases hev with ⟨r, hr⟩
  have h5N : 5 ^ N = 25 ^ r := by
    rw [hr, show r + r = 2 * r by omega, pow_mul]; norm_num
  rw [h5N]
  constructor
  · intro h4
    have hev_r : Even r := by rcases h4 with ⟨s, hs⟩; exact ⟨s, by omega⟩
    exact (h25 r).1 hev_r
  · intro h2
    have hodd_r : Odd r := Nat.odd_iff.mpr (by omega)
    exact (h25 r).2 hodd_r

set_option maxHeartbeats 600000 in
/-- **Theorem P12(1) (Universal Mod-3 Lock)**:
For every Base-10 coprime proportional-prefix solution `IsSolution a a a₃ b b b₃`
(with no assumption on `k₀ mod 3`, for ALL odd `e ≥ 3`):
- `k % 3 = t₀ % 3`, `¬ 3 ∣ a3_red`, and `a_red % 3 ≠ 2` (globally impossible in Case B);
- With the Case B square-splitting witnesses `X, Y, kX, kY, aX, aY, W_pos, W_neg`:
  - `¬ 3 ∣ X`;
  - If `¬ 3 ∣ aY`, then `a_red % 3 = 1 ∧ a3_red % 3 = 1 ∧ H_red % 3 = 0`;
  - If `3 ∣ aY`, then `3 ∣ a_red ∧ t₀ % 3 = 2 ∧ aY.factorization 3 = q_B.factorization 3 ∧ a3_red % 3 = 2 ∧ H_red % 3 = 1`. -/
theorem proportional_prefix_p12_mod3_lock {a a₃ b b₃ : ℕ} (h : IsSolution a a a₃ b b b₃) :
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
    k % 3 = t₀ % 3 ∧ ¬ 3 ∣ a3_red ∧ a_red % 3 ≠ 2 ∧
    (∃ X Y kX kY aX aY W_pos W_neg : ℕ,
      let u₁ := t₀ / aX
      let u₂ := q_B / aY
      (H_red + a3_red = 4 * Y ^ 2 ∧ H_red - a3_red = 2 * X ^ 2 ∧
        a_red = 2 ^ a.factorization 2 * 5 ^ ((m₃ - 3 * v₅) / 2) * a_prime ∧
        k₀ = kX * kY ∧ a_prime = aX * aY ∧
        X = 5 ^ (N / 2) * kX * aX ∧ Y = 2 ^ (m₃ - 2 + a.factorization 2) * kY * aY ∧
        u₁ * aX = t₀ ∧ u₂ * aY = q_B ∧
        W_pos = u₁ * kY ^ 2 * aY ∧ W_neg = u₂ * kX ^ 2 * aX ∧
        5 ^ (N / 2 + s₃) * (10 * E + 1) = 2 ^ (m₃ - s₃ - 2 + a.factorization 2) * W_pos + W_neg) ∧
      ¬ 3 ∣ X ∧
      (¬ 3 ∣ aY → a_red % 3 = 1 ∧ a3_red % 3 = 1 ∧ H_red % 3 = 0) ∧
      (3 ∣ aY → 3 ∣ a_red ∧ t₀ % 3 = 2 ∧
        aY.factorization 3 = q_B.factorization 3 ∧ a3_red % 3 = 2 ∧ H_red % 3 = 1)) := by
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
  set H_red := sphereH a a a₃ b b b₃ / g
  set a_red := a / g
  set a3_red := a₃ / g
  set M₂ := m₃ + s₃ - 1 + a.factorization 2
  set q_B := (5 ^ N * t₀ + 1) / 2 ^ M₂
  set a_prime := a_red / (2 ^ a.factorization 2 * 5 ^ ((m₃ - 3 * v₅) / 2))
  set L₂ := m₃ - s₃ - 2 + a.factorization 2
  have ⟨⟨hk_eq, hk0_t0, hev_N, hN_ge4, _, _, _, _, hk0_ge7, ht0_ge7⟩, _, _, _⟩ :=
    proportional_prefix_caseB_locks h
  change k = 2 ^ (m₃ - 1) * 5 ^ v₅ * k₀ at hk_eq
  change k₀ * t₀ = E + 1 at hk0_t0
  change Even N at hev_N
  change 4 ≤ N at hN_ge4
  change 7 ≤ k₀ at hk0_ge7
  change 7 ≤ t₀ at ht0_ge7
  have ⟨_, ⟨_, _, _, _, _, _, hword_red⟩, _⟩ := proportional_prefix_lemma_P0 h
  change (t + 1) * H_red = U * a_red + a3_red at hword_red
  obtain ⟨X, Y, kX, kY, aX, aY, W_pos, W_neg,
    ⟨hX_pos, _, _, hH_sum, hH_diff, ha_red_eq, _, hk0_split, hap_split, _,
      hX_eq, hY_eq, haX_dvd_t0, haY_dvd_qB, hu1_mul, hu2_mul, hWpos_eq, hWneg_eq, _, hW_lin⟩,
    _, _, _, _⟩ := proportional_prefix_p11_universal_qr h
  change H_red + a3_red = 4 * Y ^ 2 at hH_sum
  change H_red - a3_red = 2 * X ^ 2 at hH_diff
  change a_red = 2 ^ a.factorization 2 * 5 ^ ((m₃ - 3 * v₅) / 2) * a_prime at ha_red_eq
  change k₀ = kX * kY at hk0_split
  change a_prime = aX * aY at hap_split
  change X = 5 ^ (N / 2) * kX * aX at hX_eq
  change Y = 2 ^ (m₃ - 2 + a.factorization 2) * kY * aY at hY_eq
  change aX ∣ t₀ at haX_dvd_t0
  change aY ∣ q_B at haY_dvd_qB
  set u₁ := t₀ / aX
  set u₂ := q_B / aY
  change u₁ * aX = t₀ at hu1_mul
  change u₂ * aY = q_B at hu2_mul
  change W_pos = u₁ * kY ^ 2 * aY at hWpos_eq
  change W_neg = u₂ * kX ^ 2 * aX at hWneg_eq
  change 5 ^ (N / 2 + s₃) * (10 * E + 1) = 2 ^ L₂ * W_pos + W_neg at hW_lin
  have hE1_mod3 : (E + 1) % 3 = 2 := pp11_pow10_mod3 e
  have hk0t0_mod3 : (k₀ * t₀) % 3 = 2 := by rw [hk0_t0]; exact hE1_mod3
  have hk0_not3 : ¬ 3 ∣ k₀ := by
    intro h3; rcases h3 with ⟨r, hr⟩; rw [hr] at hk0t0_mod3
    have : (3 * r * t₀) % 3 = 0 := by
      rw [show 3 * r * t₀ = 3 * (r * t₀) by ring]; omega
    omega
  have ht0_not3 : ¬ 3 ∣ t₀ := by
    intro h3; rcases h3 with ⟨r, hr⟩; rw [hr] at hk0t0_mod3
    have : (k₀ * (3 * r)) % 3 = 0 := by
      rw [show k₀ * (3 * r) = 3 * (k₀ * r) by ring]; omega
    omega
  have hk0_t0_rel : t₀ % 3 = (2 * k₀) % 3 := by
    have haux : ∀ x y : ℕ, (x * y) % 3 = 2 → y % 3 = (2 * x) % 3 := by
      intro x y hxy
      rw [Nat.mul_mod] at hxy ⊢
      have hx := Nat.mod_lt x (by decide : 0 < 3)
      have hy := Nat.mod_lt y (by decide : 0 < 3)
      interval_cases (x % 3) <;> interval_cases (y % 3) <;> simp_all
    exact haux k₀ t₀ hk0t0_mod3
  have hm3_ge : 4 ≤ m₃ := by omega
  have hodd_exp : Odd (m₃ - 1 + v₅) := by
    rcases hev_N with ⟨r, hr⟩
    exact ⟨r + v₅ - 1, by omega⟩
  have h25_mod3 : (2 ^ (m₃ - 1) * 5 ^ v₅) % 3 = 2 := by
    rw [Nat.mul_mod]
    rcases Nat.even_or_odd (m₃ - 1) with hev | hodd
    · have hv5_odd : Odd v₅ := by
        rcases hev with ⟨a1, ha1⟩; rcases hodd_exp with ⟨b1, hb1⟩; exact ⟨b1 - a1, by omega⟩
      rw [(pp12_pow_mod3_of_mod2 (b := 2) rfl).1 hev, (pp12_pow_mod3_of_mod2 (b := 5) rfl).2 hv5_odd]
    · have hv5_ev : Even v₅ := by
        rcases hodd with ⟨a1, ha1⟩; rcases hodd_exp with ⟨b1, hb1⟩; exact ⟨b1 - a1, by omega⟩
      rw [(pp12_pow_mod3_of_mod2 (b := 2) rfl).2 hodd, (pp12_pow_mod3_of_mod2 (b := 5) rfl).1 hv5_ev]
  have hk_mod3 : k % 3 = t₀ % 3 := by
    rw [hk_eq, Nat.mul_mod, h25_mod3]; omega
  -- t = 2 * 5^N * t₀, so t % 3 = (2 * t₀) % 3
  have hk_pos : 0 < k := by
    rw [hk_eq]; positivity
  have ht_eq : t = 2 * 5 ^ N * t₀ := by
    have hmul : k * (2 * 5 ^ N * t₀) = (E + 1) * M := by
      have hm3_1 : m₃ - 1 + 1 = m₃ := by omega
      have h5m : v₅ + N = m₃ := by omega
      calc k * (2 * 5 ^ N * t₀)
          = (2 ^ (m₃ - 1) * 5 ^ v₅ * k₀) * (2 * 5 ^ N * t₀) := by rw [hk_eq]
        _ = (k₀ * t₀) * ((2 ^ (m₃ - 1) * 2) * (5 ^ v₅ * 5 ^ N)) := by ring
        _ = (E + 1) * (2 ^ m₃ * 5 ^ m₃) := by
            rw [hk0_t0, ← pow_succ, hm3_1, ← pow_add, h5m]
        _ = (E + 1) * M := by rw [← mul_pow]; norm_num [M]
    dsimp [t]
    rw [← hmul, Nat.mul_div_cancel_left _ hk_pos]
  have ht_mod3 : t % 3 = (2 * t₀) % 3 := by
    rw [ht_eq, show 2 * 5 ^ N * t₀ = 5 ^ N * (2 * t₀) by ring, Nat.mul_mod,
      (pp12_pow_mod3_of_mod2 (b := 5) rfl).1 hev_N, one_mul, Nat.mod_mod]
  have hU_mod3 : U % 3 = 2 := by
    dsimp [U, M, R, E]
    have h10E1 : (10 * 10 ^ e + 1) % 3 = 2 := by
      rw [Nat.add_mod, Nat.mul_mod, pp12_pow10_mod3 e]
    rw [Nat.mul_mod ((10 * 10 ^ e + 1) * 10 ^ m₃), Nat.mul_mod (10 * 10 ^ e + 1),
      h10E1, pp12_pow10_mod3 m₃, pp12_pow10_mod3 s₃]
  -- 3 ∤ X, so X^2 % 3 = 1
  have hX_not3 : ¬ 3 ∣ X := by
    rw [hX_eq]
    intro h3
    have hp3 : Nat.Prime 3 := by decide
    rcases hp3.dvd_mul.mp h3 with h12 | haX
    · rcases hp3.dvd_mul.mp h12 with h5 | hkX
      · have : 3 ∣ 5 := hp3.dvd_of_dvd_pow h5; omega
      · exact hk0_not3 (dvd_trans hkX ⟨kY, hk0_split⟩)
    · exact ht0_not3 (dvd_trans haX haX_dvd_t0)
  have hX2_mod3 : X ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod]; have : X % 3 = 1 ∨ X % 3 = 2 := by omega
    rcases this with h1 | h2
    · simp [h1]
    · simp [h2]
  have hH_eq : H_red = 2 * Y ^ 2 + X ^ 2 := by omega
  have ha3_eq : a3_red + X ^ 2 = 2 * Y ^ 2 := by omega
  -- Dichotomy on 3 ∣ aY
  have hdich_not3 : ¬ 3 ∣ aY → a_red % 3 = 1 ∧ a3_red % 3 = 1 ∧ H_red % 3 = 0 := by
    intro haY_not3
    have hY_not3 : ¬ 3 ∣ Y := by
      rw [hY_eq]
      intro h3
      have hp3 : Nat.Prime 3 := by decide
      rcases hp3.dvd_mul.mp h3 with h12 | haY
      · rcases hp3.dvd_mul.mp h12 with h2 | hkY
        · have : 3 ∣ 2 := hp3.dvd_of_dvd_pow h2; omega
        · exact hk0_not3 (dvd_trans hkY ⟨kX, by rw [hk0_split, mul_comm]⟩)
      · exact haY_not3 haY
    have hY2_mod3 : Y ^ 2 % 3 = 1 := by
      rw [Nat.pow_mod]; have : Y % 3 = 1 ∨ Y % 3 = 2 := by omega
      rcases this with h1 | h2
      · simp [h1]
      · simp [h2]
    have hH_m3 : H_red % 3 = 0 := by
      rw [hH_eq, Nat.add_mod, Nat.mul_mod, hY2_mod3, hX2_mod3]
    have ha3_m3 : a3_red % 3 = 1 := by
      have hm := congrArg (· % 3) ha3_eq
      rw [Nat.add_mod, hX2_mod3, Nat.mul_mod, hY2_mod3] at hm; omega
    have ha_m3 : a_red % 3 = 1 := by
      have hm := congrArg (· % 3) hword_red
      rw [Nat.mul_mod, hH_m3, mul_zero, Nat.add_mod, Nat.mul_mod, hU_mod3, ha3_m3] at hm; omega
    exact ⟨ha_m3, ha3_m3, hH_m3⟩
  have hdich_3 : 3 ∣ aY → 3 ∣ a_red ∧ t₀ % 3 = 2 ∧
      aY.factorization 3 = q_B.factorization 3 ∧ a3_red % 3 = 2 ∧ H_red % 3 = 1 := by
    intro haY_3
    have hY_3 : 3 ∣ Y := by rw [hY_eq]; exact dvd_mul_of_dvd_right haY_3 _
    have hY2_mod3 : Y ^ 2 % 3 = 0 := by
      rcases hY_3 with ⟨r, hr⟩; rw [hr, mul_pow]; omega
    have ha_3 : 3 ∣ a_red := by
      rw [ha_red_eq, hap_split]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right haY_3 _) _
    have hH_m3 : H_red % 3 = 1 := by
      rw [hH_eq, Nat.add_mod, Nat.mul_mod, hY2_mod3, hX2_mod3]
    have ha3_m3 : a3_red % 3 = 2 := by
      have hm := congrArg (· % 3) ha3_eq
      rw [Nat.add_mod, hX2_mod3, Nat.mul_mod, hY2_mod3] at hm; omega
    have ht_m3 : t % 3 = 1 := by
      have hm := congrArg (· % 3) hword_red
      have ha_m3 : a_red % 3 = 0 := Nat.mod_eq_zero_of_dvd ha_3
      rw [Nat.mul_mod, hH_m3, mul_one, Nat.add_mod (U * a_red), Nat.mul_mod U, ha_m3, mul_zero, ha3_m3] at hm
      omega
    have ht0_m3 : t₀ % 3 = 2 := by rw [ht_mod3] at ht_m3; omega
    have hu2_not3 : ¬ 3 ∣ u₂ := by
      intro h3u2
      have h3Wpos : 3 ∣ W_pos := by rw [hWpos_eq]; exact dvd_mul_of_dvd_right haY_3 _
      have h3Wneg : 3 ∣ W_neg := by
        rw [hWneg_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3u2 _) _
      have h3lhs : 3 ∣ 5 ^ (N / 2 + s₃) * (10 * E + 1) := by
        rw [hW_lin]; exact dvd_add (dvd_mul_of_dvd_right h3Wpos _) h3Wneg
      have hp3 : Nat.Prime 3 := by decide
      rcases hp3.dvd_mul.mp h3lhs with h5 | h10E1
      · have : 3 ∣ 5 := hp3.dvd_of_dvd_pow h5; omega
      · have : (10 * E + 1) % 3 = 2 := by
          dsimp [E]; rw [Nat.add_mod, Nat.mul_mod, pp12_pow10_mod3 e]
        omega
    have hv3_eq : aY.factorization 3 = q_B.factorization 3 := by
      have hu2_ne0 : u₂ ≠ 0 := by
        intro h0; rw [h0] at hu2_not3; exact hu2_not3 (dvd_zero 3)
      have haY_ne0 : aY ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hu2_mul
        have hqB_ne0 : q_B ≠ 0 := by
          have ⟨_, _, _, ⟨_, _, _, hqB_odd, _, _⟩⟩ := proportional_prefix_caseB_locks h
          change Odd q_B at hqB_odd; rcases hqB_odd with ⟨r, hr⟩; omega
        exact hqB_ne0 hu2_mul.symm
      rw [← hu2_mul, Nat.factorization_mul hu2_ne0 haY_ne0, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hu2_not3, zero_add]
    exact ⟨ha_3, ht0_m3, hv3_eq, ha3_m3, hH_m3⟩
  have ha3_not3 : ¬ 3 ∣ a3_red := by
    by_cases h3 : 3 ∣ aY
    · have := (hdich_3 h3).2.2.2.1; omega
    · have := (hdich_not3 h3).2.1; omega
  have ha_ne2 : a_red % 3 ≠ 2 := by
    by_cases h3 : 3 ∣ aY
    · have := Nat.mod_eq_zero_of_dvd (hdich_3 h3).1; omega
    · have := (hdich_not3 h3).1; omega
  exact ⟨hk_mod3, ha3_not3, ha_ne2,
    ⟨X, Y, kX, kY, aX, aY, W_pos, W_neg,
      ⟨hH_sum, hH_diff, ha_red_eq, hk0_split, hap_split, hX_eq, hY_eq,
        hu1_mul, hu2_mul, hWpos_eq, hWneg_eq, hW_lin⟩,
      hX_not3, hdich_not3, hdich_3⟩⟩

/-- **Theorem P12(2) (Universal Mod-16 Lock, all odd `e ≥ 5`)**:
For every Base-10 coprime proportional-prefix solution `IsSolution a a a₃ b b b₃` with `5 ≤ numDigits b`:
- If `4 ∣ N`, then `k₀ % 16 = 15 ∧ t₀ % 16 = 15`;
- If `N % 4 = 2`, then `k₀ % 16 = 7 ∧ t₀ % 16 = 7`. -/
theorem proportional_prefix_p12_mod16_lock {a a₃ b b₃ : ℕ} (h : IsSolution a a a₃ b b b₃)
    (he5 : 5 ≤ numDigits b) :
    let e := numDigits b
    let m₃ := numDigits b₃
    let k := b₃ / b
    let v₅ := k.factorization 5
    let k₀ := k / (2 ^ (m₃ - 1) * 5 ^ v₅)
    let t₀ := (10 ^ e + 1) / k₀
    let N := m₃ - v₅
    (4 ∣ N → k₀ % 16 = 15 ∧ t₀ % 16 = 15) ∧
    (N % 4 = 2 → k₀ % 16 = 7 ∧ t₀ % 16 = 7) := by
  set e := numDigits b
  set m₃ := numDigits b₃
  set k := b₃ / b
  set v₅ := k.factorization 5
  set k₀ := k / (2 ^ (m₃ - 1) * 5 ^ v₅)
  set t₀ := (10 ^ e + 1) / k₀
  set N := m₃ - v₅
  have ⟨⟨_, hk0_t0, hev_N, _, _, _, _, _, _, _⟩, _, _, ⟨_, _, _, _, _, hv2_sum⟩⟩ :=
    proportional_prefix_caseB_locks h
  change k₀ * t₀ = 10 ^ e + 1 at hk0_t0
  change Even N at hev_N
  change (5 ^ N + k₀).factorization 2 = e at hv2_sum
  have h16_dvd_sum : 16 ∣ 5 ^ N + k₀ := by
    have hpow : 2 ^ 4 ∣ 2 ^ e := Nat.pow_dvd_pow 2 (by omega)
    have hdvd_e : 2 ^ e ∣ 5 ^ N + k₀ := by
      rw [← hv2_sum]; exact Nat.ordProj_dvd _ 2
    exact dvd_trans hpow hdvd_e
  have h16_dvd_E : 16 ∣ 10 ^ e := by
    have h10 : 10 ^ e = 2 ^ e * 5 ^ e := by rw [← mul_pow]; norm_num
    rw [h10]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (show 4 ≤ e by omega)) (5 ^ e)
  have hprod_m16 : (k₀ * t₀) % 16 = 1 := by
    rw [hk0_t0]
    rcases h16_dvd_E with ⟨r, hr⟩; rw [hr]; omega
  constructor
  · intro h4
    have h5N : 5 ^ N % 16 = 1 := (pp12_pow5_even_mod16 hev_N).1 h4
    have hk0_m16 : k₀ % 16 = 15 := by
      rcases h16_dvd_sum with ⟨r, hr⟩; omega
    have ht0_m16 : t₀ % 16 = 15 := by
      rw [Nat.mul_mod, hk0_m16] at hprod_m16; omega
    exact ⟨hk0_m16, ht0_m16⟩
  · intro h2
    have h5N : 5 ^ N % 16 = 9 := (pp12_pow5_even_mod16 hev_N).2 h2
    have hk0_m16 : k₀ % 16 = 7 := by
      rcases h16_dvd_sum with ⟨r, hr⟩; omega
    have ht0_m16 : t₀ % 16 = 7 := by
      rw [Nat.mul_mod, hk0_m16] at hprod_m16; omega
    exact ⟨hk0_m16, ht0_m16⟩

set_option maxHeartbeats 600000 in
/-- **Theorem P12(5) (Sharp X-Size Lock, `Q > 1`, all odd `e ≥ 3`)**:
For every Base-10 coprime proportional-prefix solution `IsSolution a a a₃ b b b₃`,
with the Case B splitting witnesses `kX, aX` and discriminant `S > 0` from Lemma P0:
1. Exact identity:
   `25 * 10^s₃ * g * (kX * aX)^2 * (U + S) = 2^(N - 3) * 10^v₅ * (200 * 10^s₃ * (E + 1) * k * a)`,
   equivalently in `ℚ`:
   `(25 * 10^s₃ * g * (kX * aX)^2 : ℚ) / (2^(N - 3) * 10^v₅ : ℚ) = (200 * 10^s₃ * (E + 1) * k * a : ℚ) / (U + S : ℚ)`.
2. Strict lower bound `Q > 1`:
   `2^(N - 3) * 10^v₅ < 25 * 10^s₃ * g * (kX * aX)^2`. -/
theorem proportional_prefix_p12_x_size_lock {a a₃ b b₃ : ℕ} (h : IsSolution a a a₃ b b b₃) :
    let e := numDigits b
    let m₃ := numDigits b₃
    let n₃ := numDigits a₃
    let s₃ := n₃ - m₃
    let k := b₃ / b
    let v₅ := k.factorization 5
    let k₀ := k / (2 ^ (m₃ - 1) * 5 ^ v₅)
    let E := 10 ^ e
    let M := 10 ^ m₃
    let R := 10 ^ s₃
    let U := (10 * E + 1) * M * R
    let t₀ := (E + 1) / k₀
    let N := m₃ - v₅
    let g := Nat.gcd a a₃
    ∃ S X Y kX kY aX aY : ℕ,
      0 < S ∧
      k₀ = kX * kY ∧ aX ∣ t₀ ∧
      X = 5 ^ (N / 2) * kX * aX ∧
      Y = 2 ^ (m₃ - 2 + a.factorization 2) * kY * aY ∧
      25 * R * g * (kX * aX) ^ 2 * (U + S) = 2 ^ (N - 3) * 10 ^ v₅ * (200 * R * (E + 1) * k * a) ∧
      ((25 * R * g * (kX * aX) ^ 2 : ℕ) : ℚ) / ((2 ^ (N - 3) * 10 ^ v₅ : ℕ) : ℚ) =
        ((200 * R * (E + 1) * k * a : ℕ) : ℚ) / ((U + S : ℕ) : ℚ) ∧
      2 ^ (N - 3) * 10 ^ v₅ < 25 * R * g * (kX * aX) ^ 2 := by
  set e := numDigits b
  set m₃ := numDigits b₃
  set n₃ := numDigits a₃
  set s₃ := n₃ - m₃
  set k := b₃ / b
  set v₅ := k.factorization 5
  set k₀ := k / (2 ^ (m₃ - 1) * 5 ^ v₅)
  set H := sphereH a a a₃ b b b₃
  set E := 10 ^ e
  set M := 10 ^ m₃
  set R := 10 ^ s₃
  set t := (E + 1) * M / k
  set U := (10 * E + 1) * M * R
  set t₀ := (E + 1) / k₀
  set N := m₃ - v₅
  set g := Nat.gcd a a₃
  obtain ⟨hb_dvd, hk_dvd, _⟩ := proportional_prefix_b_dvd_b3 h
  have ⟨hdigits_a, _⟩ := proportional_prefix_d_eq_e_add_one_and_s3_nonneg h
  have ⟨⟨hk_eq, _, hev_N, hN_ge4, _, _, _, _, hk0_ge7, _⟩, _, _, _⟩ :=
    proportional_prefix_caseB_locks h
  change k = 2 ^ (m₃ - 1) * 5 ^ v₅ * k₀ at hk_eq
  change Even N at hev_N
  change 4 ≤ N at hN_ge4
  change 7 ≤ k₀ at hk0_ge7
  obtain ⟨⟨S, hS_pos, hS_sq, _, hH_eq_S, ha3_eq_S, _⟩, ⟨hg_Ha3, _, _, _, _, _, _⟩, _⟩ :=
    proportional_prefix_lemma_P0 h
  change (S : ℤ) ^ 2 = (U : ℤ) ^ 2 - 2 * t * (t + 2) * k ^ 2 at hS_sq
  change t * (t + 2) * H = ((t + 1) * U + S) * a at hH_eq_S
  change t * (t + 2) * a₃ = (U + (t + 1) * S) * a at ha3_eq_S
  change Nat.gcd H a₃ = g at hg_Ha3
  obtain ⟨X, Y, kX, kY, aX, aY, _, _,
    ⟨hX_pos, _, _, _, hH_diff, _, _, hk0_split, _, _, hX_eq, hY_eq, haX_dvd_t0, _, _, _, _, _, _, _⟩,
    _, _, _, _⟩ := proportional_prefix_p11_universal_qr h
  change H / g - a₃ / g = 2 * X ^ 2 at hH_diff
  change k₀ = kX * kY at hk0_split
  change X = 5 ^ (N / 2) * kX * aX at hX_eq
  change Y = 2 ^ (m₃ - 2 + a.factorization 2) * kY * aY at hY_eq
  change aX ∣ t₀ at haX_dvd_t0
  have hk_pos : 0 < k := by rw [hk_eq]; positivity
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left a₃ h.1
  have hg_dvd_H : g ∣ H := hg_Ha3 ▸ Nat.gcd_dvd_left H a₃
  have hg_dvd_a3 : g ∣ a₃ := hg_Ha3 ▸ Nat.gcd_dvd_right H a₃
  have hkt_eq : k * t = (E + 1) * M := Nat.mul_div_cancel' hk_dvd
  have ht_pos : 0 < t := by
    by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0
    rw [h0, mul_zero] at hkt_eq
    have : 0 < (E + 1) * M := by positivity
    omega
  -- Key identity: g * X^2 * (U + S) = (E + 1) * M * k * a
  have hH_sub_a3 : (H : ℤ) - (a₃ : ℤ) = 2 * (g : ℤ) * (X : ℤ) ^ 2 := by
    have hlt : a₃ / g ≤ H / g := by
      by_contra hnot
      have h0 : H / g - a₃ / g = 0 := Nat.sub_eq_zero_of_le (by omega)
      have hpos : 0 < 2 * X ^ 2 := by positivity
      omega
    have h1 : (H / g : ℤ) - (a₃ / g : ℤ) = 2 * (X : ℤ) ^ 2 := by
      have : H / g = a₃ / g + 2 * X ^ 2 := by omega
      have hZ : (H / g : ℤ) = (a₃ / g : ℤ) + 2 * (X : ℤ) ^ 2 := by exact_mod_cast this
      linarith
    have hH_mul : (g : ℤ) * (H / g : ℤ) = (H : ℤ) := by exact_mod_cast Nat.mul_div_cancel' hg_dvd_H
    have ha3_mul : (g : ℤ) * (a₃ / g : ℤ) = (a₃ : ℤ) := by exact_mod_cast Nat.mul_div_cancel' hg_dvd_a3
    calc (H : ℤ) - (a₃ : ℤ) = (g : ℤ) * ((H / g : ℤ) - (a₃ / g : ℤ)) := by
          rw [mul_sub, hH_mul, ha3_mul]
      _ = (g : ℤ) * (2 * (X : ℤ) ^ 2) := by rw [h1]
      _ = 2 * (g : ℤ) * (X : ℤ) ^ 2 := by ring
  have hdiff_US : (2 : ℤ) * (t + 2) * g * X ^ 2 = ((U : ℤ) - S) * a := by
    have hsub : (t : ℤ) * (t + 2) * ((H : ℤ) - a₃) = (t : ℤ) * ((U : ℤ) - S) * a := by
      have h1 : (t : ℤ) * (t + 2) * H = ((t + 1) * U + S) * a := by exact_mod_cast hH_eq_S
      have h2 : (t : ℤ) * (t + 2) * a₃ = (U + (t + 1) * S) * a := by exact_mod_cast ha3_eq_S
      linarith
    rw [hH_sub_a3] at hsub
    have ht_ne : (t : ℤ) ≠ 0 := by omega
    have h3 : (t : ℤ) * (2 * (t + 2) * g * X ^ 2) = (t : ℤ) * (((U : ℤ) - S) * a) := by linarith
    exact mul_left_cancel₀ ht_ne h3
  have hgX2_US : g * X ^ 2 * (U + S) = (E + 1) * M * k * a := by
    have hZ : (g : ℤ) * X ^ 2 * (U + S) = (E + 1) * M * k * a := by
      have hmul : (2 : ℤ) * (t + 2) * (g * X ^ 2 * (U + S)) =
          (2 : ℤ) * (t + 2) * ((E + 1) * M * k * a) := by
        have hktZ : (k : ℤ) * t = (E + 1) * M := by exact_mod_cast hkt_eq
        have hUS_sq : (U : ℤ) ^ 2 - S ^ 2 = 2 * t * (t + 2) * k ^ 2 := by linarith [hS_sq]
        calc (2 : ℤ) * (t + 2) * (g * X ^ 2 * (U + S))
            = (2 * (t + 2) * g * X ^ 2) * (U + S) := by ring
          _ = (((U : ℤ) - S) * a) * (U + S) := by rw [hdiff_US]
          _ = ((U : ℤ) ^ 2 - S ^ 2) * a := by ring
          _ = (2 * (t : ℤ) * (t + 2) * k ^ 2) * a := by rw [hUS_sq]
          _ = (2 : ℤ) * (t + 2) * ((k * t) * k * a) := by ring
          _ = (2 : ℤ) * (t + 2) * ((E + 1) * M * k * a) := by rw [hktZ]
      have hne : (2 : ℤ) * (t + 2) ≠ 0 := by omega
      exact mul_left_cancel₀ hne hmul
    exact_mod_cast hZ
  have hX2_eq : X ^ 2 = 5 ^ N * (kX * aX) ^ 2 := by
    rw [hX_eq]
    rcases hev_N with ⟨r, hr⟩
    have hr2 : (N / 2) * 2 = N := by omega
    calc (5 ^ (N / 2) * kX * aX) ^ 2 = (5 ^ (N / 2)) ^ 2 * (kX * aX) ^ 2 := by ring
      _ = 5 ^ ((N / 2) * 2) * (kX * aX) ^ 2 := by rw [← pow_mul]
      _ = 5 ^ N * (kX * aX) ^ 2 := by rw [hr2]
  have hM_eq : M = 2 ^ (N - 3) * 10 ^ v₅ * (8 * 5 ^ N) := by
    dsimp [M]
    have h2 : N - 3 + v₅ + 3 = m₃ := by omega
    have h5 : v₅ + N = m₃ := by omega
    calc 10 ^ m₃ = 2 ^ m₃ * 5 ^ m₃ := by rw [← mul_pow]; norm_num
      _ = 2 ^ (N - 3 + v₅ + 3) * 5 ^ (v₅ + N) := by rw [h2, h5]
      _ = 2 ^ (N - 3) * (2 ^ v₅ * 5 ^ v₅) * (2 ^ 3 * 5 ^ N) := by rw [pow_add, pow_add, pow_add]; ring
      _ = 2 ^ (N - 3) * 10 ^ v₅ * (8 * 5 ^ N) := by rw [← mul_pow]; norm_num
  have hcross : 25 * R * g * (kX * aX) ^ 2 * (U + S) =
      2 ^ (N - 3) * 10 ^ v₅ * (200 * R * (E + 1) * k * a) := by
    have hmul : (8 * 5 ^ N) * (25 * R * g * (kX * aX) ^ 2 * (U + S)) =
        (8 * 5 ^ N) * (2 ^ (N - 3) * 10 ^ v₅ * (200 * R * (E + 1) * k * a)) := by
      calc (8 * 5 ^ N) * (25 * R * g * (kX * aX) ^ 2 * (U + S))
          = 200 * R * (g * (5 ^ N * (kX * aX) ^ 2) * (U + S)) := by ring
        _ = 200 * R * (g * X ^ 2 * (U + S)) := by rw [← hX2_eq]
        _ = 200 * R * ((E + 1) * M * k * a) := by rw [hgX2_US]
        _ = 200 * R * ((E + 1) * (2 ^ (N - 3) * 10 ^ v₅ * (8 * 5 ^ N)) * k * a) := by rw [hM_eq]
        _ = (8 * 5 ^ N) * (2 ^ (N - 3) * 10 ^ v₅ * (200 * R * (E + 1) * k * a)) := by ring
    exact mul_left_cancel₀ (by positivity) hmul
  have hQ_rat : ((25 * R * g * (kX * aX) ^ 2 : ℕ) : ℚ) / ((2 ^ (N - 3) * 10 ^ v₅ : ℕ) : ℚ) =
      ((200 * R * (E + 1) * k * a : ℕ) : ℚ) / ((U + S : ℕ) : ℚ) := by
    have hd1 : ((2 ^ (N - 3) * 10 ^ v₅ : ℕ) : ℚ) ≠ 0 := by positivity
    have hd2 : ((U + S : ℕ) : ℚ) ≠ 0 := by positivity
    rw [div_eq_div_iff hd1 hd2]
    have hcross' : 25 * R * g * (kX * aX) ^ 2 * (U + S) = 200 * R * (E + 1) * k * a * (2 ^ (N - 3) * 10 ^ v₅) := by
      rw [hcross, mul_comm (2 ^ (N - 3) * 10 ^ v₅)]
    exact_mod_cast hcross'
  -- Strict inequality: Q > 1, i.e., 2^(N-3)*10^v₅ < 25*R*g*(kX*aX)^2
  have hS_lt_U : S < U := by
    have h1 : (S : ℤ) ^ 2 < (U : ℤ) ^ 2 := by
      have hpos : (0 : ℤ) < 2 * t * (t + 2) * k ^ 2 := by positivity
      linarith [hS_sq]
    by_contra hnot
    simp only [Nat.not_lt] at hnot
    have hle : (U : ℤ) ^ 2 ≤ (S : ℤ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hnot 2
    omega
  have hb_lt_a : b < a := by
    have hb_lt_E : b < E := lt_ten_pow_numDigits b
    have hE_le_a : E ≤ a := by
      have ha_lo := ten_pow_numDigits_sub_one_le h.1
      have hda : numDigits a = e + 1 := hdigits_a
      rw [hda] at ha_lo
      simpa [E] using ha_lo
    omega
  have hM_lt_10ka : M < 10 * k * a := by
    have hb3_ge : 10 ^ (m₃ - 1) ≤ b₃ := ten_pow_numDigits_sub_one_le h.2.2.2.2.2.1
    have hkb : k * b = b₃ := Nat.div_mul_cancel hb_dvd
    have hM_le_10kb : M ≤ 10 * (k * b) := by
      have h1 : M = 10 * 10 ^ (m₃ - 1) := by
        dsimp [M]; rw [← pow_succ', show m₃ - 1 + 1 = m₃ by omega]
      rw [h1, hkb]; exact Nat.mul_le_mul_left 10 hb3_ge
    have hlt : 10 * (k * b) < 10 * (k * a) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hb_lt_a hk_pos) (by decide)
    linarith
  have hUS_lt : U + S < 200 * R * (E + 1) * k * a := by
    have h1 : U + S < 2 * U := by omega
    have h2 : 2 * U < 20 * R * (E + 1) * M := by
      dsimp [U]
      have hRM : 0 < R * M := by positivity
      have hE_lt : 2 * (10 * E + 1) < 20 * (E + 1) := by omega
      calc 2 * ((10 * E + 1) * M * R) = 2 * (10 * E + 1) * (R * M) := by ring
        _ < 20 * (E + 1) * (R * M) := Nat.mul_lt_mul_of_pos_right hE_lt hRM
        _ = 20 * R * (E + 1) * M := by ring
    have h3 : 20 * R * (E + 1) * M < 200 * R * (E + 1) * k * a := by
      have hpos : 0 < 20 * R * (E + 1) := by positivity
      calc 20 * R * (E + 1) * M < 20 * R * (E + 1) * (10 * k * a) :=
            Nat.mul_lt_mul_of_pos_left hM_lt_10ka hpos
        _ = 200 * R * (E + 1) * k * a := by ring
    omega
  have hQ_gt1 : 2 ^ (N - 3) * 10 ^ v₅ < 25 * R * g * (kX * aX) ^ 2 := by
    by_contra hnot
    simp only [Nat.not_lt] at hnot
    have hle : 25 * R * g * (kX * aX) ^ 2 * (U + S) ≤ 2 ^ (N - 3) * 10 ^ v₅ * (U + S) :=
      Nat.mul_le_mul_right (U + S) hnot
    have hlt : 2 ^ (N - 3) * 10 ^ v₅ * (U + S) <
        2 ^ (N - 3) * 10 ^ v₅ * (200 * R * (E + 1) * k * a) :=
      Nat.mul_lt_mul_of_pos_left hUS_lt (by positivity)
    omega
  exact ⟨S, X, Y, kX, kY, aX, aY, hS_pos, hk0_split, haX_dvd_t0, hX_eq, hY_eq,
    hcross, hQ_rat, hQ_gt1⟩

/-! ### 5. Theorem P14 Part I(1)–(3): Global Rigidity for `δ_a = 1` (`a = 10^e + 1`) -/

set_option maxHeartbeats 600000 in
/-- **Theorem P14 Part I(1)–(3) (`δ_a = 1`, i.e., `a = 10^e + 1`)**:
For every Base-10 coprime proportional-prefix solution `IsSolution a a a₃ b b b₃`
with `a = 10 ^ numDigits b + 1`:
1. `a.factorization 2 = 0`, `a.factorization 5 = 0`, `m₃ = 3 * v₅`, `N = 2 * v₅`, `2 ≤ v₅`.
2. In the Case B square-splitting (`proportional_prefix_p11_universal_qr`):
   `kX = 1`, `kY = k₀`, `aY = k₀`, `k₀ ∣ q_B`, `g = t₀ / aX` (`= u₁`), and `g * aX = t₀`.
3. `g % 3 = 2`, `Nat.Coprime g 10`, and `11 ≤ g`. -/
theorem proportional_prefix_p14_delta_a_one {a a₃ b b₃ : ℕ} (h : IsSolution a a a₃ b b b₃)
    (ha : a = 10 ^ numDigits b + 1) :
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
    let M₂ := m₃ + s₃ - 1 + a.factorization 2
    let q_B := (5 ^ N * t₀ + 1) / 2 ^ M₂
    (a.factorization 2 = 0 ∧ a.factorization 5 = 0 ∧ m₃ = 3 * v₅ ∧ N = 2 * v₅ ∧ 2 ≤ v₅) ∧
    (∃ X Y kX kY aX aY W_pos W_neg : ℕ,
      let u₁ := t₀ / aX
      k₀ = kX * kY ∧ aX ∣ t₀ ∧ aY ∣ q_B ∧
      X = 5 ^ (N / 2) * kX * aX ∧ Y = 2 ^ (m₃ - 2 + a.factorization 2) * kY * aY ∧
      W_pos = u₁ * kY ^ 2 * aY ∧ W_neg = (q_B / aY) * kX ^ 2 * aX ∧
      kX = 1 ∧ kY = k₀ ∧ aY = k₀ ∧ k₀ ∣ q_B ∧ g = u₁ ∧ g * aX = t₀) ∧
    (g % 3 = 2 ∧ Nat.Coprime g 10 ∧ 11 ≤ g) := by
  set e := numDigits b
  set m₃ := numDigits b₃
  set n₃ := numDigits a₃
  set s₃ := n₃ - m₃
  set k := b₃ / b
  set v₅ := k.factorization 5
  set k₀ := k / (2 ^ (m₃ - 1) * 5 ^ v₅)
  set E := 10 ^ e
  set t₀ := (E + 1) / k₀
  set N := m₃ - v₅
  set g := Nat.gcd a a₃
  set a_red := a / g
  set M₂ := m₃ + s₃ - 1 + a.factorization 2
  set q_B := (5 ^ N * t₀ + 1) / 2 ^ M₂
  set a_prime := a_red / (2 ^ a.factorization 2 * 5 ^ ((m₃ - 3 * v₅) / 2))
  have ⟨he_ge3, _⟩ := proportional_prefix_odd_e_ge_three h
  change 3 ≤ e at he_ge3
  obtain ⟨hb_dvd, _, _⟩ := proportional_prefix_b_dvd_b3 h
  have ⟨_, _, _, _, _, _, ⟨_, hv5_le, _⟩, _, _, _, _, _⟩ :=
    proportional_prefix_padic_and_odd_k_mod4 h
  change 3 * v₅ ≤ m₃ at hv5_le
  have ⟨⟨hk_eq, hk0_t0, _, hN_ge4, _, _, _, _, hk0_ge7, _⟩,
    ⟨_, hv5_ared_exact, _, _⟩, _, ⟨_, _, _, _, hqB_mul, _⟩⟩ := proportional_prefix_caseB_locks h
  change k = 2 ^ (m₃ - 1) * 5 ^ v₅ * k₀ at hk_eq
  change k₀ * t₀ = E + 1 at hk0_t0
  change 4 ≤ N at hN_ge4
  change 7 ≤ k₀ at hk0_ge7
  change 2 * a_red.factorization 5 = m₃ - 3 * v₅ at hv5_ared_exact
  change 2 ^ M₂ * q_B = 5 ^ N * t₀ + 1 at hqB_mul
  have ⟨_, _, ha_red_ne2, _⟩ := proportional_prefix_p12_mod3_lock h
  change a_red % 3 ≠ 2 at ha_red_ne2
  obtain ⟨X, Y, kX, kY, aX, aY, W_pos, W_neg,
    ⟨_, _, _, _, _, ha_red_eq, _, hk0_split, hap_split, hcop_kXaX_kYaY,
      hX_eq, hY_eq, haX_dvd_t0, haY_dvd_qB, hu1_mul, _, hWpos_eq, hWneg_eq, _, _⟩,
    _, _, _, _⟩ := proportional_prefix_p11_universal_qr h
  change a_red = 2 ^ a.factorization 2 * 5 ^ ((m₃ - 3 * v₅) / 2) * a_prime at ha_red_eq
  change k₀ = kX * kY at hk0_split
  change a_prime = aX * aY at hap_split
  change X = 5 ^ (N / 2) * kX * aX at hX_eq
  change Y = 2 ^ (m₃ - 2 + a.factorization 2) * kY * aY at hY_eq
  change aX ∣ t₀ at haX_dvd_t0
  change aY ∣ q_B at haY_dvd_qB
  set u₁ := t₀ / aX
  change u₁ * aX = t₀ at hu1_mul
  change W_pos = u₁ * kY ^ 2 * aY at hWpos_eq
  change W_neg = (q_B / aY) * kX ^ 2 * aX at hWneg_eq
  -- (1) v₂(a) = v₅(a) = 0, m₃ = 3*v₅, N = 2*v₅, 2 ≤ v₅
  have h2_not_a : ¬ 2 ∣ a := by
    rw [ha]
    have h2E : 2 ∣ E := dvd_trans (by decide : 2 ∣ 10) (dvd_pow_self 10 (by omega))
    rcases h2E with ⟨r, hr⟩; rw [hr]; omega
  have h5_not_a : ¬ 5 ∣ a := by
    rw [ha]
    have h5E : 5 ∣ E := dvd_trans (by decide : 5 ∣ 10) (dvd_pow_self 10 (by omega))
    rcases h5E with ⟨r, hr⟩; rw [hr]; omega
  have hv2_a : a.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2_not_a
  have hv5_a : a.factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd h5_not_a
  have h5_not_ared : ¬ 5 ∣ a_red := fun h5 => h5_not_a (dvd_trans h5 (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left a a₃)))
  have hv5_ared : a_red.factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd h5_not_ared
  have hm3_eq : m₃ = 3 * v₅ := by omega
  have hN_eq : N = 2 * v₅ := by omega
  have hv5_ge2 : 2 ≤ v₅ := by omega
  -- (2) kX = 1, kY = k₀, aY = k₀, k₀ ∣ q_B, g = u₁, g * aX = t₀
  have ha_eq_gaXaY : a = g * aX * aY := by
    have hga : g * a_red = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a a₃)
    have hared_eq : a_red = aX * aY := by
      rw [ha_red_eq, hv2_a, show (m₃ - 3 * v₅) / 2 = 0 by omega, hap_split]
      simp
    rw [← hga, hared_eq]; ring
  have haX_pos : 0 < aX := by
    by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0
    rw [h0, mul_zero, zero_mul] at ha_eq_gaXaY
    have := h.1; omega
  have hgaY_eq : g * aY = kX * kY * u₁ := by
    have h1 : (g * aY) * aX = (kX * kY * u₁) * aX := by
      calc (g * aY) * aX = g * aX * aY := by ring
        _ = a := ha_eq_gaXaY.symm
        _ = E + 1 := ha
        _ = k₀ * t₀ := hk0_t0.symm
        _ = (kX * kY) * (u₁ * aX) := by rw [hk0_split, hu1_mul]
        _ = (kX * kY * u₁) * aX := by ring
    exact mul_right_cancel₀ (Nat.ne_of_gt haX_pos) h1
  have hcop_a3_b3 : Nat.Coprime a₃ b₃ := h.2.2.2.2.2.2.2.2.1
  have hk0_dvd_k : k₀ ∣ k := by rw [hk_eq]; exact dvd_mul_left k₀ _
  have hk_dvd_b3 : k ∣ b₃ := ⟨b, (Nat.div_mul_cancel hb_dvd).symm⟩
  have hk0_dvd_b3 : k₀ ∣ b₃ := dvd_trans hk0_dvd_k hk_dvd_b3
  have hcop_k0_g : Nat.Coprime k₀ g :=
    (hcop_a3_b3.symm.coprime_dvd_left hk0_dvd_b3).coprime_dvd_right (Nat.gcd_dvd_right a a₃)
  have hcop_kX_g : Nat.Coprime kX g := hcop_k0_g.coprime_dvd_left ⟨kY, hk0_split⟩
  have hcop_kX_aY : Nat.Coprime kX aY :=
    (hcop_kXaX_kYaY.coprime_dvd_left (dvd_mul_right kX aX)).coprime_dvd_right (dvd_mul_left aY kY)
  have hkX_eq1 : kX = 1 := by
    have hd : kX ∣ g * aY := by rw [hgaY_eq]; exact ⟨kY * u₁, by ring⟩
    have hcop : Nat.Coprime kX (g * aY) := hcop_kX_g.mul_right hcop_kX_aY
    have h1 : kX ∣ Nat.gcd kX (g * aY) := Nat.dvd_gcd (dvd_refl kX) hd
    rw [hcop.gcd_eq_one] at h1
    exact Nat.eq_one_of_dvd_one h1
  have hkY_eq : kY = k₀ := by rw [hk0_split, hkX_eq1, one_mul]
  have hgaY_eq' : g * aY = k₀ * u₁ := by rw [hgaY_eq, hkX_eq1, hkY_eq, one_mul]
  have hcop_qB_t0 : Nat.Coprime q_B t₀ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd q_B t₀
    have hd1 : d ∣ 2 ^ M₂ * q_B := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
    have hd2 : d ∣ 5 ^ N * t₀ := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
    rw [hqB_mul] at hd1
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hd2).mp hd1)
  have hcop_aY_u1 : Nat.Coprime aY u₁ :=
    (hcop_qB_t0.coprime_dvd_left haY_dvd_qB).coprime_dvd_right ⟨aX, hu1_mul.symm⟩
  have haY_eq : aY = k₀ := by
    apply Nat.dvd_antisymm
    · have hd : aY ∣ k₀ * u₁ := ⟨g, by rw [← hgaY_eq', mul_comm]⟩
      exact hcop_aY_u1.dvd_of_dvd_mul_right hd
    · have hd : k₀ ∣ g * aY := ⟨u₁, hgaY_eq'⟩
      exact hcop_k0_g.dvd_of_dvd_mul_left hd
  have hk0_dvd_qB : k₀ ∣ q_B := haY_eq ▸ haY_dvd_qB
  have hg_eq_u1 : g = u₁ := by
    have h1 : g * k₀ = u₁ * k₀ := by
      calc g * k₀ = g * aY := by rw [haY_eq]
        _ = k₀ * u₁ := hgaY_eq'
        _ = u₁ * k₀ := mul_comm _ _
    exact mul_right_cancel₀ (by omega) h1
  have hgaX_eq : g * aX = t₀ := by rw [hg_eq_u1, hu1_mul]
  -- (3) g % 3 = 2, Coprime g 10, 11 ≤ g
  have ha_mod3 : a % 3 = 2 := by rw [ha]; exact pp11_pow10_mod3 e
  have hga : g * a_red = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a a₃)
  have hared_not3 : ¬ 3 ∣ a_red := by
    intro h3; rcases h3 with ⟨r, hr⟩
    have : a % 3 = 0 := by rw [← hga, hr, show g * (3 * r) = 3 * (g * r) by ring]; omega
    omega
  have hared_mod3 : a_red % 3 = 1 := by omega
  have hg_mod3 : g % 3 = 2 := by
    have hm := congrArg (· % 3) hga
    rw [Nat.mul_mod, hared_mod3, mul_one, Nat.mod_mod, ha_mod3] at hm
    exact hm
  have hcop_g_10 : Nat.Coprime g 10 := by
    have hcop_a_10 : Nat.Coprime a 10 := by
      have h2 : Nat.Coprime a 2 := ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr h2_not_a).symm
      have h5 : Nat.Coprime a 5 := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5_not_a).symm
      exact h2.mul_right h5
    exact hcop_a_10.coprime_dvd_left (Nat.gcd_dvd_left a a₃)
  have hg_ge11 : 11 ≤ g := by
    have hg_not2 : ¬ 2 ∣ g := fun h2 => h2_not_a (dvd_trans h2 (Nat.gcd_dvd_left a a₃))
    have hg_not5 : ¬ 5 ∣ g := fun h5 => h5_not_a (dvd_trans h5 (Nat.gcd_dvd_left a a₃))
    omega
  exact ⟨⟨hv2_a, hv5_a, hm3_eq, hN_eq, hv5_ge2⟩,
    ⟨X, Y, kX, kY, aX, aY, W_pos, W_neg,
      hk0_split, haX_dvd_t0, haY_dvd_qB, hX_eq, hY_eq, hWpos_eq, hWneg_eq,
      hkX_eq1, hkY_eq, haY_eq, hk0_dvd_qB, hg_eq_u1, hgaX_eq⟩,
    ⟨hg_mod3, hcop_g_10, hg_ge11⟩⟩

/-! ### Section 6: Theorem P15(1)–(3) — Exact Discriminant `isqrt`, `S̃ ≡ 3 (mod 4)`, and Pell-Norm -/

private lemma pp15_pow5_mod4 (n : ℕ) : 5 ^ n % 4 = 1 := by
  induction n with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma pp15_odd_of_even_add_eq_odd {a b c : ℕ} (h : b = 2 * c + a) (hb : Odd b) : Odd a := by
  rcases hb with ⟨d, rfl⟩
  exact ⟨d - c, by omega⟩

private lemma pp15_odd_of_add_odd_eq_even {a b c : ℕ} (h : a + b = 2 * c) (hb : Odd b) : Odd a := by
  rcases hb with ⟨d, rfl⟩
  exact ⟨c - d - 1, by omega⟩

set_option maxHeartbeats 800000 in
/-- **Theorem P15(1)–(3)** (`docs/PROPORTIONAL_PREFIX.md`):
Exact discriminant `isqrt` equality, exact 2-adic valuation `2^s₃ ‖ Y₀` and sign lock
`S̃ ≡ -5^(N/2+s₃) (mod 8)` / `S̃ ≡ 3 (mod 4)`, and the general-`R` completing-the-square
and `s₃ = 0` Pell-norm identities. -/
theorem proportional_prefix_p15_discriminant_and_pell
    {a a₃ b b₃ : ℕ} (h : IsSolution a a a₃ b b b₃) :
    let e := numDigits b
    let m₃ := numDigits b₃
    let s₃ := numDigits a₃ - numDigits b₃
    let k := b₃ / b
    let v₅ := k.factorization 5
    let k₀ := k / (2 ^ (m₃ - 1) * 5 ^ v₅)
    let E : ℕ := 10 ^ e
    let M : ℕ := 10 ^ m₃
    let R : ℕ := 10 ^ s₃
    let N := m₃ - v₅
    let M₂ := m₃ + s₃ - 1 + a.factorization 2
    let L₂ := m₃ - s₃ - 2 + a.factorization 2
    let D₀ := R ^ 2 * (10 * E + 1) ^ 2 - 2 * (E + 1) ^ 2
    let Y₀ := Nat.sqrt (5 ^ N * D₀)
    let S_tilde := Y₀ / 2 ^ s₃
    (Y₀ ^ 2 + 2 * k₀ * (E + 1) = 5 ^ N * D₀ ∧
     0 < Y₀ ∧
     ∃ S : ℕ, 0 < S ∧
       (S : ℤ) ^ 2 = (M : ℤ) ^ 2 * ((R : ℤ) ^ 2 * (10 * E + 1) ^ 2 - 2 * (E + 1) ^ 2) -
         4 * (k : ℤ) * (E + 1) * M ∧
       S = 2 ^ m₃ * 5 ^ ((m₃ + v₅) / 2) * Y₀) ∧
    (Y₀.factorization 2 = s₃ ∧
     Odd S_tilde ∧
     2 ^ s₃ * S_tilde = Y₀ ∧
     (∃ W_pos W_neg : ℕ, 0 < W_pos ∧ 0 < W_neg ∧ Odd W_neg ∧
       S_tilde + W_neg = 2 ^ L₂ * W_pos ∧
       S_tilde + 5 ^ (N / 2 + s₃) * (10 * E + 1) = 2 ^ (M₂ - 2 * s₃) * W_pos) ∧
     S_tilde % 8 = (8 - 5 ^ (N / 2 + s₃) % 8) % 8 ∧
     S_tilde % 4 = 3) ∧
    ((50 * R ^ 2 - 1) * D₀ + 81 * R ^ 2 =
       2 * ((50 * R ^ 2 - 1) * E + (5 * R ^ 2 - 1)) ^ 2 ∧
     (s₃ = 0 →
       ((7 * Y₀ : ℕ) : ℤ) ^ 2 - 2 * ((5 ^ (N / 2) * (49 * E + 4) : ℕ) : ℤ) ^ 2 =
         -(((81 * 5 ^ N + 98 * k₀ * (E + 1) : ℕ) : ℤ)))) := by
  intro e m₃ s₃ k v₅ k₀ E M R N M₂ L₂ D₀ Y₀ S_tilde
  set t₀ := (E + 1) / k₀
  set H := sphereH a a a₃ b b b₃
  set t := (E + 1) * M / k
  set U := (10 * E + 1) * M * R
  set g := Nat.gcd a a₃
  set a_red := a / g
  set q_B := (5 ^ N * t₀ + 1) / 2 ^ M₂
  obtain ⟨_, hk_dvd, _⟩ := proportional_prefix_b_dvd_b3 h
  have ⟨_, hm₃_ge, hs3_lt, _, _, _, ⟨_, hv5_le, _⟩, _, _, _, _, _⟩ :=
    proportional_prefix_padic_and_odd_k_mod4 h
  have ⟨he_ge3, _⟩ := proportional_prefix_odd_e_ge_three h
  have ⟨⟨hk_eq, hk0_t0, hev_N, hN_ge4, _, hk0_mod8, ht0_mod8, _, hk0_ge7, ht0_ge7⟩,
    _, ⟨_, hEk0_247, _, _, _, _⟩, _⟩ := proportional_prefix_caseB_locks h
  change e + 3 ≤ m₃ at hm₃_ge
  change 2 * s₃ < e at hs3_lt
  change 3 * v₅ ≤ m₃ at hv5_le
  change 3 ≤ e at he_ge3
  change k = 2 ^ (m₃ - 1) * 5 ^ v₅ * k₀ at hk_eq
  change k₀ * t₀ = E + 1 at hk0_t0
  change Even N at hev_N
  change 4 ≤ N at hN_ge4
  change k₀ % 8 = 7 at hk0_mod8
  change t₀ % 8 = 7 at ht0_mod8
  change 7 ≤ k₀ at hk0_ge7
  change 7 ≤ t₀ at ht0_ge7
  change 247 * (E * k₀) < 250 * 5 ^ (N - 1) at hEk0_247
  obtain ⟨⟨S, hS_pos, _, hS_sqD, hH_eq_S, ha3_eq_S, _⟩, ⟨hg_Ha3, _, _, _, _, _, _⟩, _⟩ :=
    proportional_prefix_lemma_P0 h
  change (S : ℤ) ^ 2 = (M : ℤ) ^ 2 * ((R : ℤ) ^ 2 * (10 * E + 1) ^ 2 - 2 * (E + 1) ^ 2) -
    4 * (k : ℤ) * (E + 1) * M at hS_sqD
  change t * (t + 2) * H = ((t + 1) * U + S) * a at hH_eq_S
  change t * (t + 2) * a₃ = (U + (t + 1) * S) * a at ha3_eq_S
  change Nat.gcd H a₃ = g at hg_Ha3
  obtain ⟨X, Y, kX, kY, aX, aY, W_pos, W_neg,
    ⟨_, _, _, hH_sum, _, ha_red_eq, _, hk0_split, hap_split, _, _, hY_eq,
      haX_dvd_t0, haY_dvd_qB, hu1_mul, hu2_mul, hWpos_eq, hWneg_eq, _, hW_lin⟩,
    _, _, _, _⟩ := proportional_prefix_p11_universal_qr h
  change H / g + a₃ / g = 4 * Y ^ 2 at hH_sum
  change a_red = 2 ^ a.factorization 2 * 5 ^ ((m₃ - 3 * v₅) / 2) *
    (a_red / (2 ^ a.factorization 2 * 5 ^ ((m₃ - 3 * v₅) / 2))) at ha_red_eq
  change k₀ = kX * kY at hk0_split
  change a_red / (2 ^ a.factorization 2 * 5 ^ ((m₃ - 3 * v₅) / 2)) = aX * aY at hap_split
  change Y = 2 ^ (m₃ - 2 + a.factorization 2) * kY * aY at hY_eq
  change aX ∣ t₀ at haX_dvd_t0
  change aY ∣ q_B at haY_dvd_qB
  set u₁ := t₀ / aX
  set u₂ := q_B / aY
  change u₁ * aX = t₀ at hu1_mul
  change u₂ * aY = q_B at hu2_mul
  change W_pos = u₁ * kY ^ 2 * aY at hWpos_eq
  change W_neg = u₂ * kX ^ 2 * aX at hWneg_eq
  change 5 ^ (N / 2 + s₃) * (10 * E + 1) = 2 ^ L₂ * W_pos + W_neg at hW_lin
  -- Basic inequalities & arithmetic
  have hE_ge : 1000 ≤ E := by
    have : 10 ^ 3 ≤ 10 ^ e := Nat.pow_le_pow_right (by decide) he_ge3
    simpa [E] using this
  have hR_ge1 : 1 ≤ R := Nat.one_le_pow _ _ (by decide)
  have hR2_ge1 : 1 ≤ R ^ 2 := Nat.one_le_pow 2 R (by omega)
  have hD0_sub : 2 * (E + 1) ^ 2 ≤ R ^ 2 * (10 * E + 1) ^ 2 := by
    have h2 : 2 * (E + 1) ^ 2 ≤ (10 * E + 1) ^ 2 := by nlinarith only [hE_ge]
    calc 2 * (E + 1) ^ 2 ≤ 1 * (10 * E + 1) ^ 2 := by simpa using h2
      _ ≤ R ^ 2 * (10 * E + 1) ^ 2 := Nat.mul_le_mul_right _ hR2_ge1
  have hD0_cast : (D₀ : ℤ) = (R : ℤ) ^ 2 * (10 * E + 1) ^ 2 - 2 * (E + 1) ^ 2 := by
    dsimp [D₀]
    rw [Nat.cast_sub hD0_sub]
    push_cast
    ring
  have hD0_ge : 98 * E ^ 2 ≤ D₀ := by
    have h2 : 98 * E ^ 2 + 2 * (E + 1) ^ 2 ≤ (10 * E + 1) ^ 2 := by nlinarith only [hE_ge]
    have h3 : 98 * E ^ 2 + 2 * (E + 1) ^ 2 ≤ R ^ 2 * (10 * E + 1) ^ 2 :=
      calc 98 * E ^ 2 + 2 * (E + 1) ^ 2 ≤ 1 * (10 * E + 1) ^ 2 := by simpa using h2
        _ ≤ R ^ 2 * (10 * E + 1) ^ 2 := Nat.mul_le_mul_right _ hR2_ge1
    dsimp [D₀]; omega
  -- Part (1): Y₀' = S / (2^m₃ * 5^((m₃ + v₅)/2)) satisfies Y₀'^2 + 2*k₀*(E+1) = 5^N * D₀ and Y₀' = Y₀
  have hm3v5_ev : 2 * ((m₃ + v₅) / 2) = m₃ + v₅ := by
    rcases hev_N with ⟨r, hr⟩; omega
  have h2h5_add_N : 2 * ((m₃ + v₅) / 2) + N = 2 * m₃ := by omega
  set scale := 2 ^ m₃ * 5 ^ ((m₃ + v₅) / 2)
  have hscale_pos : 0 < scale := by positivity
  have hM_sq_eq : M ^ 2 = scale ^ 2 * 5 ^ N := by
    have hM25 : M = 2 ^ m₃ * 5 ^ m₃ := by dsimp [M]; rw [← mul_pow]; rfl
    calc M ^ 2 = (2 ^ m₃) ^ 2 * 5 ^ (2 * m₃) := by
          rw [hM25, mul_pow, show (5 ^ m₃) ^ 2 = 5 ^ (2 * m₃) by rw [← pow_mul, mul_comm]]
      _ = (2 ^ m₃) ^ 2 * (5 ^ (2 * ((m₃ + v₅) / 2)) * 5 ^ N) := by rw [← h2h5_add_N, pow_add]
      _ = (2 ^ m₃ * 5 ^ ((m₃ + v₅) / 2)) ^ 2 * 5 ^ N := by
          rw [mul_pow, show (5 ^ ((m₃ + v₅) / 2)) ^ 2 = 5 ^ (2 * ((m₃ + v₅) / 2)) by
            rw [← pow_mul, mul_comm]]
          ring
  have h4kM_eq : 4 * k * (E + 1) * M = scale ^ 2 * (2 * k₀ * (E + 1)) := by
    have hM25 : M = 2 ^ m₃ * 5 ^ m₃ := by dsimp [M]; rw [← mul_pow]; rfl
    have h2pow : 4 * 2 ^ (m₃ - 1) * 2 ^ m₃ = (2 ^ m₃) ^ 2 * 2 := by
      have hm3_1 : m₃ - 1 + 1 = m₃ := by omega
      calc 4 * 2 ^ (m₃ - 1) * 2 ^ m₃ = 2 * (2 ^ (m₃ - 1) * 2) * 2 ^ m₃ := by ring
        _ = 2 * 2 ^ m₃ * 2 ^ m₃ := by rw [← pow_succ, hm3_1]
        _ = (2 ^ m₃) ^ 2 * 2 := by ring
    have h5pow : 5 ^ v₅ * 5 ^ m₃ = (5 ^ ((m₃ + v₅) / 2)) ^ 2 := by
      rw [← pow_add, ← pow_mul, mul_comm ((m₃ + v₅) / 2) 2, hm3v5_ev, add_comm]
    calc 4 * k * (E + 1) * M
        = 4 * (2 ^ (m₃ - 1) * 5 ^ v₅ * k₀) * (E + 1) * (2 ^ m₃ * 5 ^ m₃) := by rw [hk_eq, hM25]
      _ = (4 * 2 ^ (m₃ - 1) * 2 ^ m₃) * (5 ^ v₅ * 5 ^ m₃) * (k₀ * (E + 1)) := by ring
      _ = ((2 ^ m₃) ^ 2 * 2) * (5 ^ ((m₃ + v₅) / 2)) ^ 2 * (k₀ * (E + 1)) := by rw [h2pow, h5pow]
      _ = (2 ^ m₃ * 5 ^ ((m₃ + v₅) / 2)) ^ 2 * (2 * k₀ * (E + 1)) := by rw [mul_pow]; ring
  have hS_nat_eq : S ^ 2 + scale ^ 2 * (2 * k₀ * (E + 1)) = scale ^ 2 * (5 ^ N * D₀) := by
    have hZ : (S : ℤ) ^ 2 + (4 * k * (E + 1) * M : ℕ) = (M ^ 2 * D₀ : ℕ) := by
      push_cast
      rw [hD0_cast]
      linarith only [hS_sqD]
    have hN : S ^ 2 + 4 * k * (E + 1) * M = M ^ 2 * D₀ := by exact_mod_cast hZ
    rw [h4kM_eq, hM_sq_eq] at hN
    linarith only [hN]
  have hscale_dvd_S : scale ∣ S := by
    have hsq_dvd : scale ^ 2 ∣ S ^ 2 := by
      refine ⟨5 ^ N * D₀ - 2 * k₀ * (E + 1), ?_⟩
      have hle : 2 * k₀ * (E + 1) ≤ 5 ^ N * D₀ := by
        have h1 : scale ^ 2 * (2 * k₀ * (E + 1)) ≤ scale ^ 2 * (5 ^ N * D₀) := by omega
        exact Nat.le_of_mul_le_mul_left h1 (by positivity)
      rw [Nat.mul_sub_left_distrib]; omega
    exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hsq_dvd
  set Y₀' := S / scale
  have hS_eq_Y0' : S = scale * Y₀' := (Nat.mul_div_cancel' hscale_dvd_S).symm
  have hY0'_pos : 0 < Y₀' := by
    by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0
    rw [h0, mul_zero] at hS_eq_Y0'; omega
  have hY0'_sq : Y₀' ^ 2 + 2 * k₀ * (E + 1) = 5 ^ N * D₀ := by
    have h1 : scale ^ 2 * (Y₀' ^ 2 + 2 * k₀ * (E + 1)) = scale ^ 2 * (5 ^ N * D₀) := by
      calc scale ^ 2 * (Y₀' ^ 2 + 2 * k₀ * (E + 1))
          = (scale * Y₀') ^ 2 + scale ^ 2 * (2 * k₀ * (E + 1)) := by rw [mul_pow]; ring
        _ = S ^ 2 + scale ^ 2 * (2 * k₀ * (E + 1)) := by rw [← hS_eq_Y0']
        _ = scale ^ 2 * (5 ^ N * D₀) := hS_nat_eq
    exact mul_left_cancel₀ (by positivity) h1
  -- Prove Y₀' = Y₀ (= Nat.sqrt (5^N * D₀))
  have hEk0_lt_5N : E * k₀ < 5 ^ N := by
    have h5N : 5 * 5 ^ (N - 1) = 5 ^ N := by
      rw [← pow_succ', show N - 1 + 1 = N by omega]
    have h1 : 247 * 5 * (E * k₀) < 250 * (5 * 5 ^ (N - 1)) := by omega
    rw [h5N] at h1; omega
  have hk0_le_E : k₀ ≤ E := by
    have h7k : 7 * k₀ ≤ E + 1 := by
      calc 7 * k₀ ≤ t₀ * k₀ := Nat.mul_le_mul_right k₀ ht0_ge7
        _ = E + 1 := by rw [mul_comm, hk0_t0]
    omega
  have hquad_lt : k₀ ^ 2 * (E + 1) ^ 2 + 2 * k₀ * (E + 1) < 5 ^ N * D₀ := by
    have hinner : k₀ * (E + 1) ^ 2 + 2 * (E + 1) ≤ E * D₀ := by
      have h1 : k₀ * (E + 1) ^ 2 ≤ E * (2 * E) ^ 2 :=
        Nat.mul_le_mul hk0_le_E (Nat.pow_le_pow_left (by omega) 2)
      have hE2 : 1000 * E ≤ E ^ 2 := by nlinarith only [hE_ge]
      have h2 : 2 * (E + 1) ≤ E ^ 3 := by nlinarith only [hE_ge, hE2]
      have h3 : 98 * E ^ 3 ≤ E * D₀ := by
        calc 98 * E ^ 3 = E * (98 * E ^ 2) := by ring
          _ ≤ E * D₀ := Nat.mul_le_mul_left E hD0_ge
      nlinarith only [h1, h2, h3]
    have hD0_pos : 0 < D₀ := by nlinarith only [hD0_ge, hE_ge]
    have hE_mul : E * (k₀ ^ 2 * (E + 1) ^ 2 + 2 * k₀ * (E + 1)) < E * (5 ^ N * D₀) := by
      calc E * (k₀ ^ 2 * (E + 1) ^ 2 + 2 * k₀ * (E + 1))
          = (E * k₀) * (k₀ * (E + 1) ^ 2 + 2 * (E + 1)) := by ring
        _ ≤ (E * k₀) * (E * D₀) := Nat.mul_le_mul_left _ hinner
        _ < 5 ^ N * (E * D₀) := Nat.mul_lt_mul_of_pos_right hEk0_lt_5N (Nat.mul_pos (by omega) hD0_pos)
        _ = E * (5 ^ N * D₀) := by ring
    exact Nat.lt_of_mul_lt_mul_left hE_mul
  have hY0'_eq_Y0 : Y₀' = Y₀ := by
    apply Nat.eq_sqrt.mpr
    refine ⟨by rw [← sq]; omega, ?_⟩
    rw [← sq]
    have hsq_lt : (k₀ * (E + 1)) ^ 2 < Y₀' ^ 2 := by
      have h0 : (k₀ * (E + 1)) ^ 2 = k₀ ^ 2 * (E + 1) ^ 2 := by ring
      linarith only [h0, hY0'_sq, hquad_lt]
    have hkE_lt_Y0' : k₀ * (E + 1) < Y₀' := by
      by_contra hnot; simp only [Nat.not_lt] at hnot
      have := Nat.pow_le_pow_left hnot 2; omega
    have h1 : (Y₀' + 1) ^ 2 = Y₀' ^ 2 + 2 * Y₀' + 1 := by ring
    linarith only [hY0'_sq, hkE_lt_Y0', h1]
  have hY0_sq : Y₀ ^ 2 + 2 * k₀ * (E + 1) = 5 ^ N * D₀ := hY0'_eq_Y0 ▸ hY0'_sq
  have hY0_pos : 0 < Y₀ := hY0'_eq_Y0 ▸ hY0'_pos
  have hS_eq_Y0 : S = scale * Y₀ := hY0'_eq_Y0 ▸ hS_eq_Y0'
  -- Part (2): U + S = 2^(m₃ + s₃ + 1) * 5^((m₃ + v₅)/2) * (2^L₂ * W_pos)
  have hk_pos : 0 < k := by rw [hk_eq]; positivity
  have ht_eq : t = 2 * 5 ^ N * t₀ := by
    have hmul : k * (2 * 5 ^ N * t₀) = (E + 1) * M := by
      have hm3_1 : m₃ - 1 + 1 = m₃ := by omega
      have h5m : v₅ + N = m₃ := by omega
      calc k * (2 * 5 ^ N * t₀)
          = (2 ^ (m₃ - 1) * 5 ^ v₅ * k₀) * (2 * 5 ^ N * t₀) := by rw [hk_eq]
        _ = (k₀ * t₀) * ((2 ^ (m₃ - 1) * 2) * (5 ^ v₅ * 5 ^ N)) := by ring
        _ = (E + 1) * (2 ^ m₃ * 5 ^ m₃) := by
            rw [hk0_t0, ← pow_succ, hm3_1, ← pow_add, h5m]
        _ = (E + 1) * M := by rw [← mul_pow]; norm_num [M]
    dsimp [t]; rw [← hmul, Nat.mul_div_cancel_left _ hk_pos]
  have ht_H_add_a3 : t * (4 * Y ^ 2) = (U + S) * a_red := by
    have hsum_eq : t * (t + 2) * (H + a₃) = (t + 2) * (U + S) * a := by
      calc t * (t + 2) * (H + a₃) = t * (t + 2) * H + t * (t + 2) * a₃ := by ring
        _ = ((t + 1) * U + S) * a + (U + (t + 1) * S) * a := by rw [hH_eq_S, ha3_eq_S]
        _ = (t + 2) * (U + S) * a := by ring
    have hcancel_t2 : t * (H + a₃) = (U + S) * a := by
      have h1 : (t + 2) * (t * (H + a₃)) = (t + 2) * ((U + S) * a) := by linarith [hsum_eq]
      exact mul_left_cancel₀ (by omega) h1
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left a₃ h.1
    have hHa3_g : H + a₃ = g * (4 * Y ^ 2) := by
      have hH_g : g * (H / g) = H := Nat.mul_div_cancel' (hg_Ha3 ▸ Nat.gcd_dvd_left H a₃)
      have ha3_g : g * (a₃ / g) = a₃ := Nat.mul_div_cancel' (hg_Ha3 ▸ Nat.gcd_dvd_right H a₃)
      calc H + a₃ = g * (H / g) + g * (a₃ / g) := by rw [hH_g, ha3_g]
        _ = g * (H / g + a₃ / g) := by ring
        _ = g * (4 * Y ^ 2) := by rw [hH_sum]
    have ha_g : a = g * a_red := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a a₃)).symm
    have h1 : g * (t * (4 * Y ^ 2)) = g * ((U + S) * a_red) := by
      calc g * (t * (4 * Y ^ 2)) = t * (g * (4 * Y ^ 2)) := by ring
        _ = t * (H + a₃) := by rw [← hHa3_g]
        _ = (U + S) * a := hcancel_t2
        _ = g * ((U + S) * a_red) := by rw [ha_g]; ring
    exact mul_left_cancel₀ (by omega) h1
  have hUS_eq : U + S = 2 ^ (m₃ + s₃ + 1) * 5 ^ ((m₃ + v₅) / 2) * (2 ^ L₂ * W_pos) := by
    have ha_red_pos : 0 < a_red := Nat.div_pos (Nat.le_of_dvd h.1 (Nat.gcd_dvd_left a a₃))
      (Nat.gcd_pos_of_pos_left a₃ h.1)
    have hared_fac : a_red = 2 ^ a.factorization 2 * 5 ^ ((m₃ - 3 * v₅) / 2) * (aX * aY) := by
      rw [ha_red_eq, hap_split]
    have h2exp : 3 + 2 * (m₃ - 2 + a.factorization 2) =
        (m₃ + s₃ + 1) + L₂ + a.factorization 2 := by
      dsimp [L₂]; omega
    have h5exp : N = (m₃ + v₅) / 2 + (m₃ - 3 * v₅) / 2 := by
      rcases hev_N with ⟨r, hr⟩; omega
    have hmul : (U + S) * a_red =
        (2 ^ (m₃ + s₃ + 1) * 5 ^ ((m₃ + v₅) / 2) * (2 ^ L₂ * W_pos)) * a_red := by
      rw [← ht_H_add_a3, ht_eq, ← hu1_mul, hY_eq, hWpos_eq, hared_fac]
      have h2side : 2 * 4 * (2 ^ (m₃ - 2 + a.factorization 2)) ^ 2 =
          2 ^ (m₃ + s₃ + 1) * 2 ^ L₂ * 2 ^ a.factorization 2 := by
        calc 2 * 4 * (2 ^ (m₃ - 2 + a.factorization 2)) ^ 2
            = 2 ^ 3 * 2 ^ (2 * (m₃ - 2 + a.factorization 2)) := by
              rw [← pow_mul, mul_comm (m₃ - 2 + a.factorization 2) 2]; norm_num
          _ = 2 ^ (3 + 2 * (m₃ - 2 + a.factorization 2)) := by rw [← pow_add]
          _ = 2 ^ ((m₃ + s₃ + 1) + L₂ + a.factorization 2) := by rw [h2exp]
          _ = 2 ^ (m₃ + s₃ + 1) * 2 ^ L₂ * 2 ^ a.factorization 2 := by rw [pow_add, pow_add]
      have h5side : 5 ^ N = 5 ^ ((m₃ + v₅) / 2) * 5 ^ ((m₃ - 3 * v₅) / 2) := by
        rw [← pow_add, ← h5exp]
      calc 2 * 5 ^ N * (u₁ * aX) * (4 * (2 ^ (m₃ - 2 + a.factorization 2) * kY * aY) ^ 2)
          = (2 * 4 * (2 ^ (m₃ - 2 + a.factorization 2)) ^ 2) * 5 ^ N *
              (u₁ * kY ^ 2 * aY) * (aX * aY) := by ring
        _ = (2 ^ (m₃ + s₃ + 1) * 2 ^ L₂ * 2 ^ a.factorization 2) *
              (5 ^ ((m₃ + v₅) / 2) * 5 ^ ((m₃ - 3 * v₅) / 2)) *
              (u₁ * kY ^ 2 * aY) * (aX * aY) := by rw [h2side, h5side]
        _ = 2 ^ (m₃ + s₃ + 1) * 5 ^ ((m₃ + v₅) / 2) * (2 ^ L₂ * (u₁ * kY ^ 2 * aY)) *
              (2 ^ a.factorization 2 * 5 ^ ((m₃ - 3 * v₅) / 2) * (aX * aY)) := by ring
    exact mul_right_cancel₀ (by omega) hmul
  have hU_eq : U = scale * (2 ^ s₃ * (5 ^ (N / 2 + s₃) * (10 * E + 1))) := by
    have hM25 : M = 2 ^ m₃ * 5 ^ m₃ := by dsimp [M]; rw [← mul_pow]; rfl
    have hR25 : R = 2 ^ s₃ * 5 ^ s₃ := by dsimp [R]; rw [← mul_pow]; rfl
    have h5U : (m₃ + v₅) / 2 + (N / 2 + s₃) = m₃ + s₃ := by
      rcases hev_N with ⟨r, hr⟩; omega
    calc U = (10 * E + 1) * (2 ^ m₃ * 5 ^ m₃) * (2 ^ s₃ * 5 ^ s₃) := by
          dsimp [U]; rw [hM25, hR25]
      _ = 2 ^ m₃ * (5 ^ (m₃ + s₃)) * (2 ^ s₃ * (10 * E + 1)) := by rw [pow_add]; ring
      _ = 2 ^ m₃ * (5 ^ ((m₃ + v₅) / 2) * 5 ^ (N / 2 + s₃)) * (2 ^ s₃ * (10 * E + 1)) := by
          rw [← pow_add, h5U]
      _ = scale * (2 ^ s₃ * (5 ^ (N / 2 + s₃) * (10 * E + 1))) := by dsimp [scale]; ring
  have h2s3_Y0_eq : 2 ^ s₃ * (5 ^ (N / 2 + s₃) * (10 * E + 1)) + Y₀ =
      2 ^ s₃ * (2 ^ (L₂ + 1) * W_pos) := by
    have h1 : scale * (2 ^ s₃ * (5 ^ (N / 2 + s₃) * (10 * E + 1)) + Y₀) =
        scale * (2 ^ s₃ * (2 ^ (L₂ + 1) * W_pos)) := by
      calc scale * (2 ^ s₃ * (5 ^ (N / 2 + s₃) * (10 * E + 1)) + Y₀)
          = U + S := by rw [hU_eq, hS_eq_Y0]; ring
        _ = 2 ^ (m₃ + s₃ + 1) * 5 ^ ((m₃ + v₅) / 2) * (2 ^ L₂ * W_pos) := hUS_eq
        _ = scale * (2 ^ s₃ * (2 ^ (L₂ + 1) * W_pos)) := by
            dsimp [scale]
            rw [show m₃ + s₃ + 1 = m₃ + s₃ + 1 from rfl, pow_add, pow_add, pow_succ]
            ring
    exact mul_left_cancel₀ (by positivity) h1
  have h2s3_dvd_Y0 : 2 ^ s₃ ∣ Y₀ := by
    refine ⟨2 ^ (L₂ + 1) * W_pos - 5 ^ (N / 2 + s₃) * (10 * E + 1), ?_⟩
    have hle : 5 ^ (N / 2 + s₃) * (10 * E + 1) ≤ 2 ^ (L₂ + 1) * W_pos := by
      have h1 : 2 ^ s₃ * (5 ^ (N / 2 + s₃) * (10 * E + 1)) ≤
          2 ^ s₃ * (2 ^ (L₂ + 1) * W_pos) := by omega
      exact Nat.le_of_mul_le_mul_left h1 (by positivity)
    rw [Nat.mul_sub_left_distrib]; omega
  have h2s3_Stilde : 2 ^ s₃ * S_tilde = Y₀ := Nat.mul_div_cancel' h2s3_dvd_Y0
  have hM2_sub : M₂ - 2 * s₃ = L₂ + 1 := by dsimp [M₂, L₂]; omega
  have hStilde_M2 : S_tilde + 5 ^ (N / 2 + s₃) * (10 * E + 1) = 2 ^ (M₂ - 2 * s₃) * W_pos := by
    rw [hM2_sub]
    have h1 : 2 ^ s₃ * (S_tilde + 5 ^ (N / 2 + s₃) * (10 * E + 1)) =
        2 ^ s₃ * (2 ^ (L₂ + 1) * W_pos) := by
      calc 2 ^ s₃ * (S_tilde + 5 ^ (N / 2 + s₃) * (10 * E + 1))
          = 2 ^ s₃ * (5 ^ (N / 2 + s₃) * (10 * E + 1)) + 2 ^ s₃ * S_tilde := by ring
        _ = 2 ^ s₃ * (5 ^ (N / 2 + s₃) * (10 * E + 1)) + Y₀ := by rw [h2s3_Stilde]
        _ = 2 ^ s₃ * (2 ^ (L₂ + 1) * W_pos) := h2s3_Y0_eq
    exact mul_left_cancel₀ (by positivity) h1
  have hStilde_Wneg : S_tilde + W_neg = 2 ^ L₂ * W_pos := by
    have h1 := hStilde_M2
    rw [hM2_sub, hW_lin, pow_succ'] at h1
    linarith only [h1]
  have hL2_ge3 : 3 ≤ L₂ := by dsimp [L₂]; omega
  have hWpos_pos : 0 < W_pos := by
    by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0
    rw [h0, mul_zero] at hStilde_M2
    have hpos : 0 < 5 ^ (N / 2 + s₃) * (10 * E + 1) := by positivity
    linarith only [hStilde_M2, hpos]
  have hWneg_odd : Odd W_neg := by
    have h5odd : Odd (5 ^ (N / 2 + s₃) * (10 * E + 1)) :=
      (Odd.pow (by decide)).mul ⟨5 * E, by ring⟩
    have h2L2 : 2 ∣ 2 ^ L₂ * W_pos := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    rcases h2L2 with ⟨c, hc⟩
    exact pp15_odd_of_even_add_eq_odd (by rw [← hc]; exact hW_lin) h5odd
  have hWneg_pos : 0 < W_neg := by
    rcases hWneg_odd with ⟨r, hr⟩; omega
  have hStilde_odd : Odd S_tilde := by
    have h2L2 : 2 ∣ 2 ^ L₂ * W_pos := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    rcases h2L2 with ⟨c, hc⟩
    exact pp15_odd_of_add_odd_eq_even (by rw [← hc]; exact hStilde_Wneg) hWneg_odd
  have hv2_Y0 : Y₀.factorization 2 = s₃ := by
    have hStilde_pos : 0 < S_tilde := by rcases hStilde_odd with ⟨r, hr⟩; omega
    have hStilde_not2 : ¬ 2 ∣ S_tilde := by rcases hStilde_odd with ⟨r, hr⟩; omega
    rw [← h2s3_Stilde, Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
      Nat.Prime.factorization_pow (by decide), Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hStilde_not2, add_zero]
  have h8_dvd_rhs : 8 ∣ 2 ^ (M₂ - 2 * s₃) * W_pos := by
    have h1 : 2 ^ 3 ∣ 2 ^ (M₂ - 2 * s₃) := Nat.pow_dvd_pow 2 (by omega)
    exact dvd_mul_of_dvd_left h1 _
  have h10E1_mod8 : (10 * E + 1) % 8 = 1 := by
    have h8E : 8 ∣ E := by
      have h1 : 8 ∣ 10 ^ 3 := by decide
      exact dvd_trans h1 (Nat.pow_dvd_pow 10 he_ge3)
    rcases h8E with ⟨r, hr⟩
    rw [hr]; omega
  have hStilde_mod8 : S_tilde % 8 = (8 - 5 ^ (N / 2 + s₃) % 8) % 8 := by
    have hm := congrArg (· % 8) hStilde_M2
    rw [Nat.mod_eq_zero_of_dvd h8_dvd_rhs, Nat.add_mod, Nat.mul_mod, h10E1_mod8,
      mul_one, Nat.mod_mod] at hm
    have h5odd : 5 ^ (N / 2 + s₃) % 2 = 1 := by
      have : Odd (5 ^ (N / 2 + s₃)) := Odd.pow (by decide)
      rcases this with ⟨r, hr⟩; omega
    omega
  have hStilde_mod4 : S_tilde % 4 = 3 := by
    have h5m4 : 5 ^ (N / 2 + s₃) % 4 = 1 := pp15_pow5_mod4 _
    have h4_dvd_rhs : 4 ∣ 2 ^ (M₂ - 2 * s₃) * W_pos := dvd_trans (by decide : 4 ∣ 8) h8_dvd_rhs
    have h10E1_mod4 : (10 * E + 1) % 4 = 1 := by omega
    have hm := congrArg (· % 4) hStilde_M2
    rw [Nat.mod_eq_zero_of_dvd h4_dvd_rhs, Nat.add_mod, Nat.mul_mod, h5m4, h10E1_mod4] at hm
    omega
  -- Part (3): General-R completing-the-square & s₃ = 0 Pell-norm identity
  have hgen_R : (50 * R ^ 2 - 1) * D₀ + 81 * R ^ 2 =
      2 * ((50 * R ^ 2 - 1) * E + (5 * R ^ 2 - 1)) ^ 2 := by
    have hZ : (((50 * R ^ 2 - 1) * D₀ + 81 * R ^ 2 : ℕ) : ℤ) =
        ((2 * ((50 * R ^ 2 - 1) * E + (5 * R ^ 2 - 1)) ^ 2 : ℕ) : ℤ) := by
      have h50 : ((50 * R ^ 2 - 1 : ℕ) : ℤ) = 50 * (R : ℤ) ^ 2 - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      have h5 : ((5 * R ^ 2 - 1 : ℕ) : ℤ) = 5 * (R : ℤ) ^ 2 - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      push_cast
      rw [h50, h5, hD0_cast]
      ring
    exact_mod_cast hZ
  have hpell_s3_0 : s₃ = 0 →
      ((7 * Y₀ : ℕ) : ℤ) ^ 2 - 2 * ((5 ^ (N / 2) * (49 * E + 4) : ℕ) : ℤ) ^ 2 =
        -(((81 * 5 ^ N + 98 * k₀ * (E + 1) : ℕ) : ℤ)) := by
    intro hs3_0
    have hR_eq1 : R = 1 := by dsimp [R]; rw [hs3_0, pow_zero]
    have h49D0 : 49 * D₀ + 81 = 2 * (49 * E + 4) ^ 2 := by
      have h1 := hgen_R
      rw [hR_eq1] at h1
      simpa using h1
    have h5N_sq : (5 ^ (N / 2) : ℤ) ^ 2 = (5 ^ N : ℤ) := by
      rw [← pow_mul]
      congr 1
      rcases hev_N with ⟨r, hr⟩; omega
    have hY0_Z : (Y₀ : ℤ) ^ 2 = (5 : ℤ) ^ N * (D₀ : ℤ) - 2 * (k₀ : ℤ) * ((E : ℤ) + 1) := by
      have h1 : (Y₀ : ℤ) ^ 2 + 2 * (k₀ : ℤ) * ((E : ℤ) + 1) = (5 : ℤ) ^ N * (D₀ : ℤ) := by
        exact_mod_cast hY0_sq
      linarith only [h1]
    have h49_sub : 49 * (D₀ : ℤ) - 2 * (49 * (E : ℤ) + 4) ^ 2 = -81 := by
      have h1 : 49 * (D₀ : ℤ) + 81 = 2 * (49 * (E : ℤ) + 4) ^ 2 := by exact_mod_cast h49D0
      linarith only [h1]
    push_cast
    calc (7 * (Y₀ : ℤ)) ^ 2 - 2 * ((5 : ℤ) ^ (N / 2) * (49 * (E : ℤ) + 4)) ^ 2
        = 49 * (Y₀ : ℤ) ^ 2 - 2 * ((5 : ℤ) ^ (N / 2)) ^ 2 * (49 * (E : ℤ) + 4) ^ 2 := by ring
      _ = 49 * ((5 : ℤ) ^ N * (D₀ : ℤ) - 2 * (k₀ : ℤ) * ((E : ℤ) + 1)) -
            (5 : ℤ) ^ N * (2 * (49 * (E : ℤ) + 4) ^ 2) := by
            rw [h5N_sq, hY0_Z]; ring
      _ = (5 : ℤ) ^ N * (49 * (D₀ : ℤ) - 2 * (49 * (E : ℤ) + 4) ^ 2) -
            98 * (k₀ : ℤ) * ((E : ℤ) + 1) := by ring
      _ = (5 : ℤ) ^ N * (-81) - 98 * (k₀ : ℤ) * ((E : ℤ) + 1) := by rw [h49_sub]
      _ = -(81 * (5 : ℤ) ^ N + 98 * (k₀ : ℤ) * ((E : ℤ) + 1)) := by ring
  exact ⟨⟨hY0_sq, hY0_pos, S, hS_pos, hS_sqD, hS_eq_Y0⟩,
    ⟨hv2_Y0, hStilde_odd, h2s3_Stilde,
      ⟨W_pos, W_neg, hWpos_pos, hWneg_pos, hWneg_odd, hStilde_Wneg, hStilde_M2⟩,
      hStilde_mod8, hStilde_mod4⟩,
    ⟨hgen_R, hpell_s3_0⟩⟩

/-! ### 7. Theorem P13 Part I(2) & Part II(1)–(7): Full Rigidity of `a = 10^e` -/

private lemma pp13_pow2_even_mod5 {M : ℕ} (hev : Even M) :
    (4 ∣ M → 2 ^ M % 5 = 1) ∧ (M % 4 = 2 → 2 ^ M % 5 = 4) := by
  have h4 : ∀ r : ℕ, (Even r → 4 ^ r % 5 = 1) ∧ (Odd r → 4 ^ r % 5 = 4) := by
    intro r
    induction r with
    | zero =>
      refine ⟨fun _ => rfl, fun hodd => ?_⟩
      rcases hodd with ⟨s, hs⟩; omega
    | succ r ih =>
      constructor
      · intro hr
        have hodd : Odd r := by rcases hr with ⟨s, hs⟩; exact ⟨s - 1, by omega⟩
        rw [pow_succ, Nat.mul_mod, ih.2 hodd]
      · intro hr
        have hev_r : Even r := by rcases hr with ⟨s, hs⟩; exact ⟨s, by omega⟩
        rw [pow_succ, Nat.mul_mod, ih.1 hev_r]
  rcases hev with ⟨r, hr⟩
  have h2M : 2 ^ M = 4 ^ r := by
    rw [hr, show r + r = 2 * r by omega, pow_mul]; norm_num
  rw [h2M]
  constructor
  · intro h4d
    have hev_r : Even r := by rcases h4d with ⟨s, hs⟩; exact ⟨s, by omega⟩
    exact (h4 r).1 hev_r
  · intro h2
    have hodd_r : Odd r := Nat.odd_iff.mpr (by omega)
    exact (h4 r).2 hodd_r

private lemma pp13_prime_mod40_of_jacobi2_neg5 {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hj2 : jacobiSym 2 p = 1) (hj5 : jacobiSym (-5 : ℤ) p = 1) :
    p % 40 = 1 ∨ p % 40 = 7 ∨ p % 40 = 9 ∨ p % 40 = 23 := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp_mod2 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
  -- From (2 / p) = 1: p % 8 ∈ {1, 7}
  have hp_mod8 : p % 8 = 1 ∨ p % 8 = 7 := by
    rw [jacobiSym.at_two hp_odd, ZMod.χ₈_nat_mod_eight] at hj2
    have hlt : p % 8 < 8 := Nat.mod_lt p (by decide)
    interval_cases h8 : p % 8
    all_goals first
      | (left; rfl)
      | (right; rfl)
      | omega
      | (exfalso; revert hj2; decide)
  -- From (-5 / p) = 1: (-1 / p) * (p / 5) = 1
  have h5_not_p : ¬ 5 ∣ p := by
    intro h5
    rcases (Nat.Prime.dvd_iff_eq hp (by decide : 5 ≠ 1)).mp h5 with rfl
    exact hp5 rfl
  have hp_mod5_ne0 : p % 5 ≠ 0 := fun h0 => h5_not_p (Nat.dvd_of_mod_eq_zero h0)
  have hj5_rec : jacobiSym 5 p = jacobiSym ((p % 5 : ℕ) : ℤ) 5 := by
    have hrec := jacobiSym.quadratic_reciprocity_one_mod_four (a := 5) (b := p)
      (by decide : 5 % 4 = 1) hp_odd
    change jacobiSym 5 p = jacobiSym (p : ℤ) 5 at hrec
    rw [hrec, jacobiSym.mod_left (p : ℤ) 5]
    rfl
  have hj_neg5_split : jacobiSym (-5 : ℤ) p = ZMod.χ₄ ((p % 4 : ℕ) : ZMod 4) * jacobiSym ((p % 5 : ℕ) : ℤ) 5 := by
    rw [show (-5 : ℤ) = (-1 : ℤ) * 5 by ring, jacobiSym.mul_left,
      jacobiSym.at_neg_one hp_odd, ZMod.χ₄_nat_mod_four, hj5_rec]
  rw [hj_neg5_split] at hj5
  have hj_1_5 : jacobiSym (1 : ℤ) 5 = 1 := jacobiSym.one_left 5
  have hj_2_5 : jacobiSym (2 : ℤ) 5 = -1 := by
    rw [jacobiSym.at_two (by decide : Odd 5)]; decide
  have hj_3_5 : jacobiSym (3 : ℤ) 5 = -1 := by
    have h35 := jacobiSym.quadratic_reciprocity_one_mod_four (a := 5) (b := 3)
      (by decide : 5 % 4 = 1) (by decide : Odd 3)
    change jacobiSym 5 3 = jacobiSym 3 5 at h35
    rw [← h35, jacobiSym.mod_left 5 3, show (5 : ℤ) % (3 : ℕ) = 2 by decide,
      jacobiSym.at_two (by decide : Odd 3)]
    decide
  have hj_4_5 : jacobiSym (4 : ℤ) 5 = 1 := by
    rw [show (4 : ℤ) = 2 * 2 by ring, jacobiSym.mul_left, hj_2_5]; norm_num
  rcases hp_mod8 with h8 | h8
  · have h4 : p % 4 = 1 := by omega
    rw [h4, show ZMod.χ₄ ((1 : ℕ) : ZMod 4) = 1 by decide, one_mul] at hj5
    have h5lt : p % 5 < 5 := Nat.mod_lt p (by decide)
    interval_cases h5 : p % 5
    · exact absurd rfl hp_mod5_ne0
    · left; omega
    · norm_cast at hj5; rw [hj_2_5] at hj5; omega
    · norm_cast at hj5; rw [hj_3_5] at hj5; omega
    · right; right; left; omega
  · have h4 : p % 4 = 3 := by omega
    rw [h4, show ZMod.χ₄ ((3 : ℕ) : ZMod 4) = -1 by decide] at hj5
    have h5lt : p % 5 < 5 := Nat.mod_lt p (by decide)
    interval_cases h5 : p % 5
    · exact absurd rfl hp_mod5_ne0
    · norm_cast at hj5; rw [hj_1_5] at hj5; omega
    · right; left; omega
    · right; right; right; omega
    · norm_cast at hj5; rw [hj_4_5] at hj5; omega

private lemma pp13_pow_odd (b r : ℕ) : b ^ (2 * r + 1) = b * (b ^ r) ^ 2 := by
  rw [pow_succ', show 2 * r = r * 2 by ring, pow_mul]

set_option maxHeartbeats 800000 in
/-- **Theorem P13 Part I(2) & Part II(1)–(7) (`a = 10^e` Full Rigidity)**:
For every Base-10 coprime proportional-prefix solution `IsSolution a a a₃ b b b₃` with
`a = 10 ^ numDigits b` (`δ_a = 0`):
- **Part II(1)**: `a.factorization 2 = e`, `a.factorization 5 = e`, `a_prime = 1`,
  `Nat.Coprime q_B (10 * E + 1)`, and the Case B splitting satisfies `aX = 1`, `aY = 1`,
  `u₁ = t₀`, `u₂ = q_B`.
- **Part I(2) & Part II(2)**:
  - If `1 ≤ v₅`, then `g = 1`, `m₃ = 3 * v₅ + 2 * e`, and `N = 2 * v₅ + 2 * e`.
  - If `v₅ = 0`, then `Odd (N / 2)`, `g = 5 ^ (e - N / 2)`, `IsSquare g`, `Even s₃`, and `N ≤ 2 * e`.
- **Part II(3)**: `v₅ % 2 = s₃ % 2`, `Odd (N / 2 + s₃)`, `Even M₂`, and `Odd L₂`.
- **Part II(4)**: `(4 ∣ M₂ → q_B % 40 = 21)`, `(M₂ % 4 = 2 → q_B % 40 = 29)`,
  `q_B % 40 = 21 ∨ q_B % 40 = 29`, and `q_B % 3 = (t₀ + 1) % 3`.
- **Part II(5)**: `∀ p, p.Prime → p ∣ t₀ → p % 40 ∈ {1, 7, 9, 23}`, and `¬ 11 ∣ t₀`.
- **Part II(6)**: `∀ p, p.Prime → p ∣ q_B → (-t₀ / p) = 1 ∧ (-10(10E + 1) / p) = 1`.
- **Part II(7)**: `∀ p, p.Prime → p ∣ 10 * E + 1 → p % 4 = 1 ∧ (q_B / p) = (2 * t₀ / p)`. -/
theorem proportional_prefix_p13_a_eq_ten_pow_rigidity
    {a a₃ b b₃ : ℕ} (h : IsSolution a a a₃ b b b₃) (ha : a = 10 ^ numDigits b) :
    let e := numDigits b
    let m₃ := numDigits b₃
    let s₃ := numDigits a₃ - numDigits b₃
    let k := b₃ / b
    let v₅ := k.factorization 5
    let k₀ := k / (2 ^ (m₃ - 1) * 5 ^ v₅)
    let E := 10 ^ e
    let t₀ := (E + 1) / k₀
    let N := m₃ - v₅
    let M₂ := m₃ + s₃ - 1 + a.factorization 2
    let L₂ := m₃ - s₃ - 2 + a.factorization 2
    let q_B := (5 ^ N * t₀ + 1) / 2 ^ M₂
    let g := Nat.gcd a a₃
    let a_red := a / g
    let a_prime := a_red / (2 ^ a.factorization 2 * 5 ^ ((m₃ - 3 * v₅) / 2))
    (a.factorization 2 = e ∧ a.factorization 5 = e ∧ a_prime = 1 ∧
      Nat.Coprime q_B (10 * E + 1)) ∧
    ((1 ≤ v₅ → g = 1 ∧ m₃ = 3 * v₅ + 2 * e ∧ N = 2 * v₅ + 2 * e) ∧
     (v₅ = 0 → Odd (N / 2) ∧ g = 5 ^ (e - N / 2) ∧ IsSquare g ∧ Even s₃ ∧ N ≤ 2 * e)) ∧
    (v₅ % 2 = s₃ % 2 ∧ Odd (N / 2 + s₃) ∧ Even M₂ ∧ Odd L₂) ∧
    ((4 ∣ M₂ → q_B % 40 = 21) ∧ (M₂ % 4 = 2 → q_B % 40 = 29) ∧
      (q_B % 40 = 21 ∨ q_B % 40 = 29) ∧ q_B % 3 = (t₀ + 1) % 3) ∧
    ((∀ p : ℕ, p.Prime → p ∣ t₀ →
        p % 40 = 1 ∨ p % 40 = 7 ∨ p % 40 = 9 ∨ p % 40 = 23) ∧
      ¬ 11 ∣ t₀) ∧
    (∀ p : ℕ, p.Prime → p ∣ q_B →
      jacobiSym (-(t₀ : ℤ)) p = 1 ∧ jacobiSym (-(10 * (10 * E + 1) : ℤ)) p = 1) ∧
    (∀ p : ℕ, p.Prime → p ∣ 10 * E + 1 →
      p % 4 = 1 ∧ jacobiSym (q_B : ℤ) p = jacobiSym ((2 * t₀ : ℕ) : ℤ) p) := by
  intro e m₃ s₃ k v₅ k₀ E t₀ N M₂ L₂ q_B g a_red a_prime
  have ⟨_, hm₃_ge, hs3_lt, _, _, _, ⟨_, hv5_le, hv5_pin⟩, _, _, _, _, _⟩ :=
    proportional_prefix_padic_and_odd_k_mod4 h
  have ⟨he_ge3, he_odd⟩ := proportional_prefix_odd_e_ge_three h
  have ⟨⟨hk_eq, hk0_t0, hev_N, hN_ge4, _, hk0_mod8, ht0_mod8, _, hk0_ge7, ht0_ge7⟩,
    _, _, ⟨_, _, _, hqB_odd, hqB_mul, _⟩⟩ := proportional_prefix_caseB_locks h
  have ⟨_, _, hared_ne2, _⟩ := proportional_prefix_p12_mod3_lock h
  change e + 3 ≤ m₃ at hm₃_ge
  change 2 * s₃ < e at hs3_lt
  change 3 * v₅ ≤ m₃ at hv5_le
  change 1 ≤ v₅ → m₃ = 3 * v₅ + 2 * a.factorization 5 at hv5_pin
  change 3 ≤ e at he_ge3
  change Odd e at he_odd
  change k = 2 ^ (m₃ - 1) * 5 ^ v₅ * k₀ at hk_eq
  change k₀ * t₀ = E + 1 at hk0_t0
  change Even N at hev_N
  change 4 ≤ N at hN_ge4
  change k₀ % 8 = 7 at hk0_mod8
  change t₀ % 8 = 7 at ht0_mod8
  change 7 ≤ k₀ at hk0_ge7
  change 7 ≤ t₀ at ht0_ge7
  change 2 ^ M₂ * q_B = 5 ^ N * t₀ + 1 at hqB_mul
  change Odd q_B at hqB_odd
  change a_red % 3 ≠ 2 at hared_ne2
  obtain ⟨X, Y, kX, kY, aX, aY, W_pos, W_neg,
    ⟨_, _, _, _, _, ha_red_eq, hap_cop10, hk0_split, hap_split, _,
      _, _, _, _, hu1_mul, hu2_mul, hWpos_eq, hWneg_eq, _, hW_lin⟩,
    ⟨hcop_E1_10E1, _, _, _, hcop_u1_kX, hcop_u1_u2, hcop_u2_kY, hp_gcd_qB_10E1⟩,
    ⟨hqr_qB, _, _⟩,
    _,
    ⟨_, _, _, _, _, _, _, haX_plus1⟩⟩ := proportional_prefix_p11_universal_qr h
  change a_red = 2 ^ a.factorization 2 * 5 ^ ((m₃ - 3 * v₅) / 2) * a_prime at ha_red_eq
  change Nat.Coprime a_prime 10 at hap_cop10
  change k₀ = kX * kY at hk0_split
  change a_prime = aX * aY at hap_split
  set u₁ := t₀ / aX
  set u₂ := q_B / aY
  change u₁ * aX = t₀ at hu1_mul
  change u₂ * aY = q_B at hu2_mul
  change W_pos = u₁ * kY ^ 2 * aY at hWpos_eq
  change W_neg = u₂ * kX ^ 2 * aX at hWneg_eq
  change 5 ^ (N / 2 + s₃) * (10 * E + 1) = 2 ^ L₂ * W_pos + W_neg at hW_lin
  change Nat.Coprime (E + 1) (10 * E + 1) at hcop_E1_10E1
  change Nat.Coprime u₁ kX at hcop_u1_kX
  change Nat.Coprime u₁ u₂ at hcop_u1_u2
  change Nat.Coprime u₂ kY at hcop_u2_kY
  -- Part II(1): v₂(a) = v₅(a) = e, a_prime = 1, aX = aY = 1, u₁ = t₀, u₂ = q_B, gcd(q_B, 10E+1) = 1
  have ha_25 : a = 2 ^ e * 5 ^ e := by
    rw [ha, show (10 : ℕ) = 2 * 5 by decide, mul_pow]
  have hv2_a : a.factorization 2 = e := by
    rw [ha_25, Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two,
      Nat.Prime.factorization_pow (by decide : Nat.Prime 5)]
    simp
  have hv5_a : a.factorization 5 = e := by
    rw [ha_25, Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two,
      Nat.Prime.factorization_pow (by decide : Nat.Prime 5)]
    simp
  have hap_dvd_a : a_prime ∣ a := by
    have h1 : a_prime ∣ a_red := ⟨2 ^ a.factorization 2 * 5 ^ ((m₃ - 3 * v₅) / 2), by
      rw [ha_red_eq]; ring⟩
    exact dvd_trans h1 (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left a a₃))
  have hap_eq1 : a_prime = 1 := by
    have hcop_pow : Nat.Coprime a_prime (10 ^ e) := hap_cop10.pow_right e
    rw [← ha] at hcop_pow
    exact Nat.eq_one_of_dvd_coprimes hcop_pow (dvd_refl a_prime) hap_dvd_a
  have haX_eq1 : aX = 1 := Nat.eq_one_of_mul_eq_one_right (hap_split.symm.trans hap_eq1)
  have haY_eq1 : aY = 1 := Nat.eq_one_of_mul_eq_one_left (hap_split.symm.trans hap_eq1)
  have hu1_eq : u₁ = t₀ := by rw [← hu1_mul, haX_eq1, mul_one]
  have hu2_eq : u₂ = q_B := by rw [← hu2_mul, haY_eq1, mul_one]
  have hcop_qB_10E1 : Nat.Coprime q_B (10 * E + 1) := by
    rw [Nat.Coprime]
    by_contra hne1
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
    have hpaY : p ∣ aY := (hp_gcd_qB_10E1 p hp hpdvd).2.2.1
    rw [haY_eq1] at hpaY
    have hle := Nat.le_of_dvd Nat.one_pos hpaY
    have := hp.one_lt; omega
  -- Odd (N/2 + s₃) and q_B % 8 = 5 from P11(4) with aX = 1
  have ⟨hNs3_odd, hqB_mod8⟩ : Odd (N / 2 + s₃) ∧ q_B % 8 = 5 := by
    have hj1 : jacobiSym 2 aX = 1 := by rw [haX_eq1]; simp
    have hres := haX_plus1 hj1
    refine ⟨hres.1, ?_⟩
    have h5 : u₂ * aX % 8 = 5 := hres.2
    rw [hu2_eq, haX_eq1, mul_one] at h5
    exact h5
  -- Part I(2) & Part II(2)
  have hga_mul : g * a_red = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a a₃)
  have hv5_pos_case : 1 ≤ v₅ → g = 1 ∧ m₃ = 3 * v₅ + 2 * e ∧ N = 2 * v₅ + 2 * e := by
    intro hv5_1
    have hm3_eq : m₃ = 3 * v₅ + 2 * e := by rw [← hv5_a]; exact hv5_pin hv5_1
    have hN_eq : N = 2 * v₅ + 2 * e := by omega
    have hared_eq : a_red = a := by
      rw [ha_red_eq, hv2_a, show (m₃ - 3 * v₅) / 2 = e by omega, hap_eq1, mul_one, ha_25]
    have hg1 : g = 1 := by
      have h1 : g * a = 1 * a := by rw [one_mul]; simpa [hared_eq] using hga_mul
      exact mul_right_cancel₀ (Nat.ne_of_gt h.a₁_pos) h1
    exact ⟨hg1, hm3_eq, hN_eq⟩
  have hv5_zero_case : v₅ = 0 →
      Odd (N / 2) ∧ g = 5 ^ (e - N / 2) ∧ IsSquare g ∧ Even s₃ ∧ N ≤ 2 * e := by
    intro hv5_0
    have hm3_N : m₃ = N := by omega
    have hared_eq : a_red = 2 ^ e * 5 ^ (N / 2) := by
      rw [ha_red_eq, hv2_a, hv5_0, show (m₃ - 3 * 0) / 2 = N / 2 by omega, hap_eq1, mul_one]
    have h5_dvd : 5 ^ (N / 2) ∣ 5 ^ e := by
      have h1 : 2 ^ e * (g * 5 ^ (N / 2)) = 2 ^ e * 5 ^ e := by
        calc 2 ^ e * (g * 5 ^ (N / 2)) = g * (2 ^ e * 5 ^ (N / 2)) := by ring
          _ = g * a_red := by rw [hared_eq]
          _ = a := hga_mul
          _ = 2 ^ e * 5 ^ e := ha_25
      have h2 : g * 5 ^ (N / 2) = 5 ^ e := mul_left_cancel₀ (by positivity) h1
      exact ⟨g, by rw [← h2]; ring⟩
    have hN2_le_e : N / 2 ≤ e :=
      (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 5)).mp h5_dvd
    have hN_le_2e : N ≤ 2 * e := by rcases hev_N with ⟨r, hr⟩; omega
    have hg_eq : g = 5 ^ (e - N / 2) := by
      have h1 : g * 5 ^ (N / 2) = 5 ^ (e - N / 2) * 5 ^ (N / 2) := by
        rw [← pow_add, show e - N / 2 + N / 2 = e by omega]
        have h2 : 2 ^ e * (g * 5 ^ (N / 2)) = 2 ^ e * 5 ^ e := by
          calc 2 ^ e * (g * 5 ^ (N / 2)) = g * a_red := by rw [hared_eq]; ring
            _ = a := hga_mul
            _ = 2 ^ e * 5 ^ e := ha_25
        exact mul_left_cancel₀ (by positivity) h2
      exact mul_right_cancel₀ (by positivity) h1
    -- Odd (N/2) from a_red % 3 ≠ 2 and a_red = 2^e * 5^(N/2)
    have h2e_mod3 : 2 ^ e % 3 = 2 := (pp12_pow_mod3_of_mod2 (by decide : 2 % 3 = 2)).2 he_odd
    have hN2_odd : Odd (N / 2) := by
      rcases Nat.even_or_odd (N / 2) with hev | hodd
      · exfalso
        have h5_mod3 : 5 ^ (N / 2) % 3 = 1 := (pp12_pow_mod3_of_mod2 (by decide : 5 % 3 = 2)).1 hev
        have : a_red % 3 = 2 := by rw [hared_eq, Nat.mul_mod, h2e_mod3, h5_mod3]
        exact hared_ne2 this
      · exact hodd
    have hg_sq : IsSquare g := by
      refine ⟨5 ^ ((e - N / 2) / 2), ?_⟩
      rw [hg_eq, ← pow_add]
      congr 1
      rcases he_odd with ⟨a1, ha1⟩
      rcases hN2_odd with ⟨a2, ha2⟩
      omega
    have hs3_ev : Even s₃ := by
      rcases hN2_odd with ⟨a1, ha1⟩
      rcases hNs3_odd with ⟨a2, ha2⟩
      exact ⟨a2 - a1, by omega⟩
    exact ⟨hN2_odd, hg_eq, hg_sq, hs3_ev, hN_le_2e⟩
  -- Part II(3): v₅ % 2 = s₃ % 2, Odd (N/2 + s₃), Even M₂, Odd L₂
  have hv5_s3_par : v₅ % 2 = s₃ % 2 := by
    by_cases hv0 : v₅ = 0
    · have hs3_ev := (hv5_zero_case hv0).2.2.2.1
      rcases hs3_ev with ⟨r, hr⟩; omega
    · have hN_eq := (hv5_pos_case (by omega)).2.2
      rcases he_odd with ⟨r1, hr1⟩
      rcases hNs3_odd with ⟨r2, hr2⟩
      omega
  have hM2_ev : Even M₂ := by
    rcases hev_N with ⟨r1, hr1⟩
    rcases he_odd with ⟨r2, hr2⟩
    have : M₂ % 2 = 0 := by dsimp [M₂]; rw [hv2_a]; omega
    exact Nat.even_iff.mpr this
  have hL2_odd : Odd L₂ := by
    rcases hM2_ev with ⟨r, hr⟩
    have : L₂ % 2 = 1 := by dsimp [L₂]; dsimp [M₂] at hr; rw [hv2_a] at hr ⊢; omega
    exact Nat.odd_iff.mpr this
  -- Part II(4): q_B % 40 ∈ {21, 29}, q_B % 3 = (t₀ + 1) % 3
  have h5N_mod5 : 5 ^ N % 5 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_pow_self 5 (by omega))
  have h2M2qB_mod5 : (2 ^ M₂ * q_B) % 5 = 1 := by
    rw [hqB_mul, Nat.add_mod, Nat.mul_mod, h5N_mod5]; simp
  have hqB_21 : 4 ∣ M₂ → q_B % 40 = 21 := by
    intro h4
    have h2m5 := (pp13_pow2_even_mod5 hM2_ev).1 h4
    rw [Nat.mul_mod, h2m5] at h2M2qB_mod5
    omega
  have hqB_29 : M₂ % 4 = 2 → q_B % 40 = 29 := by
    intro h2
    have h2m5 := (pp13_pow2_even_mod5 hM2_ev).2 h2
    rw [Nat.mul_mod, h2m5] at h2M2qB_mod5
    omega
  have hqB_mod40 : q_B % 40 = 21 ∨ q_B % 40 = 29 := by
    rcases hM2_ev with ⟨r, hr⟩
    by_cases h4 : 4 ∣ M₂
    · exact Or.inl (hqB_21 h4)
    · exact Or.inr (hqB_29 (by omega))
  have hqB_mod3 : q_B % 3 = (t₀ + 1) % 3 := by
    have h2m3 : 2 ^ M₂ % 3 = 1 := (pp12_pow_mod3_of_mod2 (by decide : 2 % 3 = 2)).1 hM2_ev
    have h5m3 : 5 ^ N % 3 = 1 := (pp12_pow_mod3_of_mod2 (by decide : 5 % 3 = 2)).1 hev_N
    have hm := congrArg (· % 3) hqB_mul
    rw [Nat.mul_mod (2 ^ M₂), h2m3, Nat.add_mod, Nat.mul_mod (5 ^ N), h5m3] at hm
    omega
  -- Common simplified (SS) equation for a = 10^e:
  -- 5^(N/2 + s₃) * (10 * E + 1) = 2^L₂ * t₀ * kY^2 + q_B * kX^2
  have hSS_eq : 5 ^ (N / 2 + s₃) * (10 * E + 1) = 2 ^ L₂ * t₀ * kY ^ 2 + q_B * kX ^ 2 := by
    rw [hW_lin, hWpos_eq, hWneg_eq, hu1_eq, hu2_eq, haX_eq1, haY_eq1]; ring
  -- Part II(5): ∀ p ∣ t₀, p % 40 ∈ {1, 7, 9, 23} and ¬ 11 ∣ t₀
  have ht0_primes : ∀ p : ℕ, p.Prime → p ∣ t₀ →
      p % 40 = 1 ∨ p % 40 = 7 ∨ p % 40 = 9 ∨ p % 40 = 23 := by
    intro p hp hpt0
    have hp_dvd_E1 : p ∣ E + 1 := dvd_trans hpt0 ⟨k₀, by rw [← hk0_t0]; ring⟩
    have hp_ne2 : p ≠ 2 := by
      intro h2; subst h2
      have h2E : 2 ∣ E := dvd_trans (by decide : 2 ∣ 10) (dvd_pow_self 10 (by omega))
      rcases h2E with ⟨r1, hr1⟩; rcases hp_dvd_E1 with ⟨r2, hr2⟩; omega
    have hp_ne5 : p ≠ 5 := by
      intro h5; subst h5
      have h5E : 5 ∣ E := dvd_trans (by decide : 5 ∣ 10) (dvd_pow_self 10 (by omega))
      rcases h5E with ⟨r1, hr1⟩; rcases hp_dvd_E1 with ⟨r2, hr2⟩; omega
    have hp_ne3 : p ≠ 3 := by
      intro h3; subst h3
      have hE3 : E % 3 = 1 := pp12_pow10_mod3 e
      rcases hp_dvd_E1 with ⟨r, hr⟩; omega
    have hp_odd : Odd p := hp.odd_of_ne_two hp_ne2
    -- (a) (-10 / p) = 1 from p ∣ 10^e + 1 with e odd
    have hj_neg10 : jacobiSym (-10 : ℤ) p = 1 := by
      rcases he_odd with ⟨r, hr⟩
      have h10r_eq : 10 * (10 ^ r) ^ 2 = E := by
        dsimp [E]; rw [hr, pp13_pow_odd]
      have h10r_sq : (p : ℤ) ∣ (-10 : ℤ) - ((10 * 10 ^ r : ℕ) : ℤ) ^ 2 := by
        rcases hp_dvd_E1 with ⟨q, hq⟩
        refine ⟨-10 * (q : ℤ), ?_⟩
        have h1 : (E : ℤ) + 1 = (p : ℤ) * (q : ℤ) := by exact_mod_cast hq
        have h2 : 10 * ((10 : ℤ) ^ r) ^ 2 = (E : ℤ) := by exact_mod_cast h10r_eq
        push_cast; linear_combination -10 * h1 - 10 * h2
      have hcop_10r : Nat.Coprime (10 * 10 ^ r) p := by
        have hcop10 : Nat.Coprime 10 p := by
          rw [show (10 : ℕ) = 2 * 5 by decide]
          exact ((Nat.coprime_primes (by decide) hp).mpr (Ne.symm hp_ne2)).mul_left
            ((Nat.coprime_primes (by decide) hp).mpr (Ne.symm hp_ne5))
        exact hcop10.mul_left (hcop10.pow_left r)
      rw [pp11_jacobi_modEq h10r_sq]
      simpa using pp11_jacobi_mul_sq (a := 1) hp_odd hcop_10r
    -- (b) (q_B / p) = 1 from 2^M₂ * q_B = 5^N * t₀ + 1 with M₂ even
    have hj_qB : jacobiSym (q_B : ℤ) p = 1 := by
      rcases hM2_ev with ⟨r, hr⟩
      have h2M2_sq : 2 ^ M₂ = (2 ^ r) ^ 2 := by
        rw [hr, show r + r = 2 * r by omega, mul_comm 2 r, pow_mul]
      have hdiv : (p : ℤ) ∣ (q_B : ℤ) * ((2 ^ r : ℕ) : ℤ) ^ 2 - 1 := by
        rcases hpt0 with ⟨q, hq⟩
        refine ⟨(5 ^ N * q : ℕ), ?_⟩
        have h1 : (2 ^ M₂ : ℤ) * (q_B : ℤ) = (5 : ℤ) ^ N * (t₀ : ℤ) + 1 := by exact_mod_cast hqB_mul
        have h2 : (2 ^ M₂ : ℤ) = ((2 : ℤ) ^ r) ^ 2 := by exact_mod_cast h2M2_sq
        have h3 : (t₀ : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hq
        rw [h2, h3] at h1
        push_cast; linear_combination h1
      have hcop_2r : Nat.Coprime (2 ^ r) p :=
        ((Nat.coprime_primes (by decide) hp).mpr (Ne.symm hp_ne2)).pow_left r
      have hjeq := pp11_jacobi_modEq hdiv
      rw [pp11_jacobi_mul_sq hp_odd hcop_2r, jacobiSym.one_left] at hjeq
      exact hjeq
    -- (c) (-5 / p) = 1 from (SS) mod p
    have hj_neg5 : jacobiSym (-5 : ℤ) p = 1 := by
      rcases hNs3_odd with ⟨r, hr⟩
      have h5_pow : 5 ^ (N / 2 + s₃) = 5 * (5 ^ r) ^ 2 := by
        rw [hr, pp13_pow_odd]
      have hdiv : (p : ℤ) ∣ (-5 : ℤ) * ((3 * 5 ^ r : ℕ) : ℤ) ^ 2 - (q_B : ℤ) * (kX : ℤ) ^ 2 := by
        rcases hpt0 with ⟨q1, hq1⟩
        rcases hp_dvd_E1 with ⟨q2, hq2⟩
        refine ⟨-10 * (5 ^ (N / 2 + s₃) : ℤ) * (q2 : ℤ) + (2 ^ L₂ : ℤ) * (kY : ℤ) ^ 2 * (q1 : ℤ), ?_⟩
        have h1 : (5 ^ (N / 2 + s₃) : ℤ) * (10 * (E : ℤ) + 1) =
            (2 ^ L₂ : ℤ) * (t₀ : ℤ) * (kY : ℤ) ^ 2 + (q_B : ℤ) * (kX : ℤ) ^ 2 := by
          exact_mod_cast hSS_eq
        have h2 : (5 ^ (N / 2 + s₃) : ℤ) = 5 * ((5 : ℤ) ^ r) ^ 2 := by exact_mod_cast h5_pow
        have h3 : (t₀ : ℤ) = (p : ℤ) * (q1 : ℤ) := by exact_mod_cast hq1
        have h4 : (E : ℤ) + 1 = (p : ℤ) * (q2 : ℤ) := by exact_mod_cast hq2
        push_cast
        linear_combination h1 + 9 * h2 + (2 ^ L₂ : ℤ) * (kY : ℤ) ^ 2 * h3 - 10 * (5 ^ (N / 2 + s₃) : ℤ) * h4
      have hcop_3 : Nat.Coprime 3 p :=
        (Nat.coprime_primes (by decide) hp).mpr (Ne.symm hp_ne3)
      have hcop_5r : Nat.Coprime (5 ^ r) p :=
        ((Nat.coprime_primes (by decide) hp).mpr (Ne.symm hp_ne5)).pow_left r
      have hcop_35r : Nat.Coprime (3 * 5 ^ r) p := hcop_3.mul_left hcop_5r
      have hcop_kX : Nat.Coprime kX p := by
        rw [hu1_eq] at hcop_u1_kX
        exact (hcop_u1_kX.coprime_dvd_left hpt0).symm
      have hjeq := pp11_jacobi_modEq hdiv
      rw [pp11_jacobi_mul_sq hp_odd hcop_35r, pp11_jacobi_mul_sq hp_odd hcop_kX, hj_qB] at hjeq
      exact hjeq
    -- Combine (-10 / p) = 1 and (-5 / p) = 1 → (2 / p) = 1
    have hj_2 : jacobiSym 2 p = 1 := by
      have hmul : jacobiSym (-10 : ℤ) p = jacobiSym 2 p * jacobiSym (-5 : ℤ) p := by
        rw [← jacobiSym.mul_left]; norm_num
      rw [hj_neg10, hj_neg5, mul_one] at hmul
      exact hmul.symm
    exact pp13_prime_mod40_of_jacobi2_neg5 hp hp_ne2 hp_ne5 hj_2 hj_neg5
  have h11_not_t0 : ¬ 11 ∣ t₀ := by
    intro h11
    have h40 := ht0_primes 11 (by decide) h11
    omega
  -- Part II(6): ∀ p ∣ q_B, (-t₀ / p) = 1 ∧ (-10(10E + 1) / p) = 1
  have hqB_primes : ∀ p : ℕ, p.Prime → p ∣ q_B →
      jacobiSym (-(t₀ : ℤ)) p = 1 ∧ jacobiSym (-(10 * (10 * E + 1) : ℤ)) p = 1 := by
    intro p hp hpqB
    have hj_negt0 : jacobiSym (-(t₀ : ℤ)) p = 1 := (hqr_qB p hp.pos hpqB).1
    have hp_odd : Odd p := by
      rcases hpqB with ⟨q, hq⟩
      rw [hq] at hqB_odd
      exact (Nat.odd_mul.mp hqB_odd).1
    have hp_ne2 : p ≠ 2 := by rcases hp_odd with ⟨r, hr⟩; omega
    have hp_ne5 : p ≠ 5 := by
      intro h5; subst h5
      rcases hpqB with ⟨q, hq⟩
      rcases hqB_mod40 with h21 | h29 <;> omega
    rcases hNs3_odd with ⟨r1, hr1⟩
    rcases hL2_odd with ⟨r2, hr2⟩
    have h5_pow : 5 ^ (N / 2 + s₃) = 5 * (5 ^ r1) ^ 2 := by
      rw [hr1, pp13_pow_odd]
    have h2_pow : 2 * 2 ^ L₂ = (2 ^ (r2 + 1)) ^ 2 := by
      rw [hr2, show 2 * 2 ^ (2 * r2 + 1) = 2 ^ (2 * (r2 + 1)) by ring, mul_comm 2 (r2 + 1), pow_mul]
    have hdiv : (p : ℤ) ∣
        (-(10 * (10 * E + 1) : ℤ)) * ((5 ^ r1 : ℕ) : ℤ) ^ 2 -
          (-(t₀ : ℤ)) * ((2 ^ (r2 + 1) * kY : ℕ) : ℤ) ^ 2 := by
      rcases hpqB with ⟨q, hq⟩
      refine ⟨-2 * (q : ℤ) * (kX : ℤ) ^ 2, ?_⟩
      have h1 : (5 ^ (N / 2 + s₃) : ℤ) * (10 * (E : ℤ) + 1) =
          (2 ^ L₂ : ℤ) * (t₀ : ℤ) * (kY : ℤ) ^ 2 + (q_B : ℤ) * (kX : ℤ) ^ 2 := by
        exact_mod_cast hSS_eq
      have h2 : (5 ^ (N / 2 + s₃) : ℤ) = 5 * ((5 : ℤ) ^ r1) ^ 2 := by exact_mod_cast h5_pow
      have h3 : 2 * (2 ^ L₂ : ℤ) = ((2 : ℤ) ^ (r2 + 1)) ^ 2 := by exact_mod_cast h2_pow
      have h4 : (q_B : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hq
      push_cast
      linear_combination -2 * h1 + 2 * (10 * (E : ℤ) + 1) * h2 - (t₀ : ℤ) * (kY : ℤ) ^ 2 * h3 - 2 * (kX : ℤ) ^ 2 * h4
    have hcop_5r1 : Nat.Coprime (5 ^ r1) p :=
      ((Nat.coprime_primes (by decide) hp).mpr (Ne.symm hp_ne5)).pow_left r1
    have hcop_2r2 : Nat.Coprime (2 ^ (r2 + 1)) p :=
      ((Nat.coprime_primes (by decide) hp).mpr (Ne.symm hp_ne2)).pow_left (r2 + 1)
    have hcop_kY : Nat.Coprime kY p := by
      rw [hu2_eq] at hcop_u2_kY
      exact (hcop_u2_kY.coprime_dvd_left hpqB).symm
    have hcop_2kY : Nat.Coprime (2 ^ (r2 + 1) * kY) p := hcop_2r2.mul_left hcop_kY
    have hjeq := pp11_jacobi_modEq hdiv
    rw [pp11_jacobi_mul_sq hp_odd hcop_5r1, pp11_jacobi_mul_sq hp_odd hcop_2kY, hj_negt0] at hjeq
    exact ⟨hj_negt0, hjeq⟩
  -- Part II(7): ∀ p ∣ 10E + 1, p % 4 = 1 ∧ (q_B / p) = (2 * t₀ / p)
  have h10E1_primes : ∀ p : ℕ, p.Prime → p ∣ 10 * E + 1 →
      p % 4 = 1 ∧ jacobiSym (q_B : ℤ) p = jacobiSym ((2 * t₀ : ℕ) : ℤ) p := by
    intro p hp hp10E1
    have hp_ne2 : p ≠ 2 := by
      intro h2; subst h2
      rcases hp10E1 with ⟨q, hq⟩; omega
    have hp_ne5 : p ≠ 5 := by
      intro h5; subst h5
      rcases hp10E1 with ⟨q, hq⟩; omega
    have hp_odd : Odd p := hp.odd_of_ne_two hp_ne2
    -- 10E + 1 = (10^((e+1)/2))^2 + 1 → (-1 / p) = 1 → p % 4 = 1
    have hj_neg1 : jacobiSym (-1 : ℤ) p = 1 := by
      rcases he_odd with ⟨r, hr⟩
      have h10_sq : 10 * E = (10 ^ (r + 1)) ^ 2 := by
        dsimp [E]
        rw [hr, show 10 * 10 ^ (2 * r + 1) = 10 ^ (2 * (r + 1)) by ring, mul_comm 2 (r + 1), pow_mul]
      have hdiv : (p : ℤ) ∣ (-1 : ℤ) - ((10 ^ (r + 1) : ℕ) : ℤ) ^ 2 := by
        rcases hp10E1 with ⟨q, hq⟩
        refine ⟨-(q : ℤ), ?_⟩
        have h1 : 10 * (E : ℤ) + 1 = (p : ℤ) * (q : ℤ) := by exact_mod_cast hq
        have h2 : 10 * (E : ℤ) = ((10 ^ (r + 1) : ℕ) : ℤ) ^ 2 := by exact_mod_cast h10_sq
        linarith only [h1, h2]
      have hcop10 : Nat.Coprime 10 p := by
        rw [show (10 : ℕ) = 2 * 5 by decide]
        exact ((Nat.coprime_primes (by decide) hp).mpr (Ne.symm hp_ne2)).mul_left
          ((Nat.coprime_primes (by decide) hp).mpr (Ne.symm hp_ne5))
      rw [pp11_jacobi_modEq hdiv]
      simpa using pp11_jacobi_mul_sq (a := 1) hp_odd (hcop10.pow_left (r + 1))
    have hp_mod4 : p % 4 = 1 := by
      have h1 := hj_neg1
      rw [jacobiSym.at_neg_one hp_odd, ZMod.χ₄_nat_mod_four] at h1
      have hodd2 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
      have hlt : p % 4 < 4 := Nat.mod_lt p (by decide)
      interval_cases h4 : p % 4
      · omega
      · rfl
      · omega
      · exfalso; revert h1; decide
    -- Reduce (SS) mod p: q_B * kX^2 ≡ (-1) * (2 * t₀) * (2^r₂ * kY)^2 (mod p)
    rcases hL2_odd with ⟨r2, hr2⟩
    have h2L2_eq : 2 ^ L₂ = 2 * (2 ^ r2) ^ 2 := by
      rw [hr2, pp13_pow_odd]
    have hdiv : (p : ℤ) ∣
        (q_B : ℤ) * (kX : ℤ) ^ 2 -
          ((-1 : ℤ) * ((2 * t₀ : ℕ) : ℤ)) * ((2 ^ r2 * kY : ℕ) : ℤ) ^ 2 := by
      rcases hp10E1 with ⟨q, hq⟩
      refine ⟨(5 ^ (N / 2 + s₃) : ℤ) * (q : ℤ), ?_⟩
      have h1 : (5 ^ (N / 2 + s₃) : ℤ) * (10 * (E : ℤ) + 1) =
          (2 ^ L₂ : ℤ) * (t₀ : ℤ) * (kY : ℤ) ^ 2 + (q_B : ℤ) * (kX : ℤ) ^ 2 := by
        exact_mod_cast hSS_eq
      have h2 : (2 ^ L₂ : ℤ) = 2 * ((2 : ℤ) ^ r2) ^ 2 := by exact_mod_cast h2L2_eq
      have h3 : 10 * (E : ℤ) + 1 = (p : ℤ) * (q : ℤ) := by exact_mod_cast hq
      rw [h2, h3] at h1
      push_cast
      linear_combination -h1
    have hcop_E1_p : Nat.Coprime (E + 1) p := hcop_E1_10E1.coprime_dvd_right hp10E1
    have hcop_k0_p : Nat.Coprime k₀ p := hcop_E1_p.coprime_dvd_left ⟨t₀, hk0_t0.symm⟩
    have hcop_kX_p : Nat.Coprime kX p := hcop_k0_p.coprime_dvd_left ⟨kY, hk0_split⟩
    have hcop_kY_p : Nat.Coprime kY p := hcop_k0_p.coprime_dvd_left ⟨kX, by rw [hk0_split]; ring⟩
    have hcop_2r2_p : Nat.Coprime (2 ^ r2) p :=
      ((hp.coprime_iff_not_dvd.mpr (fun h2 => hp_ne2 (by
        have hle := Nat.le_of_dvd (by decide) h2; have hge := hp.two_le; omega))).symm).pow_left r2
    have hcop_2kY_p : Nat.Coprime (2 ^ r2 * kY) p := hcop_2r2_p.mul_left hcop_kY_p
    have hjeq := pp11_jacobi_modEq hdiv
    rw [pp11_jacobi_mul_sq hp_odd hcop_kX_p, pp11_jacobi_mul_sq hp_odd hcop_2kY_p,
      jacobiSym.mul_left, hj_neg1, one_mul] at hjeq
    exact ⟨hp_mod4, hjeq⟩
  exact ⟨⟨hv2_a, hv5_a, hap_eq1, hcop_qB_10E1⟩,
    ⟨hv5_pos_case, hv5_zero_case⟩,
    ⟨hv5_s3_par, hNs3_odd, hM2_ev, hL2_odd⟩,
    ⟨hqB_21, hqB_29, hqB_mod40, hqB_mod3⟩,
    ⟨ht0_primes, h11_not_t0⟩,
    hqB_primes,
    h10E1_primes⟩

/-! ### 8. Theorem P16(2): Dedicated `a = 10^e` Infinite `Φ₅`-Tower Closure Criterion -/

/-- Inductive core of **Theorem P16(2)**:
If `m ≥ 1` and every prime `p ∣ (10^m + 1)` satisfies `p % 40 ≠ 7 ∧ p % 40 ≠ 23`,
then for every `r : ℕ`, every prime `p ∣ (10^(m * 5^r) + 1)` satisfies
`p % 40 ≠ 7 ∧ p % 40 ≠ 23` (because every prime dividing `Φ₅(-y) = y⁴ - y³ + y² - y + 1`
satisfies `p % 5 = 1`, hence `p % 40 ∉ {7, 23}`). -/
private lemma pp16_phi5_tower_no_7_23 {m : ℕ} (hm_pos : 1 ≤ m)
    (hbase : ∀ p : ℕ, p.Prime → p ∣ 10 ^ m + 1 → p % 40 ≠ 7 ∧ p % 40 ≠ 23) :
    ∀ (r p : ℕ), p.Prime → p ∣ 10 ^ (m * 5 ^ r) + 1 → p % 40 ≠ 7 ∧ p % 40 ≠ 23 := by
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
    have hy3 : y ^ 3 ≤ y ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    have hy1 : y ≤ y ^ 4 - y ^ 3 + y ^ 2 := by
      have : y ≤ y ^ 2 := by nlinarith only [hy_ge10]
      omega
    have hphi5_nat : y ^ 5 + 1 = (y + 1) * (y ^ 4 - y ^ 3 + y ^ 2 - y + 1) := by
      zify [hy3, hy1]; ring
    rw [hphi5_nat] at hpdvd
    rcases hp.dvd_mul.mp hpdvd with hd1 | hd2
    · exact ih p hp hd1
    · -- Prime p ∣ (y^4 - y^3 + y^2 - y + 1) → p % 5 = 1 → p % 40 ≠ 7 ∧ p % 40 ≠ 23
      have h5_dvd_y : 5 ∣ y := by
        have h1 : 1 ≤ m * 5 ^ r := Nat.mul_pos hm_pos (by positivity)
        exact dvd_trans (by decide : 5 ∣ 10) (dvd_pow_self 10 (by omega))
      have hp_ne5 : p ≠ 5 := by
        intro h5; subst h5
        have h1 : (y ^ 4 - y ^ 3 + y ^ 2 - y + 1) % 5 = 1 := by
          rcases h5_dvd_y with ⟨q, hq⟩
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

/-- **Theorem P16(2) (Dedicated `a = 10^e` Infinite `Φ₅`-Tower Closure Criterion)**:
If `m ≥ 1` and every prime `p ∣ (10^m + 1)` satisfies `p % 40 ≠ 7 ∧ p % 40 ≠ 23`,
then for every `r : ℕ`, NO Base-10 coprime proportional-prefix solution `IsSolution a a a₃ b b b₃`
has `numDigits b = m * 5^r` and `a = 10 ^ numDigits b`. -/
theorem proportional_prefix_p16_a_eq_ten_pow_phi5_tower_false
    {m r a a₃ b b₃ : ℕ} (hm_pos : 1 ≤ m)
    (hbase : ∀ p : ℕ, p.Prime → p ∣ 10 ^ m + 1 → p % 40 ≠ 7 ∧ p % 40 ≠ 23)
    (h : IsSolution a a a₃ b b b₃) (he : numDigits b = m * 5 ^ r)
    (ha : a = 10 ^ numDigits b) : False := by
  have ⟨⟨_, hk0_t0, _, _, _, _, ht0_mod8, _, _, ht0_ge7⟩, _, _, _⟩ :=
    proportional_prefix_caseB_locks h
  have ⟨_, _, _, _, ⟨ht0_primes, _⟩, _, _⟩ :=
    proportional_prefix_p13_a_eq_ten_pow_rigidity h ha
  set k₀ := (b₃ / b) / (2 ^ (numDigits b₃ - 1) * 5 ^ (b₃ / b).factorization 5)
  set t₀ := (10 ^ numDigits b + 1) / k₀
  have ht0_dvd : t₀ ∣ 10 ^ (m * 5 ^ r) + 1 := ⟨k₀, by rw [← he, ← hk0_t0]; ring⟩
  -- Every prime p ∣ t₀ satisfies p % 40 ∈ {1, 9}
  have ht0_primes_1_9 : ∀ p : ℕ, p.Prime → p ∣ t₀ → p % 40 = 1 ∨ p % 40 = 9 := by
    intro p hp hpt0
    have h40 := ht0_primes p hp hpt0
    have hno723 := pp16_phi5_tower_no_7_23 hm_pos hbase r p hp (dvd_trans hpt0 ht0_dvd)
    omega
  -- Any positive n whose prime factors all lie in {1, 9} mod 40 lies in {1, 9} mod 40
  have hprod_mod40 : ∀ n : ℕ, 0 < n →
      (∀ p : ℕ, p.Prime → p ∣ n → p % 40 = 1 ∨ p % 40 = 9) →
      n % 40 = 1 ∨ n % 40 = 9 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn hpr
      by_cases hn1 : n = 1
      · subst hn1; exact Or.inl rfl
      · have hpf : n.minFac.Prime := Nat.minFac_prime hn1
        have hpdvd : n.minFac ∣ n := Nat.minFac_dvd n
        have hp40 := hpr n.minFac hpf hpdvd
        have hq_pos : 0 < n / n.minFac := Nat.div_pos (Nat.le_of_dvd hn hpdvd) hpf.pos
        have hq_lt : n / n.minFac < n := Nat.div_lt_self hn hpf.one_lt
        have hq40 := ih (n / n.minFac) hq_lt hq_pos
          (fun p hp hpq => hpr p hp (dvd_trans hpq (Nat.div_dvd_of_dvd hpdvd)))
        have hmul : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' hpdvd
        rw [← hmul, Nat.mul_mod]
        rcases hp40 with hp40 | hp40 <;> rcases hq40 with hq40 | hq40 <;>
          rw [hp40, hq40] <;> decide
  have ht0_mod40 := hprod_mod40 t₀ (by omega) ht0_primes_1_9
  rcases ht0_mod40 with h1 | h9 <;> omega



end ConcatConjecture
