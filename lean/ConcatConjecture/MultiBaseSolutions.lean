/-
  MultiBaseSolutions.lean
  Formal Lean 4.36.0 certification of 99 distinct coprime multi-base solutions across
  five flagship families:
  - Base 8  (68 coprime solutions): a = (403, 3966, 1505083), b = g * (6, 1, 896)
  - Base 15 ( 2 coprime solutions): a = (1, 456, 2041),       b = k * (1, 35, 300)
  - Base 16 (10 coprime solutions): a = (43, 640, 2197),      b = k * (6, 7, 32)  [asymmetric escape!]
  - Base 18 ( 5 coprime solutions): a = (134, 12, 86143),     b = k * (5, 1, 180) [Branch DD, L !| B]
  - Base 23 (14 coprime solutions): a = (5, 85, 10405),       b = m * (1, 1, 138)

  Zero `sorry`, zero `admit`, zero `native_decide`, standard Lean axioms only.
-/
import ConcatConjecture.GeneralBaseLaws
import Mathlib.Tactic

namespace ConcatConjecture.MultiBase

/-- Universal denominator-scaling lemma for base-`β` concatenation equations:
    if `(a₁, a₂, a₃) / (c₁, c₂, c₃)` solves the cleared-denominator equation at widths
    `(e₂a, e₃a, e₂b, e₃b)`, then `(a₁, a₂, a₃) / (g * c₁, g * c₂, g * c₃)` solves it
    at the same widths for every `g : ℕ`. -/
theorem scale_denom_solution {β a₁ a₂ a₃ c₁ c₂ c₃ e₂a e₃a e₂b e₃b : ℕ}
    (hseed : isConcatSqSumB β a₁ a₂ a₃ c₁ c₂ c₃ e₂a e₃a e₂b e₃b) (g : ℕ) :
    isConcatSqSumB β a₁ a₂ a₃ (g * c₁) (g * c₂) (g * c₃) e₂a e₃a e₂b e₃b := by
  simp only [isConcatSqSumB, concat3B] at hseed ⊢
  have hmul :
      (a₁ * (g * c₂) * (g * c₃)) ^ 2 +
      (a₂ * (g * c₁) * (g * c₃)) ^ 2 +
      (a₃ * (g * c₁) * (g * c₂)) ^ 2
      = g ^ 4 * ((a₁ * c₂ * c₃) ^ 2 + (a₂ * c₁ * c₃) ^ 2 + (a₃ * c₁ * c₂) ^ 2) := by
    ring
  have hB :
      g * c₁ * β ^ (e₂b + e₃b) + g * c₂ * β ^ e₃b + g * c₃
      = g * (c₁ * β ^ (e₂b + e₃b) + c₂ * β ^ e₃b + c₃) := by
    ring
  have hR :
      ((a₁ * β ^ (e₂a + e₃a) + a₂ * β ^ e₃a + a₃) * (g * c₁) * (g * c₂) * (g * c₃)) ^ 2
      = g ^ 6 * ((a₁ * β ^ (e₂a + e₃a) + a₂ * β ^ e₃a + a₃) * c₁ * c₂ * c₃) ^ 2 := by
    ring
  rw [hmul, hB, hR]
  calc
    g ^ 4 * ((a₁ * c₂ * c₃) ^ 2 + (a₂ * c₁ * c₃) ^ 2 + (a₃ * c₁ * c₂) ^ 2)
        * (g * (c₁ * β ^ (e₂b + e₃b) + c₂ * β ^ e₃b + c₃)) ^ 2
      = g ^ 6 * (((a₁ * c₂ * c₃) ^ 2 + (a₂ * c₁ * c₃) ^ 2 + (a₃ * c₁ * c₂) ^ 2)
          * (c₁ * β ^ (e₂b + e₃b) + c₂ * β ^ e₃b + c₃) ^ 2) := by ring
    _ = g ^ 6 * ((a₁ * β ^ (e₂a + e₃a) + a₂ * β ^ e₃a + a₃) * c₁ * c₂ * c₃) ^ 2 := by
        rw [hseed]

/-! ### 1. Base 8: 68 Coprime Solutions (`a = (403, 3966, 1505083), b = g * (6, 1, 896)`) -/

theorem base8_seed_identity :
    isConcatSqSumB 8 403 3966 1505083 6 1 896 4 7 3 6 := by
  norm_num [isConcatSqSumB, concat3B]

theorem base8_a_digits :
    hasDigitsB 8 403 3 ∧ hasDigitsB 8 3966 4 ∧ hasDigitsB 8 1505083 7 := by
  norm_num [hasDigitsB]

def base8_coprime_gs : List ℕ :=
  [67, 71, 73, 77, 79, 83, 85, 89, 95, 97, 101, 103, 107, 109, 113, 115, 119,
   121, 125, 127, 131, 133, 137, 139, 145, 149, 151, 157, 161, 163, 167, 173,
   175, 179, 181, 185, 187, 191, 193, 197, 199, 203, 205, 209, 211, 215, 223,
   227, 229, 233, 235, 239, 241, 245, 251, 253, 257, 259, 263, 265, 269, 271,
   275, 277, 281, 283, 287, 289]

theorem base8_coprime_gs_card :
    base8_coprime_gs.length = 68 ∧ base8_coprime_gs.Nodup := by
  decide

private theorem base8_all_68_check :
    ∀ g ∈ base8_coprime_gs,
      64 ≤ g ∧ g ≤ 292 ∧
      Nat.Coprime 403 (g * 6) ∧
      Nat.Coprime 3966 (g * 1) ∧
      Nat.Coprime 1505083 (g * 896) := by
  decide

/-- Formal certification of all 68 distinct coprime Base-8 solutions. -/
theorem base8_all_68_solutions :
    ∀ g ∈ base8_coprime_gs,
      Nat.Coprime 403 (g * 6) ∧
      Nat.Coprime 3966 (g * 1) ∧
      Nat.Coprime 1505083 (g * 896) ∧
      (hasDigitsB 8 (g * 6) 3 ∨ hasDigitsB 8 (g * 6) 4) ∧
      hasDigitsB 8 (g * 1) 3 ∧
      hasDigitsB 8 (g * 896) 6 ∧
      isConcatSqSumB 8 403 3966 1505083 (g * 6) (g * 1) (g * 896) 4 7 3 6 := by
  intro g hg
  obtain ⟨hlo, hhi, hc1, hc2, hc3⟩ := base8_all_68_check g hg
  refine ⟨hc1, hc2, hc3, ?_, ?_, ?_, scale_denom_solution base8_seed_identity g⟩
  · by_cases h : g ≤ 85
    · left; constructor <;> norm_num <;> omega
    · right; constructor <;> norm_num <;> omega
  · constructor <;> norm_num <;> omega
  · constructor <;> norm_num <;> omega

/-! ### 2. Base 15: 2 Coprime Solutions (`a = (1, 456, 2041), b = k * (1, 35, 300)`) -/

theorem base15_seed_identity :
    isConcatSqSumB 15 1 456 2041 1 35 300 3 3 2 3 := by
  norm_num [isConcatSqSumB, concat3B]

theorem base15_a_digits :
    hasDigitsB 15 1 1 ∧ hasDigitsB 15 456 3 ∧ hasDigitsB 15 2041 3 := by
  norm_num [hasDigitsB]

def base15_coprime_ks : List ℕ := [1, 5]

theorem base15_coprime_ks_card :
    base15_coprime_ks.length = 2 ∧ base15_coprime_ks.Nodup := by
  decide

private theorem base15_all_2_check :
    ∀ k ∈ base15_coprime_ks,
      1 ≤ k ∧ k ≤ 6 ∧
      Nat.Coprime 1 (k * 1) ∧
      Nat.Coprime 456 (k * 35) ∧
      Nat.Coprime 2041 (k * 300) := by
  decide

/-- Formal certification of both coprime Base-15 solutions (`k ∈ {1, 5}`). -/
theorem base15_all_2_solutions :
    ∀ k ∈ base15_coprime_ks,
      Nat.Coprime 1 (k * 1) ∧
      Nat.Coprime 456 (k * 35) ∧
      Nat.Coprime 2041 (k * 300) ∧
      hasDigitsB 15 (k * 1) 1 ∧
      hasDigitsB 15 (k * 35) 2 ∧
      hasDigitsB 15 (k * 300) 3 ∧
      isConcatSqSumB 15 1 456 2041 (k * 1) (k * 35) (k * 300) 3 3 2 3 := by
  intro k hk
  obtain ⟨hlo, hhi, hc1, hc2, hc3⟩ := base15_all_2_check k hk
  refine ⟨hc1, hc2, hc3, ?_, ?_, ?_, scale_denom_solution base15_seed_identity k⟩
  · constructor <;> norm_num <;> omega
  · constructor <;> norm_num <;> omega
  · constructor <;> norm_num <;> omega

/-! ### 3. Base 16: 10 Asymmetric Coprime Solutions (`a = (43, 640, 2197), b = k * (6, 7, 32)`) -/

theorem base16_seed_identity :
    isConcatSqSumB 16 43 640 2197 6 7 32 3 3 2 3 := by
  norm_num [isConcatSqSumB, concat3B]

theorem base16_a_digits :
    hasDigitsB 16 43 2 ∧ hasDigitsB 16 640 3 ∧ hasDigitsB 16 2197 3 := by
  norm_num [hasDigitsB]

def base16_coprime_ks : List ℕ := [9, 11, 17, 19, 21, 23, 27, 29, 31, 33]

theorem base16_coprime_ks_card :
    base16_coprime_ks.length = 10 ∧ base16_coprime_ks.Nodup := by
  decide

private theorem base16_all_10_check :
    ∀ k ∈ base16_coprime_ks,
      8 ≤ k ∧ k ≤ 36 ∧
      Nat.Coprime 43 (k * 6) ∧
      Nat.Coprime 640 (k * 7) ∧
      Nat.Coprime 2197 (k * 32) := by
  decide

/-- Formal certification of all 10 asymmetric coprime Base-16 solutions.
    Because `GeneralBaseLaws.thm3_cor_pow4_infinite_family` rules out symmetric
    `c₁ = c₂` A1 families in base `16 = 4²`, these escape via `(c₁, c₂) = (6, 7)`. -/
theorem base16_all_10_solutions :
    ∀ k ∈ base16_coprime_ks,
      Nat.Coprime 43 (k * 6) ∧
      Nat.Coprime 640 (k * 7) ∧
      Nat.Coprime 2197 (k * 32) ∧
      hasDigitsB 16 (k * 6) 2 ∧
      hasDigitsB 16 (k * 7) 2 ∧
      hasDigitsB 16 (k * 32) 3 ∧
      isConcatSqSumB 16 43 640 2197 (k * 6) (k * 7) (k * 32) 3 3 2 3 := by
  intro k hk
  obtain ⟨hlo, hhi, hc1, hc2, hc3⟩ := base16_all_10_check k hk
  refine ⟨hc1, hc2, hc3, ?_, ?_, ?_, scale_denom_solution base16_seed_identity k⟩
  · constructor <;> norm_num <;> omega
  · constructor <;> norm_num <;> omega
  · constructor <;> norm_num <;> omega

/-! ### 4. Base 18: 5 Branch-DD Coprime Solutions (`a = (134, 12, 86143), b = k * (5, 1, 180)`) -/

theorem base18_seed_identity :
    isConcatSqSumB 18 134 12 86143 5 1 180 1 4 1 3 := by
  norm_num [isConcatSqSumB, concat3B]

theorem base18_a_digits :
    hasDigitsB 18 134 2 ∧ hasDigitsB 18 12 1 ∧ hasDigitsB 18 86143 4 := by
  norm_num [hasDigitsB]

def base18_coprime_ks : List ℕ := [5, 7, 11, 13, 17]

theorem base18_coprime_ks_card :
    base18_coprime_ks.length = 5 ∧ base18_coprime_ks.Nodup := by
  decide

private theorem base18_all_5_check :
    ∀ k ∈ base18_coprime_ks,
      4 ≤ k ∧ k ≤ 17 ∧
      Nat.Coprime 134 (k * 5) ∧
      Nat.Coprime 12 (k * 1) ∧
      Nat.Coprime 86143 (k * 180) := by
  decide

/-- Formal certification of all 5 coprime Base-18 Branch-DD solutions (`L ∤ B`). -/
theorem base18_all_5_solutions :
    ∀ k ∈ base18_coprime_ks,
      Nat.Coprime 134 (k * 5) ∧
      Nat.Coprime 12 (k * 1) ∧
      Nat.Coprime 86143 (k * 180) ∧
      hasDigitsB 18 (k * 5) 2 ∧
      hasDigitsB 18 (k * 1) 1 ∧
      hasDigitsB 18 (k * 180) 3 ∧
      isConcatSqSumB 18 134 12 86143 (k * 5) (k * 1) (k * 180) 1 4 1 3 := by
  intro k hk
  obtain ⟨hlo, hhi, hc1, hc2, hc3⟩ := base18_all_5_check k hk
  refine ⟨hc1, hc2, hc3, ?_, ?_, ?_, scale_denom_solution base18_seed_identity k⟩
  · constructor <;> norm_num <;> omega
  · constructor <;> norm_num <;> omega
  · constructor <;> norm_num <;> omega

/-! ### 5. Base 23: 14 Coprime Solutions (`a = (5, 85, 10405), b = m * (1, 1, 138)`) -/

theorem base23_seed_identity :
    isConcatSqSumB 23 5 85 10405 1 1 138 2 3 1 3 := by
  norm_num [isConcatSqSumB, concat3B]

theorem base23_a_digits :
    hasDigitsB 23 5 1 ∧ hasDigitsB 23 85 2 ∧ hasDigitsB 23 10405 3 := by
  norm_num [hasDigitsB]

def base23_coprime_ms : List ℕ :=
  [4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 18, 19, 21, 22]

theorem base23_coprime_ms_card :
    base23_coprime_ms.length = 14 ∧ base23_coprime_ms.Nodup := by
  decide

private theorem base23_all_14_check :
    ∀ m ∈ base23_coprime_ms,
      4 ≤ m ∧ m ≤ 22 ∧
      Nat.Coprime 5 (m * 1) ∧
      Nat.Coprime 85 (m * 1) ∧
      Nat.Coprime 10405 (m * 138) := by
  decide

/-- Formal certification of all 14 coprime Base-23 solutions (`68 + 2 + 10 + 5 + 14 = 99` total). -/
theorem base23_all_14_solutions :
    ∀ m ∈ base23_coprime_ms,
      Nat.Coprime 5 (m * 1) ∧
      Nat.Coprime 85 (m * 1) ∧
      Nat.Coprime 10405 (m * 138) ∧
      hasDigitsB 23 (m * 1) 1 ∧
      hasDigitsB 23 (m * 1) 1 ∧
      hasDigitsB 23 (m * 138) 3 ∧
      isConcatSqSumB 23 5 85 10405 (m * 1) (m * 1) (m * 138) 2 3 1 3 := by
  intro m hm
  obtain ⟨hlo, hhi, hc1, hc2, hc3⟩ := base23_all_14_check m hm
  refine ⟨hc1, hc2, hc3, ?_, ?_, ?_, scale_denom_solution base23_seed_identity m⟩
  · constructor <;> norm_num <;> omega
  · constructor <;> norm_num <;> omega
  · constructor <;> norm_num <;> omega

end ConcatConjecture.MultiBase
