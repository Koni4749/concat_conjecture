import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ConcatConjecture

/-- Number of base-10 digits of a positive natural number (no leading zeros). -/
def numDigits (n : ℕ) : ℕ :=
  (Nat.digits 10 n).length

/-- Base-10 concatenation of two natural numbers. -/
def concat2 (x y : ℕ) : ℕ :=
  x * 10 ^ (numDigits y) + y

/-- Base-10 concatenation of three natural numbers, e.g. `concat3 12 345 67 = 1234567`. -/
def concat3 (x y z : ℕ) : ℕ :=
  concat2 (concat2 x y) z

theorem concat3_eq (x y z : ℕ) :
    concat3 x y z =
      x * 10 ^ (numDigits y + numDigits z) + y * 10 ^ (numDigits z) + z := by
  unfold concat3 concat2
  rw [pow_add]
  ring

/-- A valid solution to the three-term decimal concatenation sum-of-squares equation. -/
def IsSolution (a₁ a₂ a₃ b₁ b₂ b₃ : ℕ) : Prop :=
  0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧
  0 < b₁ ∧ 0 < b₂ ∧ 0 < b₃ ∧
  Nat.Coprime a₁ b₁ ∧ Nat.Coprime a₂ b₂ ∧ Nat.Coprime a₃ b₃ ∧
  ((a₁ : ℚ) / b₁) ^ 2 + ((a₂ : ℚ) / b₂) ^ 2 + ((a₃ : ℚ) / b₃) ^ 2 =
    ((concat3 a₁ a₂ a₃ : ℚ) / (concat3 b₁ b₂ b₃ : ℚ)) ^ 2

/--
The Three-Term Decimal Concatenation Conjecture:
There do not exist positive integers `a₁, a₂, a₃, b₁, b₂, b₃` with `gcd(aᵢ, bᵢ) = 1`
such that `(a₁/b₁)² + (a₂/b₂)² + (a₃/b₃)² = (concat(a₁, a₂, a₃) / concat(b₁, b₂, b₃))²`.
-/
def Conjecture : Prop :=
  ∀ a₁ a₂ a₃ b₁ b₂ b₃ : ℕ, ¬ IsSolution a₁ a₂ a₃ b₁ b₂ b₃

/-! ### Sanity checks for the formalization (DO NOT EDIT `Statement.lean`) -/

example : concat3 12 345 67 = 1234567 := by decide

example : concat3 10 100 1 = 101001 := by decide

/-- Shows why `gcd(aᵢ, bᵢ) = 1` is essential: without coprimality, solutions exist. -/
example :
    ((3 : ℚ) / 1) ^ 2 + ((58 : ℚ) / 2) ^ 2 + ((72 : ℚ) / 16) ^ 2 =
      ((concat3 3 58 72 : ℚ) / (concat3 1 2 16 : ℚ)) ^ 2 := by
  have h1 : concat3 3 58 72 = 35872 := by decide
  have h2 : concat3 1 2 16 = 1216 := by decide
  rw [h1, h2]
  norm_num

end ConcatConjecture
