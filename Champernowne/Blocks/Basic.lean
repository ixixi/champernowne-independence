module

public import Champernowne.Core.Basic

/-!
# Digit blocks

Index `j` refers to the block of integers with `j+1` digits.
A mask is indexed by digit length itself, so its entry at zero is unused.
-/

@[expose] public noncomputable section

namespace Champernowne

open Finset

/-- Total number of digits through the block of length `j`. -/
def N (b j : ℕ) : ℕ := ∑ i ∈ range j, (b ^ (i+1) - b ^ i) * (i+1)

@[simp] theorem N_zero (b : ℕ) : N b 0 = 0 := by simp [N]

theorem N_succ (b j : ℕ) :
    N b (j+1) = N b j + (b ^ (j+1) - b ^ j) * (j+1) :=
  sum_range_succ _ _

/-- Contribution of a block to the moment of degree `r`. -/
def momentBlock (b r j : ℕ) : ℝ :=
  ∑ h ∈ range (b ^ (j+1) - b ^ j),
    ((b : ℝ) ^ j + h) ^ r / (b : ℝ) ^ (N b j + (h+1) * (j+1))

/-- The change in a block upon reversal, with its original place value. -/
def changeBlock (b j : ℕ) : ℝ :=
  ∑ h ∈ range (b ^ (j+1) - b ^ j),
    (((b ^ (j+1) - b ^ j : ℕ) : ℝ) - 1 - 2 * h) /
      (b : ℝ) ^ (N b j + (h+1) * (j+1))

/-- The moments, including the ordinary Champernowne constant at `r = 1`. -/
def moment (b : Base) (r : ℕ) : ℂ := ((∑' j, momentBlock b.val r j : ℝ) : ℂ)

/-- Sum of the changes made by the indicated reversals. -/
def change (b : Base) (σ : Mask) : ℂ :=
  ((∑' j, (if σ (j+1) then changeBlock b.val j else 0) : ℝ) : ℂ)

/-- Concatenation in increasing order with the designated blocks reversed. -/
def ordered (b : Base) (σ : Mask) : ℂ := moment b 1 + change b σ

/-- Indexed family retaining its labels even when two masks agree. -/
def family {ι : Base → Type} (σ : (b : Base) → ι b → Mask) : Label ι → ℂ
  | ⟨b, .inl r⟩ => moment b r
  | ⟨b, .inr i⟩ => ordered b (σ b i)

end Champernowne
