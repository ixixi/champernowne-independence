module

public import OrbitProof.Orbit.Basic

/-!
# Approximation along a sequence of scales

The scale sequence is strictly increasing in the theorems.  Starting the full
sequence with zero is immaterial since all analytic bounds are eventual.
-/

@[expose] public noncomputable section

namespace Champernowne

open OrbitProof Filter NumberField

abbrev Base := {b : ℕ // 2 ≤ b}
abbrev Mask := ℕ → Bool
abbrev Label (ι : Base → Type) := (b : Base) × (ℕ ⊕ ι b)
abbrev CoeffField := IntermediateField k ℂ
abbrev NumField := IntermediateField ℚ ℂ

/-- Linear height bound on the specified sequence of scales. -/
def HeightO (N : ℕ → ℕ) (x : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop, absLogHeight₁ (x n) ≤ C * N n

/-- A bounded-height unit sequence for a fixed set of finite places. -/
def UnitSeq (N : ℕ → ℕ) (K : NumField) (m : ℕ) (u : ℕ → ℂ) : Prop :=
  (∀ n, u n ∈ K) ∧ HeightO N u ∧ ∀ᶠ n in atTop, IsAuxUnit m (u n)

/-- One approximation at a specified precision.  Repeating an index of the
fixed list is allowed, including a different assignment at each precision. -/
def ApproxAt {I : Type} (N : ℕ → ℕ) (K : NumField) (m : ℕ)
    (y : I → ℕ → ℂ) (z : ℂ) (A : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (i : J → I) (c u : J → ℕ → ℂ),
    (∀ j, (∀ n, c j n ∈ K) ∧ (Set.range (c j)).Finite) ∧
    (∀ j, UnitSeq N K m (u j)) ∧
    ∀ᶠ n in atTop, ‖z - ∑ j, y (i j) n * (c j n * u j n)‖ ≤
      Real.exp (-(A : ℝ) * N n)

/-- Definition 2.1.  Increasing the integer precision absorbs fixed error
constants.  All coefficients and units take values in the same field. -/
def Represented (N : ℕ → ℕ) (z : ℂ) : Prop :=
  ∃ (K : NumField) (_ : NumberField K) (m : ℕ) (_ : 0 < m)
    (I : Type) (_ : Fintype I) (y : I → ℕ → ℂ),
    (∀ i, (∀ n, y i n ∈ K) ∧ HeightO N (y i)) ∧
    ∀ A : ℕ, ApproxAt N K m y z A

/-- Comparison field on a common sequence of scales. -/
def BOn (N : ℕ → ℕ) : CoeffField :=
  IntermediateField.adjoin k {z : ℂ | Represented N z}

/-- Comparison field on all integral scales. -/
abbrev B := BOn id

end Champernowne
