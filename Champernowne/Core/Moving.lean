module

public import Champernowne.Core.Basic

/-! # The uniform inequality and its sequential form -/

@[expose] public noncomputable section

namespace Champernowne

open OrbitProof Filter NumberField MvPolynomial

/-- Allow the target in Definition 2.1 to vary with the scale. -/
def VarApproxAt {I : Type} (N : ℕ → ℕ) (K : NumField) (m : ℕ)
    (y : I → ℕ → ℂ) (z : ℕ → ℂ) (A : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (i : J → I) (c u : J → ℕ → ℂ),
    (∀ j, (∀ n, c j n ∈ K) ∧ (Set.range (c j)).Finite) ∧
    (∀ j, UnitSeq N K m (u j)) ∧
    ∀ᶠ n in atTop, ‖z n - ∑ j, y (i j) n * (c j n * u j n)‖ ≤
      Real.exp (-(A : ℝ) * N n)

/-- Representation with a fixed field and fixed allowed finite places. -/
def VarRep (N : ℕ → ℕ) (K : NumField) (m : ℕ) (z : ℕ → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (y : I → ℕ → ℂ),
    (∀ i, (∀ n, y i n ∈ K) ∧ HeightO N (y i)) ∧
    ∀ A : ℕ, VarApproxAt N K m y z A

variable {V J L α : Type}

/-- A linear combination of polynomials with a common finite set of exponents. -/
def PolySum [Fintype J] (S : Finset (V →₀ ℕ)) (κ : J → ℂ)
    (b : J → (V →₀ ℕ) → ℂ) (x : V → ℂ) : ℂ :=
  ∑ j, κ j * ∑ μ ∈ S, b j μ * eval x (monomial μ 1)

def combine [Fintype L] (β : L → ℂ) (a : J → (V →₀ ℕ) → L → ℂ)
    (j : J) (μ : V →₀ ℕ) : ℂ := ∑ l, a j μ l * β l

def HasSize (S : Finset (V →₀ ℕ)) (b : J → (V →₀ ℕ) → ℂ) (D : ℝ) (n : ℕ) : Prop :=
  ∃ j μ, μ ∈ S ∧ Real.exp (-D * n) ≤ ‖b j μ‖

/-- Theorem D.  In finitely many variables one may prescribe any finite set
of monomials.  In particular this includes all monomials up to a fixed degree. -/
def Moving (f : α → ℂ) (N : ℕ → ℕ) (Ω : CoeffField) : Prop :=
  ∀ (V J L : Type) [Fintype V] [Fintype J] [Fintype L]
    (X : V ↪ α) (κ : J → ℂ), (∀ j, κ j ∈ Ω) → LinearIndependent k κ →
    ∀ (β : L → ℂ), (∀ l, β l ∈ BOn N) →
    ∀ (K : NumField) [NumberField K] (S : Finset (V →₀ ℕ)) (D : ℝ), 0 < D →
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop, ∀ a : J → (V →₀ ℕ) → L → ℂ,
      (∀ j μ, μ ∈ S → ∀ l, a j μ l ∈ K ∧ absLogHeight₁ (a j μ l) ≤ D * N n) →
      HasSize S (combine β a) D (N n) →
      Real.exp (-A * N n) ≤ ‖PolySum S κ (combine β a) (f ∘ X)‖

/-- Faster than every fixed exponential rate on this sequence. -/
def Rapid (N : ℕ → ℕ) (z : ℕ → ℂ) : Prop :=
  ∀ A : ℕ, ∀ᶠ n in atTop, ‖z n‖ ≤ Real.exp (-(A : ℝ) * N n)

end Champernowne
