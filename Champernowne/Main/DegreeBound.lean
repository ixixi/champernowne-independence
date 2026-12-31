module

public import Champernowne.Main.Moving
public import Mathlib.Data.Finsupp.Weight

/-! # Specialization to all monomials up to a prescribed degree -/

@[expose] public noncomputable section

namespace Champernowne

open OrbitProof Filter NumberField

def monomials (V : Type) [Fintype V] (d : ℕ) : Finset (V →₀ ℕ) :=
  (Finsupp.finite_of_degree_le (σ := V) d).toFinset

@[simp] theorem mem_monomials {V : Type} [Fintype V] (μ : V →₀ ℕ) (d : ℕ) :
    μ ∈ monomials V d ↔ μ.degree ≤ d :=
  Set.Finite.mem_toFinset _

theorem theoremD_degree (N : ℕ → ℕ) (hN : StrictMono N) (Ω : CoeffField) (hΩ : ST₀ Ω)
    (V J L : Type) [Fintype V] [Fintype J] [Fintype L]
    (X : V ↪ CLabel) (κ : J → ℂ) (hκ : ∀ j, κ j ∈ Ω) (hli : LinearIndependent k κ)
    (β : L → ℂ) (hβ : ∀ l, β l ∈ BOn N)
    (K : NumField) [NumberField K] (d : ℕ) (D : ℝ) (hD : 0 < D) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop, ∀ a : J → (V →₀ ℕ) → L → ℂ,
      (∀ j μ, μ.degree ≤ d → ∀ l, a j μ l ∈ K ∧ absLogHeight₁ (a j μ l) ≤ D * N n) →
      (∃ j μ, μ.degree ≤ d ∧ Real.exp (-D * N n) ≤ ‖combine β a j μ‖) →
      Real.exp (-A * N n) ≤ ‖PolySum (monomials V d) κ (combine β a) (codedFamily ∘ X)‖ := by
  simpa only [HasSize, mem_monomials] using
    theoremD N hN Ω hΩ V J L X κ hκ hli β hβ K (monomials V d) D hD

end Champernowne
