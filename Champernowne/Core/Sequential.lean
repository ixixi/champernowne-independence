module

public import Champernowne.Core.Scale

/-! # Sequential non-cancellation -/

@[expose] public noncomputable section

namespace Champernowne

open Filter OrbitProof

/-- No superexponential cancellation after extraction and translation. -/
def Sequential {α : Type} (f : α → ℕ → ℂ) (Ω : CoeffField) : Prop :=
  ∀ (N : ℕ → ℕ), StrictMono N →
  ∀ (V J : Type) [Fintype V] [Fintype J] (X : V ↪ α) (κ : J → ℂ),
    (∀ j, κ j ∈ Ω) → LinearIndependent k κ →
    ∀ (K : NumField) [NumberField K] (m : ℕ), 0 < m →
    ∀ (S : Finset (V →₀ ℕ)) (b : J → (V →₀ ℕ) → ℕ → ℂ),
      (∀ j μ, μ ∈ S → VarRep N K m (b j μ)) →
      (∃ D : ℝ, ∀ᶠ n in atTop, HasSize S (fun j μ => b j μ n) D (N n)) →
      ¬ Rapid N (fun n => PolySum S κ (fun j μ => b j μ n) (fun v => f (X v) (N n)))

end Champernowne
