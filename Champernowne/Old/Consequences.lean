module

public import Champernowne.Old.BaseChange
public import Champernowne.Old.Scale
public import Champernowne.Main.Closures
public import Champernowne.Digits.Consequences

/-! # Algebraic descent and prefix bounds on a common subsequence -/

@[expose] public noncomputable section

namespace Champernowne

open OrbitProof IntermediateField

theorem oldScale_descent {Ω : CoeffField} (hΩ : ST Ω) {N : ℕ → ℕ} (hN : StrictMono N)
    {x : ℂ} (hx : x ∈ acl (Ω ⊔ orbitField)) (hn : x ∈ orbitField ⊔ BOn N) :
    x ∈ acl orbitField := by
  by_contra h
  have ht : Transcendental orbitField x := fun ha => h (mem_acl.mpr ha)
  rw [← Old.sup_cast, mem_acl] at hx
  exact Old.descent (oldScale hΩ hN) le_sup_left hn ht hx

/-- The two prefix assertions for real elements of the old algebraic extension. -/
theorem oldScale_prefixes {Ω : CoeffField} (hΩ : ST Ω) (x : ℝ)
    (hx : (x : ℂ) ∈ acl (Ω ⊔ orbitField)) (ho : (x : ℂ) ∉ acl orbitField) :
    prefixConsequences x := by
  apply Digits.prefixConsequences_of_not_mem
  intro N hN hn
  exact ho (oldScale_descent hΩ hN hx ((le_sup_right : BOn N ≤ orbitField ⊔ BOn N) hn))

end Champernowne
