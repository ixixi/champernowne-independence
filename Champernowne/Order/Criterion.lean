module

public import Champernowne.Order.Linear

/-! # Equivalence of the ordering criteria -/

@[expose] public noncomputable section
namespace Champernowne

/-- The moving bound on every sequence of scales with all allowed coefficient fields. -/
def AllMoving {α : Type} (f : α → ℂ) : Prop :=
  ∀ N, StrictMono N → ∀ Ω, ST₀ Ω → Moving f N Ω

/-- The elementary part of Theorem E, isolating use of the moving bound. -/
theorem criterion_of_moving {I : Base → Type} (σ : (b : Base) → I b → Mask)
    (hm : FullRank σ → AllMoving (family σ)) :
    List.TFAE [FullRank σ, AllMoving (family σ), IntegerBound (family σ), LinearTest (family σ)] := by
  tfae_have 1 → 2 := hm
  tfae_have 2 → 3 := fun h => (h id strictMono_id ⊥ st₀_bot).integerBound
  tfae_have 3 → 4 := fun h => h.linearTest (family_real σ)
  tfae_have 4 → 1 := LinearTest.fullRank
  tfae_finish

end Champernowne
