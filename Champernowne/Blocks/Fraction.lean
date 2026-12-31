module

public import Champernowne.Blocks.Pole
public import Champernowne.Transfer.Hahn

/-!
# The full family over the field of regular series fractions
-/

@[expose] public noncomputable section
namespace Champernowne.Blocks

open Filter
open Support (frame)

variable {F : Ultrafilter ℕ} {M : ℕ → ℕ} (K : NumField) [NumberField K]
variable (hM : Tendsto M (F : Filter ℕ) atTop)
variable {ι : Base → Type} (σ : (b : Base) → ι b → Mask) (hs : FullRank σ)

include hs in
/-- No finiteness restriction on the label set is needed. -/
theorem series_family :
    AlgebraicIndependent (Transfer.regular (frame K hM).R₀.toSubring) (series K hM σ) := by
  apply algebraicIndependent_of_finite_type
  intro t ht
  let := ht.fintype
  exact series_independent K hM σ hs (Transfer.regular (frame K hM).R₀.toSubring)
    (fun _ hx => Transfer.mem_regular.mp hx) (Function.Embedding.subtype _)

section

variable {B : Type} [Field B] (A : Subring B)

def IndependentOverFractions {J : Type} (x : J → B) : Prop :=
    letI := FractionRing.liftAlgebra A B
    AlgebraicIndependent (FractionRing A) x

theorem extend_fraction {J : Type} (x : J → B) (h : AlgebraicIndependent A x) :
    IndependentOverFractions A x := by
  let := FractionRing.liftAlgebra A B
  let : Algebra.IsAlgebraic A (FractionRing A) :=
    IsFractionRing.comap_isAlgebraic_iff.mpr
      (inferInstance : Algebra.IsAlgebraic (FractionRing A) (FractionRing A))
  exact h.extendScalars _

end

include hs in
/-- The coefficients are fractions of series with unit-algebra coefficients.
Their denominators may depend on all weights of the coefficient series. -/
theorem series_fraction :
    IndependentOverFractions (Transfer.regular (frame K hM).R₀.toSubring) (series K hM σ) :=
  extend_fraction _ _ (series_family K hM σ hs)

end Champernowne.Blocks
