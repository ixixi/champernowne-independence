module

public import Champernowne.Transfer.NonCancellation
public import Champernowne.Transfer.Tails
public import Champernowne.Blocks.Specialization

/-! # The numerical transfer for block series on any increasing scale -/

@[expose] public noncomputable section

namespace Champernowne.Transfer

open Filter Support Blocks

variable {ι : Base → Type} {Ω : CoeffField}

/-- The two inputs to numerical transfer are the uniform rate bound for
the unit frame and formal independence of the block series. -/
theorem sequential_of (σ : (b : Base) → ι b → Mask)
    (hp : ∀ {F : Ultrafilter ℕ} {N : ℕ → ℕ} (K : NumField) [NumberField K]
      (hN : Tendsto N (F : Filter ℕ) atTop), (frame K hN).Bound N Ω)
    (hi : ∀ {F : Ultrafilter ℕ} {N : ℕ → ℕ} (K : NumField) [NumberField K]
      (hN : Tendsto N (F : Filter ℕ) atTop) {V : Type} [Fintype V] (X : V ↪ Label ι),
      AlgebraicIndependent (regular (frame K hN).R₀.toSubring)
        (fun v => series K hN σ (X v))) :
    Sequential (fun a n => family σ a - (blockPrefix σ a n : ℂ)) Ω := by
  intro N hN V J _ _ X κ hk hl K _ m hm S b hb hsize
  obtain ⟨F, hF⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have hn : Tendsto N (F : Filter ℕ) atTop := hN.tendsto_atTop.mono_left hF
  exact not_rapid hn hF hm (hp K hn) hk hl hb hsize
    (x := fun v n => family σ (X v) - (blockPrefix σ (X v) (N n) : ℂ))
    (hi K hn X) (fun v => realizes_series K hn σ (X v) (series_rate K hn σ (X v)))

end Champernowne.Transfer
