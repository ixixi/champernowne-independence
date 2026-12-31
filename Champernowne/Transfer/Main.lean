module

public import Champernowne.Transfer.Reduction
public import Champernowne.Transfer.TwoFour
public import Champernowne.Blocks.Pole
public import Champernowne.Support.Theorem

/-! # Sequential non-cancellation of the translated block values -/

@[expose] public noncomputable section

namespace Champernowne.Transfer

open Support Blocks

/-- The block tails on every increasing scale satisfy sequential
non-cancellation. The sole field hypothesis is the projective input. -/
theorem series_sequential {ι : Base → Type} {Ω : CoeffField}
    (hΩ : ST₀ Ω) (σ : (b : Base) → ι b → Mask) (hs : FullRank σ) :
    Sequential (fun a n => family σ a - (blockPrefix σ a n : ℂ)) Ω := by
  apply sequential_of σ
  · intro F M K _ hM
    exact frame_bound (K := K) hM hΩ
  · intro F M K _ hM I _ e
    exact series_independent K hM σ hs (regular (frame K hM).R₀.toSubring)
      (fun _ hx => mem_regular.mp hx) e

end Champernowne.Transfer
