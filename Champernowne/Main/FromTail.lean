module

public import Champernowne.Core.Translate
public import Champernowne.Blocks.PrefixHeight

/-! # Recovering the numerical values from block tails -/

@[expose] public noncomputable section

namespace Champernowne

variable {ι : Base → Type} {σ : (b : Base) → ι b → Mask} {Ω : CoeffField}

theorem moving_of_tail
    (ht : Sequential (fun a n => family σ a - (blockPrefix σ a n : ℂ)) Ω)
    {N : ℕ → ℕ} (hN : StrictMono N) : Moving (family σ) N Ω := by
  have h := ht.add_prefix (blockPrefix σ) (blockPrefix_height σ)
  simp only [add_sub_cancel] at h
  exact h.moving hN

end Champernowne
