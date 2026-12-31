module

public import Champernowne.Transfer.Main
public import Champernowne.Main.FromTail
public import Champernowne.Main.Family
public import Champernowne.Core.Input

/-! # The moving-coefficient lower bound -/

@[expose] public noncomputable section

namespace Champernowne

theorem FullRank.moving {ι : Base → Type} {σ : (b : Base) → ι b → Mask}
    (hσ : FullRank σ) (N : ℕ → ℕ) (hN : StrictMono N) (Ω : CoeffField) (hΩ : ST₀ Ω) :
    Moving (family σ) N Ω :=
  moving_of_tail (Transfer.series_sequential hΩ σ hσ) hN

/-- Theorem D on any strictly increasing sequence of scales. -/
theorem theoremD (N : ℕ → ℕ) (hN : StrictMono N) (Ω : CoeffField) (hΩ : ST₀ Ω) :
    Moving codedFamily N Ω :=
  codeMask_fullRank.moving N hN Ω hΩ

theorem theoremD_classical (N : ℕ → ℕ) (hN : StrictMono N) : Moving codedFamily N ⊥ :=
  theoremD N hN ⊥ st₀_bot

end Champernowne
