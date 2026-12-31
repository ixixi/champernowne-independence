module

public import Champernowne.Support.Frame

/-! # A translation-invariant refinement of the order by weight -/

@[expose] public noncomputable section
namespace Champernowne.Support

open scoped Classical nonZeroDivisors

variable {Γ : Type} [AddCommGroup Γ]

theorem weight_order [IsAddTorsionFree Γ] (w : Γ →+ ℝ) :
    ∃ (_lo : LinearOrder Γ), IsOrderedAddMonoid Γ ∧ Monotone w := by
  let _ : HasUniqueDiv Γ := ⟨fun _ hn _ _ he =>
    eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) he⟩
  let V := LocalizedModule ℤ⁰ Γ
  let j := LocalizedModule.mkLinearMap ℤ⁰ Γ
  have hj : Function.Injective j := by
    intro x y he
    change LocalizedModule.mk x (1 : ℤ⁰) = LocalizedModule.mk y (1 : ℤ⁰) at he
    obtain ⟨c,hc⟩ := LocalizedModule.mk_eq.mp he
    rw [one_smul, one_smul] at hc
    exact zsmul_right_injective (nonZeroDivisors.ne_zero c.prop) hc
  let _ : Module ℚ V := Module.compHom V (Rat.castHom (FractionRing ℤ))
  let I := Module.Free.ChooseBasisIndex ℚ V
  let _ : LinearOrder I := linearOrderOfSTO WellOrderingRel
  let b := Module.Free.chooseBasis ℚ V
  let f : Γ → ℝ ×ₗ Lex (I →₀ ℚ) := fun x => toLex (w x, toLex (b.repr (j x)))
  have hf : Function.Injective f := by
    intro x y h
    exact hj (b.repr.injective (congrArg (fun t => ofLex (ofLex t).2) h))
  have hadd (x y : Γ) : f (x + y) = f x + f y := by
    unfold f
    rw [map_add, map_add, map_add]
    rfl
  let lo := LinearOrder.lift' f hf
  exact ⟨lo, Function.Injective.isOrderedAddMonoid f hadd (fun {_ _} => Iff.rfl),
    fun {x y} h => Prod.Lex.monotone_fst (f x) (f y) h⟩

end Champernowne.Support
