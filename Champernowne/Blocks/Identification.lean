module

public import Champernowne.Blocks.Convergence

/-! # Identifying the rational block sums with the indexed family -/

@[expose] public noncomputable section

namespace Champernowne

open Finset

theorem rationalBlock_forward (b : Base) (r j : ℕ) :
    (rationalBlock b r false j : ℝ) = momentBlock b.val r j := by
  simp [rationalBlock, blockEntry, momentBlock]

theorem rationalBlock_change (b : Base) (rev : Bool) (j : ℕ) :
    (rationalBlock b 1 rev j : ℝ) - (rationalBlock b 1 false j : ℝ) =
      if rev then changeBlock b.val j else 0 := by
  cases rev with
  | false => simp
  | true =>
    simp only [rationalBlock, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
      ↓reduceIte, ← sum_sub_distrib, changeBlock]
    apply sum_congr rfl
    intro h hh
    have hh' := mem_range.mp hh
    have hb := Nat.pow_le_pow_right (show 1 ≤ b.val by have := b.property; omega)
      (show j ≤ j+1 by omega)
    rw [← sub_div]
    congr 1
    simp only [blockEntry, ↓reduceIte, Bool.false_eq_true, pow_one,
      Nat.cast_sub (show h ≤ b.val^(j+1)-1 by omega),
      Nat.cast_sub (show 1 ≤ b.val^(j+1) by omega), Nat.cast_sub hb,
      Nat.cast_one, Nat.cast_add, Nat.cast_pow]
    ring

theorem summable_momentBlock (b : Base) (r : ℕ) : Summable (momentBlock b.val r) := by
  simpa only [rationalBlock_forward] using summable_rationalBlock b r (fun _ => false)

theorem summable_masked_change (b : Base) (mask : Mask) :
    Summable (fun j => if mask (j+1) then changeBlock b.val j else 0) := by
  simpa only [rationalBlock_change] using
    (summable_rationalBlock b 1 mask).sub (summable_rationalBlock b 1 (fun _ => false))

theorem ordered_blocks (b : Base) (mask : Mask) :
    ordered b mask = ∑' j, (rationalBlock b 1 (mask (j+1)) j : ℂ) := by
  rw [ordered, moment, change, ← Complex.ofReal_add, ← Summable.tsum_add
    (summable_momentBlock b 1) (summable_masked_change b mask), Complex.ofReal_tsum]
  apply tsum_congr
  intro j
  rw [← rationalBlock_change, rationalBlock_forward b 1 j, add_sub_cancel,
    Complex.ofReal_ratCast]

theorem family_blocks {ι : Base → Type} (σ : (b : Base) → ι b → Mask) (a : Label ι) :
    family σ a = ∑' j,
      (rationalBlock a.fst (blockDegree a) (blockMask σ a (j+1)) j : ℂ) := by
  rcases a with ⟨b, r|i⟩
  · simp only [family, moment, Complex.ofReal_tsum, blockDegree, blockMask]
    apply tsum_congr
    intro j
    rw [← rationalBlock_forward, Complex.ofReal_ratCast]
  · exact ordered_blocks b (σ b i)

end Champernowne
