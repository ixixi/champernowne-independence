module

public import Champernowne.Order.Concatenate
public import Champernowne.Order.Variation
public import Champernowne.Order.Code

/-! # The normal expansions of ordered Champernowne constants -/

@[expose] public noncomputable section
namespace Champernowne.Ordering

open Finset Filter Digits Topology

variable (b : Base) (π : BlockOrder b)

lemma slot_value {j i : ℕ} (hi : i < count b j) :
    ∑ k ∈ range (j+1), Real.ofDigitsTerm (concatenate b π) (start b j i+k) =
      entry b π j i * place b j (i+1) := by
  have hb := base_real_pos b
  have he := prefixNat_eq b (fun k => concatenate b π (start b j i+k)) (j+1)
  rw [slot_prefix b π hi] at he
  have hs (k : ℕ) :
      Real.ofDigitsTerm (concatenate b π) (start b j i+k) =
        Real.ofDigitsTerm (fun t => concatenate b π (start b j i+t)) k /
          (b.val : ℝ)^(start b j i) := by
    simp only [Real.ofDigitsTerm, Nat.add_assoc (start b j i) k 1, pow_add _ (start b j i)]
    field_simp
  simp_rw [hs]
  rw [← Finset.sum_div, he, place, Nat.succ_mul, ← Nat.add_assoc,
    show N b.val j + i * (j+1) = start b j i from rfl, pow_add _ (start b j i)]
  field_simp

lemma part_value (j m : ℕ) (hm : m ≤ count b j) :
    ∑ t ∈ range (m * (j+1)), Real.ofDigitsTerm (concatenate b π) (N b.val j + t) =
      ∑ i ∈ range m, entry b π j i * place b j (i+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, ih (by omega), sum_range_succ _ m]
    simp_rw [← Nat.add_assoc (N b.val j)]
    exact congrArg (_ + ·) (slot_value b π hm)

/-- The mask acts on the integer order and leaves the digits of each
integer in their usual order. -/
def maskOrder (σ : Mask) : BlockOrder b :=
  fun j => if σ (j+1) then Fin.revPerm else Equiv.refl _

lemma mask_entry (σ : Mask) {j i : ℕ} (hi : i < count b j) :
    (entry b (maskOrder b σ) j i : ℝ) =
      (b.val : ℝ)^j + i + (if σ (j+1) then weight b j i else 0) := by
  rw [entry_eq b _ hi, maskOrder]
  split
  · simp only [Fin.revPerm_apply, Fin.val_rev, Nat.cast_add, Nat.cast_pow,
      Nat.cast_sub (show i+1 ≤ count b j from hi), Nat.cast_one, weight]
    ring
  · simp

lemma mask_block_sum (σ : Mask) (j : ℕ) :
    ∑ t ∈ range (count b j*(j+1)),
        Real.ofDigitsTerm (concatenate b (maskOrder b σ)) (N b.val j+t) =
      momentBlock b.val 1 j + (if σ (j+1) then changeBlock b.val j else 0) := by
  rw [part_value b _ _ _ le_rfl, change_eq]
  have h₁ : momentBlock b.val 1 j =
      ∑ i ∈ range (count b j), ((b.val : ℝ)^j+i)*place b j (i+1) := by
    simp only [momentBlock,count,pow_one,place,mul_one_div]
  rw [h₁]
  calc
    _ = ∑ i ∈ range (count b j),
        (((b.val : ℝ)^j+i)+(if σ (j+1) then weight b j i else 0))*place b j (i+1) := by
      exact sum_congr rfl (fun i hi => by rw [mask_entry b σ (mem_range.mp hi)])
    _ = _ := by split <;> simp [add_mul,sum_add_distrib]

lemma mask_prefix_sum (σ : Mask) (m : ℕ) :
    ∑ t ∈ range (N b.val m), Real.ofDigitsTerm (concatenate b (maskOrder b σ)) t =
      ∑ j ∈ range m, (momentBlock b.val 1 j + (if σ (j+1) then changeBlock b.val j else 0)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [N_step,sum_range_add,ih,mask_block_sum,sum_range_succ]

theorem ordered_eq_permuted (σ : Mask) :
    ordered b σ = (permuted b (maskOrder b σ) : ℂ) := by
  have h₁ := ((moment_one_summable b).hasSum.add (masked_summable b σ).hasSum).tendsto_sum_nat
  have h₂ := (Real.summable_ofDigitsTerm (digits := concatenate b (maskOrder b σ))).hasSum.tendsto_sum_nat
  have he := h₂.comp (N_strict b).tendsto_atTop
  simp only [Function.comp_def,mask_prefix_sum] at he
  rw [ordered,moment,change, ← Complex.ofReal_add, tendsto_nhds_unique h₁ he]
  rfl

theorem ordered_digits (σ : Mask) :
    digit b (ordered b σ).re = concatenate b (maskOrder b σ) := by
  rw [ordered_eq_permuted,Complex.ofReal_re,permuted_digits]

theorem ordered_normal (σ : Mask) : Normal b (ordered b σ).re := by
  rw [ordered_eq_permuted,Complex.ofReal_re]
  exact permuted_normal _ _

lemma no_reversal : ordered b (fun _ => false) = moment b 1 := by
  simp [ordered,change]

theorem moment_digits :
    digit b (moment b 1).re = concatenate b (fun _ => Equiv.refl _) := by
  rw [← no_reversal, ordered_digits]
  rfl

theorem moment_normal : Normal b (moment b 1).re := by
  rw [← no_reversal]
  exact ordered_normal _ _

theorem coded_normal (x : Mask) : Normal b (ordered b (codeMask x)).re := ordered_normal _ _

/-- The two numbers are normal in their common base, and their difference
is a Liouville number. -/
theorem squares_example :
    Normal b (ordered b squareMask).re ∧ Normal b (moment b 1).re ∧
    Liouville ((ordered b squareMask).re - (moment b 1).re) :=
  ⟨ordered_normal _ _, moment_normal _, squares_liouville _⟩

end Champernowne.Ordering
