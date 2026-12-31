module

public import Champernowne.Order.Frequency
public import Champernowne.Digits.Radix

/-! # Concatenation in any order within each digit length -/

@[expose] public noncomputable section
namespace Champernowne.Ordering

open Filter Finset Digits

/-- A permutation of the offsets at each width. -/
abbrev BlockOrder (b : Base) := (j : ℕ) → Equiv.Perm (Fin (count b j))

variable (b : Base) (π : BlockOrder b)

/-- The integer written at slot `i` of the block of width `j+1`. -/
def entry (j i : ℕ) : ℕ :=
  b.val^j + if hi : i < count b j then (π j ⟨i,hi⟩).val else 0

lemma entry_eq {j i : ℕ} (hi : i < count b j) :
    entry b π j i = b.val^j + (π j ⟨i,hi⟩).val := by simp [entry,hi]

lemma entry_bounds {j i : ℕ} (hi : i < count b j) :
    b.val^j ≤ entry b π j i ∧ entry b π j i < b.val^(j+1) := by
  rw [entry_eq b π hi]
  have := count_add b j
  have := (π j ⟨i,hi⟩).isLt
  omega

/-- Position `k` in a string of `j+1` digits, most significant digit first. -/
def numeral (j n k : ℕ) : Fin b.val := ⟨(n / b.val^(j-k)) % b.val, Nat.mod_lt _ (base_pos b)⟩

/-- A canonical choice of the block containing position `m`. -/
def blockAt (m : ℕ) := (enclosing_block b m).choose

lemma blockAt_start {j i : ℕ} (hi : i < count b j) (k : Fin (j+1)) :
    blockAt b (start b j i + k.val) = j := by
  let m := start b j i + k.val
  have hl : N b.val j ≤ m := by unfold m start; omega
  have hu : m < N b.val (j+1) := by
    have hh := Nat.mul_le_mul_right (j+1) (show i+1 ≤ count b j from hi)
    rw [Nat.succ_mul] at hh
    unfold m start
    rw [N_step]
    omega
  have h : N b.val (blockAt b m) ≤ m ∧ m < N b.val (blockAt b m+1) :=
    (enclosing_block b m).choose_spec
  have h₁ := (N_strict b).lt_iff_lt.mp (h.1.trans_lt hu)
  have h₂ := (N_strict b).lt_iff_lt.mp (hl.trans_lt h.2)
  change blockAt b m = j
  omega

/-- Each block lists all its integers without reversing any individual numeral. -/
def concatenate (m : ℕ) : Fin b.val :=
  let j := blockAt b m
  let n := m - N b.val j
  numeral b j (entry b π j (n / (j+1))) (n % (j+1))

lemma concatenate_get {j i : ℕ} (hi : i < count b j) (k : Fin (j+1)) :
    concatenate b π (start b j i + k.val) = numeral b j (entry b π j i) k.val := by
  have h : start b j i + k.val - N b.val j = k.val + i*(j+1) := by unfold start; omega
  simp only [concatenate, blockAt_start b hi, h, Nat.add_mul_div_right _ _ (Nat.succ_pos j),
    Nat.div_eq_of_lt k.isLt, zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]

lemma leading_digit {j i : ℕ} (hi : i < count b j) :
    0 < (concatenate b π (start b j i)).val := by
  have h := concatenate_get b π hi ⟨0,by omega⟩
  simp only [Nat.add_zero] at h
  obtain ⟨hl,hu⟩ := entry_bounds b π hi
  have hd := pow_pos (base_pos b) j
  have ht : entry b π j i / b.val^j < b.val :=
    (Nat.div_lt_iff_lt_mul hd).mpr (by simpa [pow_succ'] using hu)
  rw [h,numeral]
  simp only [Nat.sub_zero, Nat.mod_eq_of_lt ht]
  exact (Nat.le_div_iff_mul_le hd).mpr (by simpa using hl)

lemma numeral_prefix (j n : ℕ) (hn : n < b.val^(j+1)) (m : ℕ) (hm : m ≤ j+1) :
    prefixNat b (numeral b j n) m = n / b.val^(j+1-m) := by
  induction m with
  | zero => simp [prefixNat,Nat.div_eq_of_lt hn]
  | succ m ih =>
    rw [prefixNat, ih (by omega), numeral]
    simp only [Nat.add_sub_add_right]
    rw [show j+1-m = (j-m)+1 by omega,pow_succ,← Nat.div_div_eq_div_mul]
    exact Nat.div_add_mod _ _

lemma slot_prefix {j i : ℕ} (hi : i < count b j) :
    prefixNat b (fun k => concatenate b π (start b j i+k)) (j+1) = entry b π j i := by
  have he (m : ℕ) (hm : m ≤ j+1) :
      prefixNat b (fun k => concatenate b π (start b j i+k)) m =
        prefixNat b (numeral b j (entry b π j i)) m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [prefixNat, prefixNat, ih (by omega)]
      exact congrArg (fun a : Fin b.val => b.val * _ + a.val)
        (concatenate_get b π hi ⟨m,hm⟩)
  rw [he _ le_rfl, numeral_prefix b _ _ (entry_bounds b π hi).2 _ le_rfl]
  simp

lemma distinct_concatenate : DistinctBlocks b (concatenate b π) := by
  intro j i hi k hk h
  have hi' := mem_range.mp hi
  have hk' := mem_range.mp hk
  have he (m : ℕ) (hm : m ≤ j+1) :
      prefixNat b (fun t => concatenate b π (start b j i+t)) m =
        prefixNat b (fun t => concatenate b π (start b j k+t)) m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [prefixNat, prefixNat, ih (by omega)]
      exact congrArg (fun a : Fin b.val => b.val * _ + a.val) (congrFun h ⟨m,hm⟩)
  have hx := he _ le_rfl
  rw [slot_prefix b π hi', slot_prefix b π hk', entry_eq b π hi', entry_eq b π hk'] at hx
  exact congrArg Fin.val ((π j).injective (Fin.ext (Nat.add_left_cancel hx)))

lemma DistinctBlocks.not_trailing_last {w : ℕ → Fin b.val} (hw : DistinctBlocks b w) :
    ∃ᶠ i in atTop, (w i).val + 1 < b.val := by
  by_contra! hh
  obtain ⟨m,hm⟩ := eventually_atTop.mp hh
  let j := m+1
  have hj : 1 < count b j := (Nat.one_lt_pow (by unfold j; omega)
    (base_gt b)).trans_le (pow_le_count b j)
  have hN : m ≤ N b.val j :=
    (Nat.le_succ m).trans ((N_strict b).id_le j)
  have he : slot b w j 0 = slot b w j 1 := by
    funext k
    apply Fin.ext
    change (w (start b j 0+k.val)).val = (w (start b j 1+k.val)).val
    have h₀ := hm (start b j 0+k.val) (by unfold start; omega)
    have h₁ := hm (start b j 1+k.val) (by unfold start; omega)
    omega
  exact Nat.zero_ne_one (hw j (mem_range.mpr (count_pos b j)) (mem_range.mpr hj) he)

def permuted : ℝ := digitsValue b (concatenate b π)

theorem permuted_digits : digit b (permuted b π) = concatenate b π :=
  digit_digitsValue b _ ((distinct_concatenate b π).not_trailing_last b)

theorem permuted_normal : Normal b (permuted b π) := by
  rw [Normal, permuted_digits]
  exact (distinct_concatenate b π).normal

end Champernowne.Ordering
