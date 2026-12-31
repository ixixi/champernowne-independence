module

public import Champernowne.Order.Estimates
public import Champernowne.Digits.Defs

/-! # The second moment of the number of occurrences of a finite word

We exchange a window with a free auxiliary word.  This involution proves
exact cancellation against every function of disjoint coordinates.
-/

@[expose] public noncomputable section

namespace Champernowne.Ordering

open Finset

abbrev Word (b : Base) (j : ℕ) := Fin j → Fin b.val

variable {b : Base} {h j : ℕ}

def mean (b : Base) (h : ℕ) : ℝ := ((b.val : ℝ)^h)⁻¹

lemma mean_pos : 0 < mean b h := inv_pos.mpr (pow_pos (base_real_pos b) _)
lemma mean_le : mean b h ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (base_real b).le)

def centered (u v : Word b h) : ℝ := (if v = u then 1 else 0) - mean b h

lemma centered_abs (u v : Word b h) : |centered u v| ≤ 1 := by
  have hp := mean_pos (b := b) (h := h)
  have hl := mean_le (b := b) (h := h)
  rw [centered, abs_le]
  split <;> constructor <;> linarith

lemma centered_sum (u : Word b h) : ∑ v, centered u v = 0 := by
  have hc : Fintype.card (Word b h) = b.val^h := by simp [Word]
  have hb := base_real_pos b
  simp only [centered, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, sum_const,
    card_univ, hc, nsmul_eq_mul, Nat.cast_pow, mean]
  field_simp
  ring

def exchange (e : Fin h ↪ Fin j) (p : Word b j × Word b h) : Word b j × Word b h :=
  (Function.extend e p.2 p.1, p.1 ∘ e)

lemma exchange_twice (e : Fin h ↪ Fin j) : Function.Involutive (exchange (b := b) e) := by
  rintro ⟨v,w⟩
  apply Prod.ext
  · funext i
    by_cases hi : ∃ k, e k = i
    · obtain ⟨k,rfl⟩ := hi
      exact e.injective.extend_apply _ _ _
    · simp only [exchange, Function.extend_apply' _ _ i hi]
  · funext i
    exact e.injective.extend_apply _ _ _

lemma weighted_centered_sum (u : Word b h) (e : Fin h ↪ Fin j) (g : Word b j → ℝ)
    (hg : ∀ v w, g (Function.extend e w v) = g v) :
    ∑ v, centered u (v ∘ e) * g v = 0 := by
  let E : Equiv.Perm (Word b j × Word b h) :=
    ⟨exchange e,exchange e,exchange_twice e,exchange_twice e⟩
  let G (p : Word b j × Word b h) := centered u (p.1 ∘ e) * g p.1
  have hswap (v : Word b j) (w : Word b h) : G (E (v,w)) = centered u w * g v := by
    have hw : Function.extend e w v ∘ e = w := funext (e.injective.extend_apply w v)
    change centered u (Function.extend e w v ∘ e) * g (Function.extend e w v) = _
    rw [hw,hg]
  have he := Equiv.sum_comp E G
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  simp only [hswap, ← sum_mul, centered_sum, zero_mul, sum_const_zero] at he
  have hh : Fintype.card (Word b h) = b.val^h := by simp [Word]
  simp only [G, sum_const, card_univ, hh, nsmul_eq_mul, ← mul_sum, Nat.cast_pow] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_pos (base_real_pos b) _).ne'

/-- The `h` consecutive coordinates starting at `i` inside a `j`-letter word. -/
def subword (i : ℕ) (hi : i+h ≤ j) : Fin h ↪ Fin j where
  toFun k := ⟨i+k.val, by omega⟩
  inj' := by intro k l he; apply Fin.ext; simpa using congrArg Fin.val he

/-- Starts which cross the right boundary are set aside. -/
def interior (u : Word b h) (v : Word b j) (i : ℕ) : ℝ :=
  if hi : i+h ≤ j then centered u (v ∘ subword (b := b) i hi) else 0

def deviation (u : Word b h) (v : Word b j) : ℝ :=
  ∑ i ∈ range j, interior u v i

lemma interior_abs (u : Word b h) (v : Word b j) (i : ℕ) : |interior u v i| ≤ 1 := by
  unfold interior
  split
  · exact centered_abs _ _
  · simp

lemma interior_sum (u : Word b h) (j i : ℕ) : ∑ v : Word b j, interior u v i = 0 := by
  by_cases hi : i+h ≤ j
  · simpa [interior,hi] using
      weighted_centered_sum u (subword (b := b) i hi) (fun _ : Word b j => 1) (fun _ _ => rfl)
  · simp [interior,hi]

lemma deviation_sum (u : Word b h) (j : ℕ) : ∑ v : Word b j, deviation u v = 0 := by
  unfold deviation
  rw [sum_comm]
  exact sum_eq_zero fun i _ => interior_sum u j i

lemma disjoint_zero (u : Word b h) (j i k : ℕ) (hdis : i+h ≤ k ∨ k+h ≤ i) :
    ∑ v : Word b j, interior u v i * interior u v k = 0 := by
  by_cases hi : i+h ≤ j
  · have hh : ∀ v : Word b j, interior u v i = centered u (v ∘ subword (b := b) i hi) :=
      fun _ => dite_eq_left hi
    simp_rw [hh]
    apply weighted_centered_sum
    intro v w
    by_cases hk : k+h ≤ j
    · simp only [interior, dite_eq_left hk]
      congr 1
      funext a
      apply Function.extend_apply'
      rintro ⟨c,hc⟩
      have he : i + c.val = k + a.val := congrArg Fin.val hc
      omega
    · simp [interior,hk]
  · simp [interior,hi]

lemma covariance_bound (u : Word b h) (j i k : ℕ) :
    ∑ v : Word b j, interior u v i * interior u v k ≤
      if k ∈ Ico (i-h) (i+h+1) then (b.val : ℝ)^j else 0 := by
  split
  · calc
      _ ≤ ∑ _v : Word b j, (1 : ℝ) := by
        apply sum_le_sum
        intro v _
        exact (le_abs_self _).trans (by
          rw [abs_mul]
          exact (mul_le_mul (interior_abs _ _ _) (interior_abs _ _ _) (abs_nonneg _) one_pos.le).trans (by simp))
      _ = _ := by simp [Word]
  · rename_i hk
    rw [mem_Ico] at hk
    exact (disjoint_zero u j i k (by omega)).le

lemma covariance_row_bound (u : Word b h) (j i : ℕ) :
    ∑ k ∈ range j, ∑ v : Word b j, interior u v i * interior u v k ≤
      (2*h+1 : ℝ) * (b.val : ℝ)^j := by
  apply (sum_le_sum (fun k _ => covariance_bound u j i k)).trans
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hh : ((range j).filter (· ∈ Ico (i-h) (i+h+1))).card ≤ 2*h+1 := by
    apply le_trans (card_le_card (t := Ico (i-h) (i+h+1)) (fun _ hx => (mem_filter.mp hx).2))
    rw [Nat.card_Ico]
    omega
  exact_mod_cast hh

/-- Unnormalized variance bound, including the word of length zero. -/
theorem variance_bound (u : Word b h) (j : ℕ) :
    ∑ v : Word b j, deviation u v ^ 2 ≤ (j : ℝ) * ((2*h+1) * (b.val : ℝ)^j) := by
  simp only [deviation, sq, sum_mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ range j, (2*h+1 : ℝ) * (b.val : ℝ)^j := by
      apply sum_le_sum
      intro i _
      rw [sum_comm]
      exact covariance_row_bound u j i
    _ = _ := by simp

/-- Number of occurrences wholly contained in the given finite word. -/
def occurrences (u : Word b h) (v : Word b j) : ℕ :=
  ∑ i ∈ range j, if hi : i+h ≤ j then
    if v ∘ subword (b := b) i hi = u then 1 else 0
    else 0

lemma deviation_eq (u : Word b h) (v : Word b j) (hh : 0 < h) :
    deviation u v = occurrences u v - ((j+1-h : ℕ) : ℝ) * mean b h := by
  have hr : (range j).filter (fun i => i+h ≤ j) = range (j+1-h) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  have he : ((j+1-h : ℕ) : ℝ) * mean b h = ∑ i ∈ range j, if i+h ≤ j then mean b h else 0 := by
    rw [← sum_filter, hr, sum_const, card_range, nsmul_eq_mul]
  rw [he,deviation,occurrences,Nat.cast_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i+h ≤ j
  · simp [interior,hi,centered]
  · simp [interior,hi]

lemma occurrences_sum (u : Word b h) (j : ℕ) (hh : 0 < h) :
    ∑ v : Word b j, (occurrences u v : ℝ) =
      (b.val : ℝ)^j * (((j+1-h : ℕ) : ℝ) * mean b h) := by
  have he := deviation_sum u j
  simp_rw [fun v : Word b j => deviation_eq u v hh] at he
  rw [sum_sub_distrib,sub_eq_zero] at he
  simpa [Word] using he

/-- The absolute exceptional count applies unchanged to any sublist of
distinct words, in particular to those without leading zeros. -/
theorem exceptional_count (u : Word b h) (hh : 0 < h) (j : ℕ)
    (T : Finset (Word b j)) {δ : ℝ} (hδ : 0 < δ) (hj : 0 < j)
    (hlarge : (h : ℝ) ≤ δ * j / 2) :
    ((T.filter (fun v => δ*j < |(occurrences u v : ℝ) - j * mean b h|)).card : ℝ)
      ≤ 4 * (2*h+1) * (b.val : ℝ)^j / (δ^2 * j) := by
  let S := T.filter (fun v => δ*j < |(occurrences u v : ℝ) - j * mean b h|)
  have hcard : (S.card : ℝ) * (δ * j / 2)^2 ≤ (j : ℝ) * ((2*h+1)*(b.val : ℝ)^j) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum (g := fun v => deviation u v ^ 2) ?_)
      ((sum_le_univ_sum_of_nonneg (fun v => sq_nonneg (deviation u v))).trans (variance_bound u j))
    intro v hv
    have he := (mem_filter.mp hv).2
    have he₁ : ((j+1-h : ℕ) : ℝ) ≤ j := by exact_mod_cast (show j+1-h ≤ j by omega)
    have he₂ : (j : ℝ) ≤ ((j+1-h : ℕ) : ℝ) + h := by
      exact_mod_cast (show j ≤ j+1-h+h by omega)
    have hm : 0 < mean b h := mean_pos
    have hm' : mean b h ≤ 1 := mean_le
    rw [← sq_abs (deviation _ _), deviation_eq _ _ hh]
    apply pow_le_pow_left₀ (by positivity)
    by_contra! hs
    rw [abs_lt] at hs
    rw [lt_abs] at he
    rcases he with he | he <;> nlinarith
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < j by positivity)
  linarith

/-- A bound for the total absolute deviation in any list of distinct words.
The linear term is proportional to its actual length. -/
theorem selected_deviations (u : Word b h) {k : ℕ} (v : ℕ → Word b j)
    (hv : Set.InjOn v ↑(range k)) (hj : 0 < j) {δ : ℝ} (hδ : 0 < δ) :
    ∑ i ∈ range k, |deviation u (v i)| ≤
      δ * j * k + ((2*h+1)/δ) * (b.val : ℝ)^j := by
  have hsq : ∑ i ∈ range k, deviation u (v i)^2 ≤ (j : ℝ)*((2*h+1)*(b.val : ℝ)^j) :=
    le_trans (sum_le_sum_of_injOn v hv (subset_univ _) (fun _ _ => le_rfl)
      (fun a _ _ => sq_nonneg (deviation u a))) (variance_bound _ _)
  have hs : ∑ i ∈ range k, (δ * j * |deviation u (v i)|) ≤
      ∑ i ∈ range k, ((δ*j)^2 + deviation u (v i)^2) := by
    apply sum_le_sum
    intro i _
    have hw := sq_nonneg (δ * j - |deviation u (v i)|)
    nlinarith [sq_abs (deviation u (v i)),sq_nonneg (δ * j),sq_nonneg (deviation u (v i))]
  rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hs
  apply le_of_mul_le_mul_left _ (show 0 < δ*j by positivity)
  rw [mul_add, ← mul_assoc _ _ ((b.val : ℝ)^j), mul_right_comm δ (j : ℝ) ((2*h+1)/δ),
    mul_div_cancel₀ _ hδ.ne']
  linarith

end Champernowne.Ordering
