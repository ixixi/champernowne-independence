module

public import Champernowne.Digits.Defs

/-! # The canonical expansion and the exclusion of repeating last digits -/

@[expose] public noncomputable section
namespace Champernowne.Digits
open Filter

variable (b : Base)

theorem digitsValue_digit (x : ℝ) : digitsValue b (digit b x) = Int.fract x := by
  let inst : NeZero b.val := ⟨(show 0 < b.val by have := b.property; omega).ne'⟩
  exact Real.ofDigits_digits (b := b.val) b.property ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem digitsValue_eq_tsum (w : ℕ → Fin b.val) :
    digitsValue b w = ∑' i, ((w i).val : ℝ) * (b.val : ℝ)⁻¹ ^ (i + 1) := by
  simp only [digitsValue, Real.ofDigits, Real.ofDigitsTerm, inv_pow]

theorem digitsValue_lt_one (w : ℕ → Fin b.val)
    (h : ∃ᶠ i in atTop, (w i).val + 1 < b.val) : digitsValue b w < 1 := by
  have hb : 1 < b.val := b.property
  have hp : 0 < (b.val : ℝ) := by positivity
  obtain ⟨i, hi⟩ := h.exists
  rw [← Real.ofDigits_const_last_eq_one' hb]
  apply Summable.tsum_lt_tsum (i := i) _ _ Real.summable_ofDigitsTerm Real.summable_ofDigitsTerm
  · intro j
    simp only [Real.ofDigitsTerm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (show (w j).val ≤ b.val - 1 by omega)
  · simp only [Real.ofDigitsTerm]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    exact_mod_cast (show (w i).val < b.val - 1 by omega)

/-- The natural number encoded by the first `n` digits, with leading zeroes allowed. -/
def prefixNat (w : ℕ → Fin b.val) : ℕ → ℕ
  | 0 => 0
  | n + 1 => b.val * prefixNat w n + (w n).val

theorem prefixNat_eq (w : ℕ → Fin b.val) (n : ℕ) :
    (prefixNat b w n : ℝ) =
      (b.val : ℝ) ^ n * ∑ i ∈ Finset.range n, Real.ofDigitsTerm w i := by
  have hb : 0 < b.val := by have := b.property; omega
  induction n with
  | zero => simp [prefixNat]
  | succ n ih =>
    rw [prefixNat, Nat.cast_add, Nat.cast_mul, ih, Finset.sum_range_succ, mul_add]
    congr 1
    · rw [pow_succ', mul_assoc]
    · rw [Real.ofDigitsTerm, mul_left_comm, mul_inv_cancel₀ (by positivity), mul_one]

theorem scaled_digitsValue (w : ℕ → Fin b.val) (n : ℕ) :
    digitsValue b w * (b.val : ℝ) ^ n =
      (prefixNat b w n : ℝ) + digitsValue b (fun i => w (i+n)) := by
  have hb : 0 < b.val := by have := b.property; omega
  rw [prefixNat_eq, digitsValue, Real.ofDigits_eq_sum_add_ofDigits w n, mul_comm, mul_add,
    ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rfl

theorem digit_digitsValue (w : ℕ → Fin b.val)
    (h : ∃ᶠ i in atTop, (w i).val + 1 < b.val) : digit b (digitsValue b w) = w := by
  let inst : NeZero b.val := ⟨(show 0 < b.val by have := b.property; omega).ne'⟩
  have hx : Int.fract (digitsValue b w) = digitsValue b w :=
    Int.fract_eq_self.mpr ⟨Real.ofDigits_nonneg _, digitsValue_lt_one b w h⟩
  have hf (n : ℕ) :
      ⌊digitsValue b w * (b.val : ℝ) ^ n⌋₊ = prefixNat b w n := by
    rw [scaled_digitsValue]
    have hu := Real.ofDigits_nonneg (fun i => w (i+n))
    have hv := digitsValue_lt_one b (fun i => w (i+n)) (by
      rw [frequently_atTop]
      intro i
      obtain ⟨j, hj, hj'⟩ := frequently_atTop.mp h (i+n)
      exact ⟨j-n, by omega, by simpa [Nat.sub_add_cancel (show n ≤ j by omega)] using hj'⟩)
    exact (Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) hu)).mpr
      ⟨le_add_of_nonneg_right hu, add_lt_add_right hv _⟩
  funext i
  apply Fin.ext
  simp only [digit, Real.digits, hx, hf, Fin.val_ofNat]
  rw [prefixNat, Nat.mul_add_mod, Nat.mod_eq_of_lt (w i).isLt]

end Champernowne.Digits
