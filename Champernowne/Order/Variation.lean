module

public import Champernowne.Order.Gaps
public import Champernowne.Order.Estimates

/-! # Rational truncations and Liouville values on long gaps -/

@[expose] public noncomputable section

namespace Champernowne.Ordering

open Filter Finset

variable (b : Base) (f : ℕ → ℤ)

def term (j : ℕ) : ℝ := (f j : ℝ) * changeBlock b.val j
def variation : ℝ := ∑' j, term b f j
def truncation (n : ℕ) : ℝ := ∑ j ∈ range n, term b f j

lemma denominator (n : ℕ) : ∃ a : ℤ, truncation b f n = a / (b.val : ℝ)^N b.val n := by
  have hb := base_real_pos b
  let A (j h : ℕ) : ℤ := ((count b j : ℤ) - 1 - 2 * h) *
    (b.val : ℤ) ^ (N b.val n - (N b.val j + (h+1)*(j+1)))
  refine ⟨∑ j ∈ range n, f j * ∑ h ∈ range (count b j), A j h, ?_⟩
  apply (eq_div_iff (by positivity)).mpr
  simp only [truncation, term, change_eq, Int.cast_sum, Int.cast_mul, sum_mul, mul_assoc]
  refine sum_congr rfl fun j hj => congrArg ((f j : ℝ) * ·) ?_
  refine sum_congr rfl fun h hh => ?_
  have he : N b.val j + (h+1)*(j+1) ≤ N b.val n := by
    apply le_trans _ ((N_strict b).monotone (show j+1 ≤ n from mem_range.mp hj))
    rw [N_step]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (mem_range.mp hh)) _
  simp only [A, weight, place, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_pow,
    Int.cast_one, Int.cast_ofNat, pow_sub₀ _ hb.ne' he, one_div]
  rw [mul_comm _ ((b.val : ℝ)^N b.val n)]

lemma truncation_eq (n L : ℕ) (hg : ∀ j < L, f (n+j) = 0) :
    truncation b f (n+L) = truncation b f n := by
  rw [truncation, truncation, sum_range_add, add_eq_left]
  exact sum_eq_zero fun j hj => by simp [term, hg j (mem_range.mp hj)]

variable {f} {C : ℝ}

lemma variation_bound (hC : 0 < C) (hf : ∀ j, |(f j : ℝ)| ≤ C) (j : ℕ) :
    ‖term b f j‖ ≤ C * (scale b j - scale b (j+1)) := by
  rw [Real.norm_eq_abs, term, abs_mul]
  exact mul_le_mul (hf j) (change_bound b j) (abs_nonneg _) hC.le

lemma term_summable (hC : 0 < C) (hf : ∀ j, |(f j : ℝ)| ≤ C) :
    Summable (term b f) :=
  Summable.of_norm_bounded ((summable_diff b).mul_left C) (variation_bound b hC hf)

lemma variation_error (hC : 0 < C) (hf : ∀ j, |(f j : ℝ)| ≤ C) (n : ℕ) :
    |variation b f - truncation b f n| ≤ C * scale b n := by
  have hs := term_summable b hC hf
  have h := (scale_hasSum b n).mul_left C
  have hsum := ((summable_nat_add_iff n).mpr hs).norm
  rw [variation, truncation, ← hs.sum_add_tsum_nat_add n, add_sub_cancel_left,
      ← Real.norm_eq_abs, ← h.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsum).trans
    (hsum.tsum_le_tsum (fun j => variation_bound b hC hf (j+n)) h.summable)

lemma eventually_nonzero_error (hC : 0 < C) (hf : ∀ j, |(f j : ℝ)| ≤ C)
    (h : ∃ᶠ j in atTop, f j ≠ 0) :
    ∀ᶠ n in atTop, variation b f ≠ truncation b f n := by
  classical
  obtain ⟨m,hm⟩ := eventually_atTop.mp (change_dominates b C)
  filter_upwards [eventually_ge_atTop m] with n hn
  have hh : ∃ i, f (n+i) ≠ 0 := by
    obtain ⟨k,hk,hk'⟩ := frequently_atTop.mp h n
    exact ⟨k-n, by rwa [Nat.add_sub_of_le hk]⟩
  let j := n + Nat.find hh
  have hj : f j ≠ 0 := Nat.find_spec hh
  have he : truncation b f j = truncation b f n := by
    apply truncation_eq
    intro i hi
    exact not_not.mp (Nat.find_min hh hi)
  intro hz
  have hsmall := variation_error b hC hf (j+1)
  rw [show variation b f = truncation b f j from hz.trans he.symm,
      truncation, truncation, sum_range_succ, sub_add_cancel_left, abs_neg,
      term, abs_mul] at hsmall
  have hlarge := hm j (le_trans hn (Nat.le_add_right _ _))
  have hp : 0 < changeBlock b.val j :=
    lt_trans (mul_pos hC (scale_pos b _)) hlarge
  have hone : (1 : ℝ) ≤ |(f j : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |f j| from Int.add_one_le_of_lt (abs_pos.mpr hj))
  rw [abs_of_pos hp] at hsmall
  exact hlarge.not_ge ((le_mul_of_one_le_left hp.le hone).trans hsmall)

lemma variation_rational (he : ∀ᶠ j in atTop, f j = 0) : ∃ r : ℚ, variation b f = r := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp he
  obtain ⟨a,ha⟩ := denominator b f m
  refine ⟨a / (b.val : ℚ)^N b.val m, ?_⟩
  rw [variation, tsum_eq_sum (s := range m) (fun j hj => by
    simp [term, hm j (by simpa using hj)])]
  simpa [truncation] using ha

/-- The precision exponent is arbitrary.  The choice of a long enough zero
interval precedes the choice of its starting point. -/
lemma variation_liouville (hC : 0 < C) (hf : ∀ j, |(f j : ℝ)| ≤ C)
    (hg : HasGaps f) (h : ∃ᶠ j in atTop, f j ≠ 0) : Liouville (variation b f) := by
  intro k
  have hp := (tendsto_pow_atTop_atTop_of_one_lt (base_real b)).comp (N_strict b).tendsto_atTop
  obtain ⟨m,hm⟩ := eventually_atTop.mp (((eventually_nonzero_error b hC hf h).and
    (hp.eventually (eventually_gt_atTop C))).and (eventually_gt_atTop 0))
  obtain ⟨n,hn,hn'⟩ := hg k m
  obtain ⟨⟨he,hlarge⟩,hpos⟩ := hm n hn
  change C < (b.val : ℝ)^N b.val n at hlarge
  obtain ⟨a,ha⟩ := denominator b f n
  have hn₀ : 0 < N b.val n := by simpa using (N_strict b) hpos
  refine ⟨a,(b.val : ℤ)^N b.val n,?_,?_,?_⟩
  · exact_mod_cast Nat.one_lt_pow hn₀.ne' (base_gt b)
  · push_cast
    rwa [← ha]
  · push_cast
    rw [← ha, ← truncation_eq b f n k hn', ← pow_mul]
    refine (variation_error b hC hf (n+k)).trans_lt ?_
    have hb := base_real_pos b
    have hgap : N b.val n * k + N b.val n ≤ N b.val (n+k) := by
      rw [mul_comm, ← Nat.succ_mul]
      exact (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := k))).trans (N_gap b n k)
    rw [scale, mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm C]
    apply lt_of_lt_of_le _ (pow_le_pow_right₀ (base_real b).le hgap)
    rw [pow_add]
    exact mul_lt_mul_of_pos_left hlarge (by positivity)

theorem variation_alternatives (hC : 0 < C) (hf : ∀ j, |(f j : ℝ)| ≤ C)
    (hg : HasGaps f) : (∃ r : ℚ, variation b f = r) ∨ Liouville (variation b f) := by
  by_cases h : ∀ᶠ j in atTop, f j = 0
  · exact Or.inl (variation_rational b h)
  · exact Or.inr (variation_liouville b hC hf hg (not_eventually.mp h))

theorem squares_liouville : Liouville ((ordered b squareMask - moment b 1).re) := by
  have h : (ordered b squareMask - moment b 1).re = variation b squareWeight := by
    simp [ordered, change, variation, term, squareWeight, ite_mul]
  rw [h]
  apply variation_liouville b (C := 1) (by norm_num) _ squareWeight_gaps squareWeight_frequently
  intro j
  unfold squareWeight
  split <;> norm_num

end Champernowne.Ordering
