module

public import Champernowne.Order.Complement
public import Champernowne.Order.IntegerBound

/-! # The rational linear-combination test -/

@[expose] public noncomputable section

namespace Champernowne

open Filter MvPolynomial

namespace Ordering

variable {V : Type} [Fintype V] (a : V → ℤ) (p q : ℤ)

def linearForm : MvPolynomial V ℤ :=
  (∑ i, C (q * a i) * X i) - C p

lemma linearForm_degree : (linearForm a p q).totalDegree ≤ 1 := by
  refine (totalDegree_sub _ _).trans (max_le (totalDegree_finsetSum_le ?_) (by rw [totalDegree_C]; decide))
  intro i _
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])

lemma linearForm_ne (ha : a ≠ 0) (hq : q ≠ 0) : linearForm a p q ≠ 0 := by
  classical
  intro hz
  apply ha
  funext i
  have h := congrArg (coeff (Finsupp.single i 1)) hz
  simp only [linearForm, coeff_sub, coeff_sum, coeff_C_mul, coeff_single_X, coeff_C] at h
  simpa [Finsupp.single_eq_zero, eq_comm (a := (0 : V →₀ ℕ)), hq] using h

lemma linearForm_bound :
    (coeffHeight (linearForm a p q) : ℝ) ≤ |(q : ℝ)| * (∑ i, |(a i : ℝ)|) + |(p : ℝ)| := by
  classical
  apply coeffHeight_le (by positivity)
  intro μ
  simp only [linearForm, coeff_sub, coeff_sum, coeff_C_mul, coeff_X, coeff_C,
    Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_zero, Int.cast_one]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum (fun i _ => by split <;> simp [abs_mul, abs_nonneg, mul_nonneg])
  · split <;> simp [abs_nonneg]

lemma linearForm_eval (x : V → ℂ) (hx : ∀ i, ((x i).re : ℂ) = x i) :
    ‖eval₂Hom (Int.castRingHom ℂ) x (linearForm a p q)‖ =
      |q * (∑ i, (a i : ℝ) * (x i).re) - p| := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  simp only [linearForm, map_sub, map_sum, map_mul, eval₂Hom_C, eval₂Hom_X']
  simp [hx, Finset.mul_sum, mul_assoc]

lemma liouville_incompatible {y c M : ℝ} {A : ℕ} (hc : 0 < c) (hM : 0 < M)
    (hlow : ∀ p q : ℤ, q ≠ 0 →
      c / (|(q : ℝ)| * M + |(p : ℝ)|)^A ≤ |q*y-p|) :
    ¬Liouville y := by
  intro hl
  let K := M + (|y|+1)
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨q, ⟨hq,hbig⟩, p, _, he⟩ := (((eventually_gt_atTop (1 : ℕ)).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (K^A/c)))).and_frequently
      (hl.frequently_exists_num (A+2))).exists
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hq₀ := lt_trans one_pos hq'
  have hv : |(q : ℝ)*y - p| < 1 / (q : ℝ)^(A+1) := by
    calc
      _ = (q : ℝ) * |y - p / (q : ℝ)| := by
        rw [← abs_of_pos hq₀, ← abs_mul]
        simp only [abs_of_pos hq₀, mul_sub, mul_div_cancel₀ _ hq₀.ne']
      _ < _ := by
        have t := mul_lt_mul_of_pos_left he hq₀
        rw [pow_succ _ (A+1)] at t
        convert t using 1
        field_simp
  have h₁ : |(q : ℝ)*y-p| < q :=
    hv.trans_le (le_trans (one_div_le_one_div_of_le one_pos (one_le_pow₀ hq'.le))
      (by simpa using hq'.le))
  have hp : |(p : ℝ)| ≤ (q : ℝ) * (|y|+1) := by
    have h := abs_sub_abs_le_abs_sub (p : ℝ) (q*y)
    rw [abs_sub_comm, abs_mul, abs_of_pos hq₀] at h
    linarith
  have hh : (q : ℝ)*M + |(p : ℝ)| ≤ (q : ℝ)*K := by unfold K; nlinarith
  have hv' := hlow p q (by exact_mod_cast hq₀.ne')
  rw [Int.cast_natCast, abs_of_pos hq₀] at hv'
  have hden : 0 < (q : ℝ)*M + |(p : ℝ)| := by
    positivity
  have hh' : c / ((q : ℝ)*K)^A < 1 / (q : ℝ)^(A+1) :=
    (div_le_div_of_nonneg_left hc.le (pow_pos hden _) (pow_le_pow_left₀ hden.le hh _)).trans_lt
      (hv'.trans_lt hv)
  rw [div_lt_div_iff₀ (by positivity) (by positivity), mul_pow, pow_succ, one_mul,
    mul_left_comm] at hh'
  have hc' := (mul_lt_mul_iff_right₀ (pow_pos hq₀ A)).mp hh'
  exact (div_lt_iff₀ hc).mp hbig |>.not_ge (by linarith)

end Ordering

open Champernowne.Ordering

variable {α : Type} {f : α → ℂ}

lemma IntegerBound.integerTest (h : IntegerBound f) (hf : ∀ i, ((f i).re : ℂ) = f i)
    {V : Type} [Fintype V] (X : V ↪ α) (a : V → ℤ) (ha : a ≠ 0) :
    Irrational (∑ i, (a i : ℝ) * (f (X i)).re) ∧
      ¬Liouville (∑ i, (a i : ℝ) * (f (X i)).re) := by
  obtain ⟨A,c,_,hc,hh⟩ := h V X 1 le_rfl
  let y := ∑ i, (a i : ℝ) * (f (X i)).re
  have he (p q : ℤ) (hq : q ≠ 0) :
      c / (coeffHeight (linearForm a p q) : ℝ)^A ≤ |q*y-p| := by
    have hl := hh _ (linearForm_ne a p q ha hq) (linearForm_degree _ _ _)
    rw [linearForm_eval a p q (f ∘ X) (fun i => hf (X i))] at hl
    exact hl
  have hp (p q : ℤ) (hq : q ≠ 0) : 0 < (coeffHeight (linearForm a p q) : ℝ) :=
    one_pos.trans_le (one_le_height (linearForm_ne _ _ _ ha hq))
  constructor
  · rw [irrational_iff_ne_rational]
    intro p q hq hz
    have hy : y = p / (q : ℝ) := hz
    have hh' := (div_pos hc (pow_pos (hp _ _ hq) A)).trans_le (he p q hq)
    rw [hy, mul_div_cancel₀ _ (by exact_mod_cast hq), sub_self, abs_zero] at hh'
    exact hh'.false
  · refine liouville_incompatible (A := A) hc
      (M := (∑ i, |(a i : ℝ)|) + 1) (by positivity) (fun p q hq => ?_)
    refine le_trans (div_le_div_of_nonneg_left hc.le (pow_pos (hp p q hq) _) ?_) (he p q hq)
    apply pow_le_pow_left₀ (hp p q hq).le
    apply (linearForm_bound a p q).trans
    gcongr
    linarith

/-- Part 3 implies part 4.  Clear the fixed rational coefficients once. -/
theorem IntegerBound.linearTest (h : IntegerBound f) (hf : ∀ i, ((f i).re : ℂ) = f i) :
    LinearTest f := by
  intro V _ X a ha
  obtain ⟨q,hq,z,hz⟩ := clearRatTuple a
  have hne : z ≠ 0 := by
    intro h
    apply ha
    funext i
    have hh := hz i
    simpa [h,hq] using hh.symm
  have hsum : ∑ i, (z i : ℝ) * (f (X i)).re =
      (q : ℝ) * ∑ i, (a i : ℝ) * (f (X i)).re := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc]
    congr 1
    exact_mod_cast congrArg (Rat.cast (K := ℝ)) (hz i)
  have htest := h.integerTest hf X z hne
  rw [hsum] at htest
  exact ⟨htest.1.of_intCast_mul _,fun hl => htest.2
    (forall_liouvilleWith_iff.mp fun p => (hl.liouvilleWith p).int_mul hq)⟩

end Champernowne
