module

public import Champernowne.Transfer.Fraction

/-!
# Forgetting the tags of a finite expansion

It suffices to sum over any finite set containing the support. In particular,
extra zero terms and any coincidences of weights are harmless.
-/

@[expose] public noncomputable section

namespace Champernowne.Transfer

open HahnSeries

variable {K L Γ : Type} [Field K] [Field L] [Algebra K L] [AddCommGroup Γ]
  {P : UnitFrame K L Γ} {x y : L} {s t : HahnSeries ℝ L}

theorem Lift.eval (h : Lift P x s) (A : Finset ℝ) (ha : ∀ r, s.coeff r ≠ 0 → r ∈ A) :
    ∑ r ∈ A, s.coeff r = x := by
  obtain ⟨c, rfl, rfl⟩ := h
  have hm (g : Γ) (hg : g ∈ c.support) : P.w g ∈ A :=
    ha _ fun he => (Finsupp.mem_support_iff.mp hg) ((tag_coeff_eq_zero_iff P _ _).mp he _ rfl)
  simp only [tag, evaluate, Finsupp.linearCombination_apply, Finsupp.sum, coeff_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [Finset.sum_eq_single_of_mem (P.w g) (hm g hg)]
  · simp
  · intro r _ hr
    rw [coeff_smul, coeff_single_of_ne hr, smul_zero]

theorem Fraction.eval (h : Fraction P x s) (A : Finset ℝ) (ha : ∀ r, s.coeff r ≠ 0 → r ∈ A) :
    ∑ r ∈ A, s.coeff r = x := by
  obtain ⟨q, d, hd, ht⟩ := h
  have hm (r : ℝ) (hr : (s * single q d).coeff r ≠ 0) : r ∈ A.image (fun a => a + q) := by
    refine Finset.mem_image.mpr ⟨r-q, ha _ ?_, sub_add_cancel _ _⟩
    rw [coeff_mul_single] at hr
    exact left_ne_zero_of_mul hr
  apply mul_right_cancel₀ hd.1
  rw [← ht.eval _ hm, Finset.sum_image, Finset.sum_mul]
  · exact Finset.sum_congr rfl fun _ _ => coeff_mul_single_add.symm
  · exact (add_left_injective q).injOn

theorem Fraction.unique (h : Fraction P x s) (k : Fraction P x t) : s = t := by
  obtain ⟨r, d, hd, hh⟩ := h
  obtain ⟨q, e, he, hk⟩ := k
  have hm : Lift P (x * d * e) (t * single q e * single r d) := by
    rw [mul_right_comm x]
    exact hk.mul hd.2
  have ht := (hh.mul he.2).unique hm
  rw [mul_right_comm t] at ht
  exact mul_right_cancel₀ (single_eq_zero_iff.not.mpr hd.1)
    (mul_right_cancel₀ (single_eq_zero_iff.not.mpr he.1) ht)

theorem Fraction.injective (h : Fraction P x s) (k : Fraction P y s) : x = y := by
  let A := h.finite.toFinset
  have ha (r : ℝ) (hr : s.coeff r ≠ 0) : r ∈ A := h.finite.mem_toFinset.mpr hr
  exact (h.eval A ha).symm.trans (k.eval A ha)

theorem Fraction.weight_unique {a b : ℝ} (h : Fraction P x (single a x))
    (k : Fraction P x (single b x)) (hx : x ≠ 0) : a = b := by
  have he := congrArg orderTop (h.unique k)
  rwa [orderTop_single hx, orderTop_single hx, WithTop.coe_eq_coe] at he

end Champernowne.Transfer
