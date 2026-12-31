module

public import Champernowne.Values.Determinant
public import OrbitProof.Examples.Power
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int

/-! # Normalized integral test polynomials -/

@[expose] public noncomputable section

namespace Champernowne

open OrbitProof OrbitProof.Approx Polynomial NumberField
open OAI.NumberTheory.Transcendence.Arith

/-- Exponents for complex arguments, with arbitrarily large coefficient height.
Unboundedness is a property of this set and uses no convention for a supremum. -/
def complexExponents (x : ℂ) (d : ℕ) : Set ℝ :=
  {w | ∀ B : ℝ, ∃ P : ℤ[X], P.natDegree ≤ d ∧ B ≤ polyHeight P ∧
    0 < ‖aeval x P‖ ∧ ‖aeval x P‖ ≤ polyHeight P ^ (-w)}

theorem complexExponents_real (x : ℝ) (d : ℕ) :
    complexExponents (x : ℂ) d = Exponents x d := by
  have he (P : ℤ[X]) : ‖aeval (x : ℂ) P‖ = |aeval x P| := by
    rw [show (x : ℂ) = algebraMap ℝ ℂ x from rfl, aeval_algebraMap_apply]
    exact (Complex.norm_real (aeval x P)).trans (Real.norm_eq_abs _)
  ext w
  simp only [complexExponents, Exponents, Set.mem_ofPred_eq, he]

def IsUNumber (x : ℂ) : Prop :=
  Transcendental ℚ x ∧ ∃ d : ℕ, 1 ≤ d ∧ ¬ BddAbove (complexExponents x d)

namespace Descent

variable {P : ℤ[X]} {d : ℕ}

def normalized (P : ℤ[X]) (d : ℕ) : Coeff d :=
  fun i => (P.coeff i.val : ℂ) / (polyHeight P : ℂ)

theorem normalized_norm (hd : P.natDegree ≤ d) (h : 0 < polyHeight P) :
    ‖normalized P d‖ = 1 := by
  have he (i : Fin (d+1)) :
      ‖normalized P d i‖ = |(P.coeff i.val : ℝ)| / polyHeight P := by
    rw [normalized, norm_div, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos h]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [he]
    exact (div_le_one h).mpr (coeff_bound P _)
  have hne : P.support.Nonempty := by
    by_contra! hh
    simp [polyHeight, hh] at h
  obtain ⟨i,hi,hi'⟩ := Finset.exists_mem_eq_sup P.support hne (fun i => (P.coeff i).natAbs)
  have hid := (le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans hd
  apply le_trans _ (norm_le_pi_norm (normalized P d) ⟨i,by omega⟩)
  rw [he, le_div_iff₀ h, one_mul, polyHeight, hi', ← Int.cast_natCast (R := ℝ),
    Int.natCast_natAbs, Int.cast_abs]

theorem normalized_eval (hd : P.natDegree ≤ d) (x : ℂ) :
    (poly (normalized P d)).eval x = aeval x P / (polyHeight P : ℂ) := by
  rw [poly, eval_finsetSum, aeval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.sum_div,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_C_mul, eval_pow, eval_X, normalized, zsmul_eq_mul]
  ring

theorem normalized_height (h : 1 ≤ polyHeight P) (i : Fin (d+1)) :
    normalized P d i ∈ (⊥ : NumField) ∧
    absLogHeight₁ (normalized P d i) ≤ 2 * Real.log (polyHeight P) := by
  let H : ℕ := P.support.sup (fun j => (P.coeff j).natAbs)
  let a : ℤ := P.coeff i.val
  have he : normalized P d i = algebraMap ℚ ℂ ((a : ℚ) / (H : ℚ)) := by
    simp [normalized, polyHeight, a, H]
  rw [he]
  refine ⟨(⊥ : NumField).algebraMap_mem _, ?_⟩
  rw [absLogHeight_eq _ isIntegral_algebraMap,
    height_map, two_mul]
  apply (height_div_le _ _).trans
  have hH : (H : ℝ) = polyHeight P := rfl
  apply add_le_add
  · rw [height_intCast, Int.norm_eq_abs]
    exact Real.log_le_log (by positivity) (max_le h (coeff_bound P _))
  · rw [← Int.cast_natCast, height_intCast, Int.norm_eq_abs, Int.cast_natCast, hH,
      abs_of_nonneg (zero_le_one.trans h), max_eq_right h]

open Finset

def weight (ν : Fin (d+1) →₀ ℕ) : ℝ :=
  ∑ j ∈ ν.support, (ν j : ℝ) * 2

theorem weight_nonneg (ν : Fin (d+1) →₀ ℕ) : 0 ≤ weight ν :=
  sum_nonneg fun _ _ => by positivity

theorem power_height (h : 1 ≤ polyHeight P) (ν : Fin (d+1) →₀ ℕ) :
    powers (normalized P d) ν ∈ (⊥ : NumField) ∧
      absLogHeight₁ (powers (normalized P d) ν) ≤ weight ν * Real.log (polyHeight P) := by
  let K : NumField := ⊥
  let u (j : Fin (d+1)) : K := ⟨normalized P d j, (normalized_height h j).1⟩
  let v := ∏ j ∈ ν.support, (u j) ^ (ν j)
  have he : powers (normalized P d) ν = (v : ℂ) := by
    change _ = K.val v
    rw [powers, MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
    unfold v
    rw [map_prod]
    exact prod_congr rfl fun j _ => (map_pow K.val (u j) (ν j)).symm
  rw [he]
  refine ⟨v.property, ?_⟩
  have : NumberField K := by unfold K; exact {}
  rw [absLogHeight_coe, weight, sum_mul]
  apply (height_prod_le _ _).trans
  apply sum_le_sum
  intro j _
  rw [height_pow, ← absLogHeight_coe, mul_assoc]
  exact mul_le_mul_of_nonneg_left (normalized_height h j).2 (Nat.cast_nonneg _)

end Descent
end Champernowne
