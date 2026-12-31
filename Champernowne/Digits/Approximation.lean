module

public import Champernowne.Digits.Repeat
public import OrbitProof.Estimates.Product
public import OrbitProof.Library

/-! # The subspace theorem for two powers of the same radix -/

@[expose] public noncomputable section
namespace Champernowne.Digits
open Finset Filter NumberField OrbitProof Real
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.CurvePeriods
open scoped Classical

namespace AB

def system (x : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := !![1,0,0; 0,1,0; x,-x,-1]

def vec (b i j : ℕ) (p : ℤ) : Fin 3 → ℤ := ![(b : ℤ)^j,(b : ℤ)^i,p]

def vector (b i j : ℕ) (p : ℤ) : Fin 3 → ℚ := fun t => (vec b i j p t : ℚ)

theorem vector_eq (b i j : ℕ) (p : ℤ) :
    vector b i j p = ![(b : ℚ)^j,(b : ℚ)^i,(p : ℚ)] := by
  funext t
  fin_cases t <;> simp [vector,vec]

theorem system_li (x : ℝ) : LinearIndependent ℂ (system x).row :=
  Matrix.linearIndependent_rows_of_det_ne_zero (A := system x) (by rw [Matrix.det_fin_three]; norm_num [system])

theorem system_mem {x : ℝ} {Ω : CoeffField} (h : (x : ℂ) ∈ Ω) (i j : Fin 3) :
    system x i j ∈ Ω := by
  fin_cases i <;> fin_cases j <;> simp [system,h]

theorem arch_eval (x : ℝ) (b i j : ℕ) (p : ℤ) (σ : ℚ →+* ℂ) :
    archProduct σ (system x) (vector b i j p) =
      |x*b^j-x*b^i-(p : ℝ)| * ((b : ℝ)^j * (b : ℝ)^i) := by
  have h : (x : ℂ)*b^j + (-(x : ℂ))*b^i + (-1 : ℂ)*p =
      ((x*(b : ℝ)^j - x*(b : ℝ)^i - (p : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [archProduct, Fin.prod_univ_three, vector_eq]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  change ‖(1 : ℂ) * σ (b^j) + 0 * σ (b^i) + 0 * σ p‖ *
    ‖(0 : ℂ) * σ (b^j) + 1 * σ (b^i) + 0 * σ p‖ *
    ‖(x : ℂ) * σ (b^j) + (-(x : ℂ)) * σ (b^i) + (-1) * σ p‖ = _
  simp only [map_pow, map_natCast, map_intCast, one_mul, zero_mul, add_zero, zero_add,
    h, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
  ring

theorem marks (b : ℕ) (hb : 0 < b) :
    ∃ S : OAI.NumberTheory.Transcendence.CurvePeriods.Marks ℚ, marked S (b : ℚ) = 1 := by
  have h : {v : FinPlace ℚ | v.abv (b : ℚ) ≠ 1}.Finite :=
    Place.eventually_iff_fin.mp (Place.eventually_one (Nat.cast_ne_zero.mpr hb.ne'))
  let S : OAI.NumberTheory.Transcendence.CurvePeriods.Marks ℚ := ⟨h.toFinset⟩
  refine ⟨S, marked_eq_one S (Nat.cast_ne_zero.mpr hb.ne') ?_⟩
  rintro (v|v) hv
  · exact False.elim (hv (S.mem_inf v))
  · by_contra he
    exact hv ((S.mem_fin _).mpr (h.mem_toFinset.mpr he))

theorem product_estimate
    (S : OAI.NumberTheory.Transcendence.CurvePeriods.Marks ℚ)
    {b : ℕ} (hS : marked S (b : ℚ) = 1) (x : ℝ) (i j n : ℕ) (p : ℤ)
    (hb : 1 < b) (he : |x*(b : ℝ)^j-x*(b : ℝ)^i-(p : ℝ)| ≤ ((b : ℝ)^n)⁻¹) :
    rawProduct (localValues S InfinitePlace.embedding (fun _ => system x)) (vector b i j p) ≤
      exp (-log b * (n : ℝ)) := by
  let u : Fin 3 → ℚ := ![(b : ℚ)^j,(b : ℚ)^i,1]
  let a : Fin 3 → ℚ := ![1,1,p]
  have eq : (1 : ℚ) • (a * u) = vector b i j p := by
    rw [one_smul, vector_eq]
    funext t
    fin_cases t <;> simp [a,u]
  have harch (v : InfinitePlace ℚ) :
      archProduct v.embedding (system x) (a*u) ≤ exp (-log b * (n : ℝ)) * ∏ t, v.val (u t) := by
    rw [one_smul] at eq
    rw [eq, arch_eval, Fin.prod_univ_three]
    have hbr : 0 < (b : ℝ) := by positivity
    rw [neg_mul, exp_neg, mul_comm (log _), exp_nat_mul, exp_log hbr]
    have hv : v.val (b : ℚ) = b := v.map_natCast _
    simpa [u, hv] using mul_le_mul_of_nonneg_right he
      (show 0 ≤ (b : ℝ)^j * (b : ℝ)^i by positivity)
  have hfin : finiteProduct S a ≤ exp 0 := by
    rw [exp_zero]
    refine prod_le_one₀ (fun _ _ => prod_nonneg fun _ _ => rpow_nonneg (AbsoluteValue.nonneg _ _) _)
      (fun v _ => prod_le_one₀ (fun _ _ => rpow_nonneg (AbsoluteValue.nonneg _ _) _) ?_)
    intro t _
    apply rpow_le_one (AbsoluteValue.nonneg _ _) _ (Place.weight_pos _).le
    apply (FinPlace.isIntegral_iff _).mp
    fin_cases t <;> simp [a, isIntegral_intCast, isIntegral_one]
  have hcost (t : Fin 3) : marked S (1 * u t) ≤ exp 0 := by
    fin_cases t <;> simp [u,hS]
  have := rawProduct_bound S InfinitePlace.embedding InfinitePlace.norm_embedding_eq
    (fun _ => system x) a u 1 harch hfin hcost
  simpa only [eq, mul_zero, add_zero] using this

theorem vec_ne {b : ℕ} (hb : 0 < b) (i j : ℕ) (p : ℤ) : vec b i j p ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [vec, hb.ne'] at this

theorem height_estimate (S : OAI.NumberTheory.Transcendence.CurvePeriods.Marks ℚ)
    {b : ℕ} (hb : 1 < b) {i j : ℕ} (hij : i ≤ j) {p : ℤ}
    (hp : |(p : ℝ)| ≤ (b : ℝ)^j) :
    projHt (vector b i j p) ≤ log b * (j : ℝ) := by
  have hs : ‖vec b i j p‖ ≤ (b : ℝ)^j := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro r
    fin_cases r
    · simp [vec,norm_pow]
    · simpa [vec,norm_pow] using pow_le_pow_right₀ (show (1 : ℝ) ≤ b by exact_mod_cast hb.le) hij
    · simpa [vec, Int.norm_eq_abs] using hp
  have h1 := (exp_projHt_le_prod S (vec_ne (show 0 < b by omega) i j p)).trans
    ((prod_supNormAt_le_norm S _).trans hs)
  rw [← exp_le_exp, mul_comm (log _), exp_nat_mul, exp_log (by positivity : 0 < (b : ℝ))]
  exact h1

end AB
end Champernowne.Digits
