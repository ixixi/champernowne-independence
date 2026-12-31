module

public import Champernowne.Values.Primitive

/-! # Specializing the fixed-size resultant -/

@[expose] public noncomputable section

namespace Champernowne.Descent

open Polynomial Finset

variable {V : Type} {E : CoeffField} {x : ℂ} {z : V → ℂ}
  {S : Finset (V →₀ ℕ)} {p : (V →₀ ℕ) → E[X]} {m d : ℕ}

def fiber (S : Finset (V →₀ ℕ)) (p : (V →₀ ℕ) → E[X]) (z : V → ℂ) : ℂ[X] :=
  ∑ μ ∈ S, C (powers z μ) * (p μ).map (algebraMap E ℂ)

theorem fiber_coeff (i : ℕ) :
    (fiber S p z).coeff i = ∑ μ ∈ S, (algebraMap E ℂ) ((p μ).coeff i) * powers z μ := by
  simp only [fiber, finsetSum_coeff, coeff_C_mul, coeff_map]
  simp only [mul_comm]

theorem fiber_eval (a : ℂ) :
    (fiber S p z).eval a = ∑ μ ∈ S, aeval a (p μ) * powers z μ := by
  simp only [fiber, eval_finsetSum, eval_C_mul, eval_map_algebraMap]
  simp only [mul_comm]

theorem fiber_degree_le (hd : ∀ μ ∈ S, (p μ).natDegree ≤ m) : (fiber S p z).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [fiber_coeff]
  exact sum_eq_zero fun μ hμ => by
    rw [natDegree_le_iff_coeff_eq_zero.mp (hd μ hμ) j hj, map_zero, zero_mul]

theorem fiber_top (hi : AlgebraicIndependent E z)
    (hm : ∃ μ ∈ S, (p μ).coeff m ≠ 0) : (fiber S p z).coeff m ≠ 0 := by
  obtain ⟨μ, hμ, hne⟩ := hm
  rw [fiber_coeff]
  intro he
  exact hne (linearIndependent_iff'.mp ((powers_iff E z).mpr hi) S
    (fun ν => (p ν).coeff m) he μ hμ)

def model (S : Finset (V →₀ ℕ)) (b : (V →₀ ℕ) → ℂ) : MvPolynomial V ℂ :=
  ∑ μ ∈ S, MvPolynomial.monomial μ (b μ)

theorem model_eval (b : (V →₀ ℕ) → ℂ) :
    MvPolynomial.eval z (model S b) = ∑ μ ∈ S, b μ * powers z μ := by
  simp [model, powers, MvPolynomial.eval_monomial]

theorem model_ne {b : (V →₀ ℕ) → ℂ} (h : ∃ μ ∈ S, b μ ≠ 0) : model S b ≠ 0 := by
  classical
  obtain ⟨μ, hμ, hne⟩ := h
  intro he
  have := congrArg (fun P : MvPolynomial V ℂ => P.coeff μ) he
  exact hne (by simpa [model, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hμ] using this)

/-- Choose one specialization avoiding all roots of the test polynomial and the
zero locus of the leading coefficient. The test polynomial may be constant. -/
theorem resultant_somewhere (hd : ∀ μ ∈ S, (p μ).natDegree ≤ m)
    (hm : ∃ μ ∈ S, (p μ).coeff m ≠ 0) (hp : ∀ a : ℂ, ∃ μ ∈ S, aeval a (p μ) ≠ 0)
    {g : ℂ[X]} (hg : g ≠ 0) (hdeg : g.natDegree ≤ d) :
    ∃ y, resultant (fiber S p y) g m d ≠ 0 := by
  classical
  let L := model S (fun μ => algebraMap E ℂ ((p μ).coeff m))
  let H (a : ℂ) := model S (fun μ => aeval a (p μ))
  have hL : L ≠ 0 := by
    obtain ⟨μ, hμ, hne⟩ := hm
    exact model_ne ⟨μ, hμ, (_root_.map_ne_zero _).mpr hne⟩
  have hH (a : ℂ) : H a ≠ 0 := model_ne (hp a)
  have hn : L * ∏ a ∈ g.roots.toFinset, H a ≠ 0 :=
    mul_ne_zero hL (prod_ne_zero_iff.mpr fun a _ => hH a)
  obtain ⟨y,hy⟩ : ∃ y, MvPolynomial.eval y (L * ∏ a ∈ g.roots.toFinset, H a) ≠ 0 := by
    by_contra! he
    exact hn (MvPolynomial.funext fun y => by rw [he, map_zero])
  rw [map_mul, map_prod, mul_ne_zero_iff, prod_ne_zero_iff] at hy
  have htop : (fiber S p y).coeff m ≠ 0 := by rw [fiber_coeff, ← model_eval]; exact hy.1
  have he := natDegree_eq_of_le_of_coeff_ne_zero (fiber_degree_le hd) htop
  refine ⟨y, ?_⟩
  rw [← he, resultant_eq_prod_eval _ _ d hdeg (IsAlgClosed.splits _)]
  refine mul_ne_zero (pow_ne_zero _ (by rw [← coeff_natDegree, he]; exact htop)) ?_
  intro heq
  obtain ⟨a, ha, hga⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp heq)
  have hv := hy.2 a (Multiset.mem_toFinset.mpr ((mem_roots hg).mpr hga))
  apply hv
  rw [show H a = _ from rfl, model_eval, ← fiber_eval]
  exact (mem_roots (show fiber S p y ≠ 0 from fun h => htop (by simp [h]))).mp ha

/-- Fixed slots for every polynomial of degree at most d. -/
abbrev Coeff (d : ℕ) := Fin (d+1) → ℂ

def poly (c : Coeff d) : ℂ[X] := ∑ j, C (c j) * X ^ j.val

theorem poly_coeff (c : Coeff d) (n : ℕ) :
    (poly c).coeff n = if h : n < d+1 then c ⟨n,h⟩ else 0 := by
  by_cases hn : n < d+1
  · rw [dite_eq_left hn, poly, finsetSum_coeff, sum_eq_single (⟨n,hn⟩ : Fin (d+1))]
    · simp
    · intro i _ hi
      have h : n ≠ i.val := fun hh => hi (Fin.ext hh.symm)
      simp [h]
    · simp
  · rw [dite_eq_right hn, poly, finsetSum_coeff]
    refine sum_eq_zero fun i _ => ?_
    simp [show n ≠ i.val by omega]

theorem poly_degree (c : Coeff d) : (poly c).natDegree ≤ d :=
  natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by rw [poly_coeff, dite_eq_right (by omega)]

theorem poly_ne {c : Coeff d} (hc : c ≠ 0) : poly c ≠ 0 := by
  intro he
  apply hc
  funext j
  have h := poly_coeff c j.val
  simpa [he, j.isLt] using h.symm

theorem poly_continuous_eval (d : ℕ) (a : ℂ) : Continuous (fun c : Coeff d => (poly c).eval a) := by
  simp only [poly, eval_finsetSum, eval_C_mul, eval_pow, eval_X]
  fun_prop

theorem continuous_roots (d : ℕ) (s : Multiset ℂ) :
    Continuous (fun c : Coeff d => (s.map (fun a => (poly c).eval a)).prod) := by
  induction s using Multiset.induction_on with
  | empty => simpa using (continuous_const (X := Coeff d) (y := (1:ℂ)))
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (poly_continuous_eval d a).mul ih

theorem resultant_upper {F : ℂ[X]} (d : ℕ) (hF : F ≠ 0) (h : F.eval x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : Coeff d, ‖c‖ = 1 →
      ‖resultant F (poly c) F.natDegree d‖ ≤ C * ‖(poly c).eval x‖ := by
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem ((mem_roots hF).mpr h)
  let u (c : Coeff d) := F.leadingCoeff ^ d * (s.map (fun a => (poly c).eval a)).prod
  have hu : Continuous u := continuous_const.mul (continuous_roots d s)
  obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp ((isCompact_sphere 0 1).image hu).isBounded
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro c hc
  have hbc : ‖u c‖ ≤ B := hB _ ⟨c, by simpa using hc, rfl⟩
  rw [resultant_eq_prod_eval _ _ d (poly_degree _) (IsAlgClosed.splits _), hs,
    Multiset.map_cons, Multiset.prod_cons, mul_left_comm, mul_comm, norm_mul]
  exact mul_le_mul_of_nonneg_right (hbc.trans (le_max_left _ _)) (norm_nonneg _)

end Champernowne.Descent
