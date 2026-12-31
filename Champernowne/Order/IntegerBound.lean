module

public import Champernowne.Core.Moving
public import Champernowne.Core.Input
public import OrbitProof.Input.Height
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int

/-! # Moving estimates imply a lower bound in each fixed degree -/

@[expose] public noncomputable section

namespace Champernowne

open Filter MvPolynomial OrbitProof OAI.NumberTheory.Transcendence.Arith NumberField

variable {V α : Type}

/-- Maximum of the absolute values of the integer coefficients. -/
def coeffHeight (P : MvPolynomial V ℤ) : ℕ :=
  P.support.sup fun μ => (P.coeff μ).natAbs

/-- Part 3 of Theorem E.  Positive integral exponents suffice because the
height of a nonzero integral polynomial is at least one. -/
def IntegerBound (f : α → ℂ) : Prop :=
  ∀ (W : Type) [Fintype W] (X : W ↪ α) (d : ℕ), 1 ≤ d →
    ∃ (A : ℕ) (c : ℝ), 0 < A ∧ 0 < c ∧ ∀ P : MvPolynomial W ℤ,
      P ≠ 0 → P.totalDegree ≤ d →
      c / (coeffHeight P : ℝ)^A ≤ ‖eval₂Hom (Int.castRingHom ℂ) (f ∘ X) P‖

namespace Ordering

lemma cast_natAbs (a : ℤ) : (a.natAbs : ℝ) = |(a : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

lemma coeff_le_height (P : MvPolynomial V ℤ) (μ : V →₀ ℕ) :
    |((P.coeff μ : ℤ) : ℝ)| ≤ coeffHeight P := by
  rw [← cast_natAbs]
  by_cases hμ : μ ∈ P.support
  · exact_mod_cast (Finset.le_sup (f := fun m => (P.coeff m).natAbs) hμ)
  · simp [notMem_support_iff.mp hμ]

lemma coeffHeight_le {P : MvPolynomial V ℤ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ μ, |((P.coeff μ : ℤ) : ℝ)| ≤ M) : (coeffHeight P : ℝ) ≤ M := by
  by_cases hP : P = 0
  · simpa [hP, coeffHeight] using hM
  obtain ⟨μ,_,hμ⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.mpr hP)
    (fun μ => (P.coeff μ).natAbs)
  rw [coeffHeight,hμ,cast_natAbs]
  exact h μ

lemma one_le_coeff {P : MvPolynomial V ℤ} {μ : V →₀ ℕ} (h : μ ∈ P.support) :
    (1 : ℝ) ≤ |((P.coeff μ : ℤ) : ℝ)| := by
  rw [← cast_natAbs]
  exact_mod_cast (show 1 ≤ (P.coeff μ).natAbs from Int.natAbs_pos.mpr (mem_support_iff.mp h))

lemma one_le_height {P : MvPolynomial V ℤ} (h : P ≠ 0) : (1 : ℝ) ≤ coeffHeight P := by
  obtain ⟨μ,hμ⟩ := support_nonempty.mpr h
  exact (one_le_coeff hμ).trans (coeff_le_height _ _)

lemma coeff_height_log {P : MvPolynomial V ℤ} (h : P ≠ 0) (μ : V →₀ ℕ) :
    absLogHeight₁ ((P.coeff μ : ℤ) : ℂ) ≤ Real.log (coeffHeight P) := by
  rw [absLogHeight_eq _ (isIntegral_intCast _), height_intCast, Int.norm_eq_abs]
  exact Real.log_le_log (by positivity) (max_le (one_le_height h) (coeff_le_height _ _))

lemma eval_integer {P : MvPolynomial V ℤ} {S : Finset (V →₀ ℕ)}
    (hS : P.support ⊆ S) (x : V → ℂ) :
    eval₂Hom (Int.castRingHom ℂ) x P =
      ∑ μ ∈ S, ((P.coeff μ : ℤ) : ℂ) * eval x (monomial μ 1) := by
  calc
    _ = eval₂Hom (Int.castRingHom ℂ) x (∑ μ ∈ S, monomial μ (P.coeff μ)) :=
      congrArg _ (as_sum_of_support_subset hS)
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro μ _
      change eval₂ _ _ _ = _
      rw [eval₂_monomial, eval_monomial, one_mul]
      rfl

lemma degree_box [Fintype V] (d : ℕ) : ∃ S : Finset (V →₀ ℕ),
    ∀ P : MvPolynomial V ℤ, P.totalDegree ≤ d → P.support ⊆ S := by
  classical
  refine ⟨Finset.Iic (Finsupp.equivFunOnFinite.symm (fun _ => d)), fun P hP μ hμ => ?_⟩
  rw [Finset.mem_Iic]
  intro i
  simpa using (monomial_le_degreeOf i hμ).trans ((degreeOf_le_totalDegree P i).trans hP)

lemma nat_scale_lower (A : ℝ) (hA : 0 < A) (m : ℕ) :
    ∃ (B : ℕ) (c : ℝ), 0 < B ∧ 0 < c ∧ ∀ H : ℝ, 1 ≤ H →
      ∃ n ≥ m, Real.log H ≤ n ∧ c / H^B ≤ Real.exp (-A * n) := by
  let B := ⌈A⌉₊
  refine ⟨B, Real.exp (-A * (m+1)), Nat.ceil_pos.mpr hA, Real.exp_pos _, fun H hH => ?_⟩
  let n := m + ⌈Real.log H⌉₊
  have hn : (n : ℝ) = m + (⌈Real.log H⌉₊ : ℝ) := Nat.cast_add _ _
  refine ⟨n,Nat.le_add_right _ _, ?_, ?_⟩
  · rw [hn]
    exact le_add_of_nonneg_of_le (by positivity) (Nat.le_ceil _)
  · have hh := Real.log_nonneg hH
    have hB : A ≤ B := Nat.le_ceil A
    have he : H^B = Real.exp (B * Real.log H) := by
      rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [he, ← Real.exp_sub, Real.exp_le_exp, hn]
    nlinarith [Nat.ceil_lt_add_one hh]

end Ordering

open Champernowne.Ordering

/-- Part 2 implies part 3, using only the all-scale estimate. -/
theorem Moving.integerBound {f : α → ℂ} {Ω : CoeffField} (hm : Moving f id Ω) :
    IntegerBound f := by
  classical
  intro V _ X d _
  obtain ⟨S,hS⟩ := degree_box (V := V) d
  obtain ⟨A,hA,h⟩ := hm V Unit Unit X (fun _ => 1) (fun _ => one_mem _)
    (linearIndependent_unique_iff.mpr one_ne_zero) (fun _ => 1) (fun _ => one_mem _)
    ⊥ S 1 one_pos
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  obtain ⟨B,c,hB,hc,hs⟩ := nat_scale_lower A hA m
  refine ⟨B,c,hB,hc,fun P hP hd => ?_⟩
  obtain ⟨n,hn,hlog,hc'⟩ := hs _ (one_le_height hP)
  let a : Unit → (V →₀ ℕ) → Unit → ℂ := fun _ μ _ => ((P.coeff μ : ℤ) : ℂ)
  have hb : HasSize S (combine (fun _ => 1) a) 1 n := by
    obtain ⟨μ,hμ⟩ := support_nonempty.mpr hP
    refine ⟨(),μ,hS P hd hμ,?_⟩
    simp only [combine, a, Fintype.sum_unique, mul_one, Complex.norm_intCast]
    exact (Real.exp_le_one_iff.mpr (by simp)).trans (one_le_coeff hμ)
  have hlow := hm n hn a (fun _ μ _ _ =>
    ⟨intCast_mem _ _, by simpa only [a,one_mul,id_eq] using (coeff_height_log hP μ).trans hlog⟩) hb
  rw [eval_integer (hS P hd)]
  exact hc'.trans (by simpa [PolySum, combine, a] using hlow)

end Champernowne
