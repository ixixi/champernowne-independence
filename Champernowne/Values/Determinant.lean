module

public import Champernowne.Values.Fibers

/-! # A single resultant polynomial for the whole coefficient sphere -/

@[expose] public noncomputable section

namespace Champernowne.Descent

open Polynomial Finset

variable {V : Type} {E : CoeffField}

abbrev TestRing (E : CoeffField) (d : ℕ) := MvPolynomial (Fin (d+1)) E
abbrev FamilyRing (V : Type) (E : CoeffField) (d : ℕ) := MvPolynomial V (TestRing E d)

def liftConst (V : Type) (E : CoeffField) (d : ℕ) : E →+* FamilyRing V E d :=
  MvPolynomial.C.comp MvPolynomial.C

def lhs (S : Finset (V →₀ ℕ)) (p : (V →₀ ℕ) → E[X]) (d : ℕ) : (FamilyRing V E d)[X] :=
  ∑ μ ∈ S, C (MvPolynomial.monomial μ 1) * (p μ).map (liftConst V E d)

def rhs (V : Type) (E : CoeffField) (d : ℕ) : (FamilyRing V E d)[X] :=
  ∑ i : Fin (d+1), C (MvPolynomial.C (MvPolynomial.X i)) * X ^ i.val

def determinant (S : Finset (V →₀ ℕ)) (p : (V →₀ ℕ) → E[X]) (m d : ℕ) : FamilyRing V E d :=
  resultant (lhs S p d) (rhs V E d) m d

variable {S : Finset (V →₀ ℕ)} {p : (V →₀ ℕ) → E[X]} {m d : ℕ}

def plug (E : CoeffField) (c : Coeff d) (y : V → ℂ) : FamilyRing V E d →+* ℂ :=
  MvPolynomial.eval₂Hom (MvPolynomial.aeval c).toRingHom y

theorem plug_const (c : Coeff d) (y : V → ℂ) :
    (plug E c y).comp (liftConst V E d) = algebraMap E ℂ := by
  ext a
  simp [plug, liftConst]

theorem plug_lhs (c : Coeff d) (y : V → ℂ) :
    (lhs S p d).map (plug E c y) = fiber S p y := by
  simp only [lhs, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_map (liftConst V E d) (plug E c y), plug_const]
  simp [fiber, powers, plug, MvPolynomial.eval₂Hom_monomial, MvPolynomial.eval_monomial]

theorem plug_rhs (c : Coeff d) (y : V → ℂ) :
    (rhs V E d).map (plug E c y) = poly c := by
  simp [rhs, poly, plug, Polynomial.map_sum, Polynomial.map_mul]

theorem plug_det (c : Coeff d) (y : V → ℂ) :
    plug E c y (determinant S p m d) = resultant (fiber S p y) (poly c) m d := by
  have h := resultant_map_map (R := FamilyRing V E d) (S := ℂ) (lhs S p d) (rhs V E d) m d (plug E c y)
  rw [plug_lhs (S := S) (p := p), plug_rhs (E := E)] at h
  exact h.symm

theorem plug_sum (F : FamilyRing V E d) (c : Coeff d) (y : V → ℂ) :
    plug E c y F = ∑ μ ∈ F.support, MvPolynomial.aeval c (F.coeff μ) * powers y μ :=
  Champernowne.eval_sum F (MvPolynomial.aeval c).toRingHom y _ (Subset.refl _)

theorem test_continuous (P : TestRing E d) :
    Continuous (fun c : Coeff d => MvPolynomial.aeval c P) := by
  simpa only [MvPolynomial.eval_map, MvPolynomial.aeval_def] using
    (MvPolynomial.continuous_eval (P.map (algebraMap E ℂ)))

/-- Compactness supplies a single positive lower bound for the largest
coefficient. This includes every drop of degree of the test polynomial. -/
theorem uniform_coeff (F : FamilyRing V E d)
    (hne : ∀ c : Coeff d, c ≠ 0 → ∃ y, plug E c y F ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : Coeff d, ‖c‖ = 1 →
      ∃ μ ∈ F.support, δ ≤ ‖MvPolynomial.aeval c (F.coeff μ)‖ := by
  classical
  let v (c : Coeff d) (μ : F.support) := MvPolynomial.aeval c (F.coeff μ.val)
  have hv : Continuous v := continuous_pi fun μ => test_continuous _
  have hp (c : Coeff d) (hc : c ∈ Metric.sphere 0 1) : 0 < ‖v c‖ := by
    rw [norm_pos_iff]
    intro h
    obtain ⟨y,hy⟩ := hne c (by rintro rfl; simp at hc)
    apply hy
    rw [plug_sum]
    refine sum_eq_zero fun μ hμ => ?_
    exact mul_eq_zero_of_left (congrFun h ⟨μ,hμ⟩) _
  obtain ⟨δ,hδ,h⟩ := (isCompact_sphere 0 1).exists_forall_le' hv.norm.continuousOn hp
  refine ⟨δ,hδ,fun c hc => ?_⟩
  by_contra! hno
  exact (h c (by simpa using hc)).not_gt ((pi_norm_lt_iff hδ).mpr fun μ => hno _ μ.property)

theorem determinant_lower (d : ℕ) (hd : ∀ μ ∈ S, (p μ).natDegree ≤ m)
    (hm : ∃ μ ∈ S, (p μ).coeff m ≠ 0) (hp : ∀ a : ℂ, ∃ μ ∈ S, aeval a (p μ) ≠ 0) :
    let F := determinant S p m d
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : Coeff d, ‖c‖ = 1 →
      ∃ μ ∈ F.support, δ ≤ ‖MvPolynomial.aeval c (F.coeff μ)‖ := by
  apply uniform_coeff
  intro c hc
  obtain ⟨y,hy⟩ := resultant_somewhere hd hm hp (poly_ne hc) (poly_degree c)
  exact ⟨y, by rwa [plug_det]⟩

end Champernowne.Descent
