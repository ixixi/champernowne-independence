module

public import Champernowne.Main.Fixed

/-! # Algebraic closures inside the complex numbers -/

@[expose] public noncomputable section

namespace Champernowne

open OrbitProof MvPolynomial

variable {α β : Type} {E F Ω : CoeffField} {x : ℂ} {N : ℕ → ℕ} {f : α → ℂ}

/-- Algebraic closure in the chosen complex field. -/
def acl (E : CoeffField) : CoeffField := (algebraicClosure E ℂ).restrictScalars k

theorem mem_acl : x ∈ acl E ↔ IsAlgebraic E x := mem_algebraicClosure_iff

theorem le_acl (E : CoeffField) : E ≤ acl E :=
  fun x hx => mem_acl.mpr (isAlgebraic_algebraMap (⟨x, hx⟩ : E))

theorem acl_mono (h : E ≤ F) : acl E ≤ acl F := by
  let : Algebra E F := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower E F ℂ := .of_algebraMap_eq fun _ => rfl
  exact fun _ hx => mem_acl.mpr ((mem_acl.mp hx).tower_top F)

theorem acl_idem (E : CoeffField) : acl (acl E) = acl E := by
  refine le_antisymm (fun x h => ?_) (le_acl _)
  by_contra he
  have ht : Transcendental E x := fun h => he (mem_acl.mpr h)
  exact ht.algebraicClosure (mem_acl.mp h)

theorem acl_le_of_le (h : E ≤ acl F) : acl E ≤ acl F :=
  (acl_mono h).trans (acl_idem F).le

theorem independent_mono (h : E ≤ F) (hf : AlgebraicIndependent F f) :
    AlgebraicIndependent E f := by
  let : Algebra E F := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower E F ℂ := .of_algebraMap_eq fun _ => rfl
  exact hf.restrictScalars (IntermediateField.inclusion_injective h)

theorem independent_acl (h : E ≤ acl F) (hf : AlgebraicIndependent F f) :
    AlgebraicIndependent E f := independent_mono h hf.algebraicClosure

theorem exists_basis_in (Ω : CoeffField) :
    ∃ (T : Set ℂ), AlgebraicIndependent k (Subtype.val : T → ℂ) ∧
      T ⊆ Ω ∧ Ω ≤ acl (IntermediateField.adjoin k T) := by
  obtain ⟨T, hT⟩ := (AlgebraicIndependent.matroid k ℂ).exists_isBasis (Ω : Set ℂ)
    (by rw [AlgebraicIndependent.matroid_e]; exact Set.subset_univ _)
  obtain ⟨hai, hsub, hle⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hT
  exact ⟨T, hai, hsub, fun x hx => mem_acl.mpr
    (IntermediateField.isAlgebraic_adjoin_iff.mpr (hle x hx))⟩

/-- Values of all monomials, including the constant monomial. -/
def powers (z : α → ℂ) (μ : α →₀ ℕ) : ℂ := eval z (monomial μ 1)

theorem powers_mem {z : α → ℂ} (h : ∀ i, z i ∈ Ω) (μ : α →₀ ℕ) :
    powers z μ ∈ Ω := by
  rw [powers, eval_monomial, one_mul, Finsupp.prod]
  exact Ω.prod_mem fun _ _ => pow_mem (h _) _

theorem powers_iff (E : Type) [Field E] [Algebra E ℂ] (f : α → ℂ) :
    LinearIndependent E (powers f) ↔ AlgebraicIndependent E f := by
  classical
  rw [linearIndependent_iff', algebraicIndependent_iff]
  constructor
  · intro h p hp
    have hz : ∑ μ ∈ p.support, p.coeff μ • powers f μ = 0 := by
      rw [← hp, aeval_eq_eval₂Hom, eval_sum p _ f p.support (Finset.Subset.refl _)]
      simp only [Algebra.smul_def, powers]
    have he := h _ _ hz
    by_contra hne
    obtain ⟨μ, hμ⟩ := support_nonempty.mpr hne
    exact mem_support_iff.mp hμ (he μ hμ)
  · intro h s g hg μ hμ
    let p : MvPolynomial α E := ∑ ν ∈ s, monomial ν (g ν)
    have hz : aeval f p = 0 := by
      rw [← hg]
      simp only [p, map_sum, aeval_monomial, powers, eval_monomial, one_mul]
      simp only [Algebra.smul_def]
    have he := congrArg (fun q : MvPolynomial α E => q.coeff μ) (h p hz)
    simp only [p, coeff_sum, coeff_monomial, Finset.sum_ite_eq', ite_eq_left hμ] at he
    exact he

theorem Moving.paired (hf : Moving f N Ω) (hN : StrictMono N)
    {z : β → ℂ} (hz : AlgebraicIndependent k z) (hm : ∀ i, z i ∈ Ω) :
    AlgebraicIndependent (BOn N) (Sum.elim z f) := by
  apply AlgebraicIndependent.sumElim_iff.mpr
  refine ⟨hf.independent hN, IntermediateField.algebraicIndependent_adjoin_iff.mp ?_⟩
  let F := (IntermediateField.adjoin (BOn N) (Set.range f)).restrictScalars k
  exact (powers_iff F z).mp (hf.extend_linear hN (powers z) (powers_mem hm) ((powers_iff k z).mpr hz))

theorem Moving.independent_over (hf : Moving f N Ω) (hN : StrictMono N) :
    AlgebraicIndependent (Ω ⊔ BOn N : CoeffField) f := by
  obtain ⟨T, ht, hsub, hΩ⟩ := exists_basis_in Ω
  have hp := hf.paired hN ht fun i => hsub i.property
  have hs : AlgebraicIndependent (BOn N) (Sum.elim f (Subtype.val : T → ℂ)) := by
    convert hp.comp (Equiv.sumComm α T) (Equiv.sumComm α T).injective using 1
    funext i
    cases i <;> rfl
  have ha := IntermediateField.algebraicIndependent_adjoin_iff.mpr
    (AlgebraicIndependent.sumElim_iff.mp hs).2
  let F := (IntermediateField.adjoin (BOn N) (Set.range (Subtype.val : T → ℂ))).restrictScalars k
  have hF : F = BOn N ⊔ IntermediateField.adjoin k T := by
    unfold F
    rw [adjoin_eq_sup, Subtype.range_coe]
  refine independent_acl (F := F) ?_ ha
  rw [hF]
  exact sup_le (hΩ.trans (acl_mono le_sup_right)) (le_sup_left.trans (le_acl _))

end Champernowne
