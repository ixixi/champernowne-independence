module

public import Champernowne.Main.Closures

/-! # Descent to the coefficient field at a common scale -/

@[expose] public noncomputable section

namespace Champernowne

open OrbitProof

variable {α β : Type} {E F Ω : CoeffField} {x : ℂ} {N : ℕ → ℕ} {f : α → ℂ}

theorem independent_pair (f : α → ℂ) (z : β → ℂ) (E : CoeffField) :
    AlgebraicIndependent E (Sum.elim z f) ↔
      AlgebraicIndependent E f ∧ AlgebraicIndependent
        (E ⊔ IntermediateField.adjoin k (Set.range f) : CoeffField) z := by
  rw [AlgebraicIndependent.sumElim_iff, ← adjoin_eq_sup,
    ← IntermediateField.algebraicIndependent_adjoin_iff]
  rfl

theorem independent_flip {z : β → ℂ} (h : AlgebraicIndependent E (Sum.elim z f)) :
    AlgebraicIndependent E (Sum.elim f z) := by
  convert h.comp (Equiv.sumComm α β) (Equiv.sumComm α β).injective using 1
  funext i
  cases i <;> rfl

theorem independent_one (E : CoeffField) (x : ℂ) :
    AlgebraicIndependent E (fun _ : Unit => x) ↔ x ∉ acl E := by
  rw [algebraicIndependent_unique_type_iff, mem_acl]
  rfl

theorem independent_descent (h : E ≤ F) (hf : AlgebraicIndependent F f) (hx : x ∈ acl F)
    (halg : x ∈ acl (E ⊔ IntermediateField.adjoin k (Set.range f))) : x ∈ acl E := by
  by_contra htr
  let z : Unit → ℂ := fun _ => x
  have hsub : E ⊔ IntermediateField.adjoin k (Set.range z) ≤ acl F := by
    refine sup_le (h.trans (le_acl _)) (IntermediateField.adjoin_le_iff.mpr ?_)
    rintro _ ⟨_, rfl⟩
    exact hx
  have hz : AlgebraicIndependent E z := (independent_one E x).mpr htr
  have hpair := (independent_pair z f E).mpr ⟨hz, independent_acl hsub hf⟩
  exact ((independent_one _ x).mp ((independent_pair f z E).mp (independent_flip hpair)).2) halg

/-- Replace the left field by a transcendence basis inside it. -/
theorem basis_reduction (E : CoeffField) {z : β → ℂ}
    (hz : Ω ≤ acl (IntermediateField.adjoin k (Set.range z))) :
    acl (Ω ⊔ E ⊔ IntermediateField.adjoin k (Set.range f)) ≤
      acl (E ⊔ IntermediateField.adjoin k (Set.range (Sum.elim z f))) := by
  let W := IntermediateField.adjoin k (Set.range (Sum.elim z f))
  have h₁ : IntermediateField.adjoin k (Set.range z) ≤ W :=
    IntermediateField.adjoin.mono _ _ _ (fun _ ⟨i, hi⟩ => ⟨Sum.inl i, hi⟩)
  have h₂ : IntermediateField.adjoin k (Set.range f) ≤ W :=
    IntermediateField.adjoin.mono _ _ _ (fun _ ⟨i, hi⟩ => ⟨Sum.inr i, hi⟩)
  refine acl_le_of_le (sup_le (sup_le ?_ ?_) ?_)
  · exact hz.trans (acl_mono (h₁.trans le_sup_right))
  · exact le_sup_left.trans (le_acl _)
  · exact h₂.trans (le_sup_right.trans (le_acl _))

/-- Equation (12), valid even if the smaller right field is chosen on this
particular sequence of scales. -/
theorem Moving.intersection (hf : Moving f N Ω) (hN : StrictMono N) (hE : E ≤ BOn N) :
    acl (Ω ⊔ E ⊔ IntermediateField.adjoin k (Set.range f)) ⊓ acl (BOn N) = acl E := by
  obtain ⟨T, ht, hsub, hΩ⟩ := exists_basis_in Ω
  have hp := hf.paired hN ht fun i => hsub i.property
  have hΩ' : Ω ≤ acl (IntermediateField.adjoin k (Set.range (Subtype.val : T → ℂ))) := by
    rwa [Subtype.range_coe]
  refine le_antisymm (fun x hx => ?_) (le_inf
    (acl_mono (le_sup_right.trans le_sup_left)) (acl_mono hE))
  exact independent_descent hE hp hx.2 (basis_reduction E hΩ' hx.1)

end Champernowne
