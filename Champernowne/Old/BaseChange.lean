module

public import Champernowne.Core.Basic
public import OrbitProof.Algebra.Composite

/-!
# Passing to an intermediate right field

Starting with disjoint left and right fields over the algebraic numbers,
one can move any subfield of the right field into the base. This yields
both the intersection used for exact exponents and algebraic descent.
-/

@[expose] public noncomputable section

namespace Champernowne.Old

open OrbitProof IntermediateField
open scoped TensorProduct IntermediateField.algebraAdjoinAdjoin

variable {Ω E F : CoeffField}

theorem adjoin_disjoint (h : Ω.LinearDisjoint F) (he : E ≤ F) :
    (extendScalars he).toSubalgebra.LinearDisjoint (Algebra.adjoin E (Ω : Set ℂ)) := by
  let b := Module.Free.chooseBasis k Ω
  let w := Ω.val ∘ b
  have hE : LinearIndependent E w := (h.of_le_right he).linearIndependent_left b.linearIndependent
  have hs : (Algebra.adjoin E (Ω : Set ℂ)).toSubmodule = Submodule.span E (Set.range w) :=
    Ω.toSubalgebra.adjoin_eq_span_basis E b
  let d := (Module.Basis.span hE).map (LinearEquiv.ofEq _ _ hs.symm)
  apply Subalgebra.LinearDisjoint.of_basis_right _ _ d
  have hw : (Algebra.adjoin E (Ω : Set ℂ)).val ∘ d = w := by
    funext i
    change ((Module.Basis.span hE i : Submodule.span E (Set.range w)) : ℂ) = w i
    exact Module.Basis.coe_span_apply hE i
  rw [hw]
  exact h.linearIndependent_left b.linearIndependent

set_option synthInstance.maxHeartbeats 90000 in
theorem base_change (h : Ω.LinearDisjoint F) (he : E ≤ F) :
    (extendScalars he).LinearDisjoint (adjoin E (Ω : Set ℂ)) := by
  let b := Module.Free.chooseBasis E (extendScalars he)
  apply IntermediateField.LinearDisjoint.of_basis_left b
  apply (LinearIndependent.iff_fractionRing (Algebra.adjoin E (Ω : Set ℂ))
    (adjoin E (Ω : Set ℂ))).mp
  exact (adjoin_disjoint h he).linearIndependent_left_of_flat b.linearIndependent

theorem sup_cast (E Ω : CoeffField) :
    (adjoin E (Ω : Set ℂ)).restrictScalars k = Ω ⊔ E := by
  have h (T : CoeffField) : adjoin k (T : Set ℂ) = T :=
    le_antisymm (adjoin_le_iff.mpr (fun _ ht => ht)) (fun _ ht => subset_adjoin k _ ht)
  rw [restrictScalars_adjoin, adjoin_union, h, h, sup_comm]

theorem intersection (h : Ω.LinearDisjoint F) (he : E ≤ F) : (Ω ⊔ E) ⊓ F = E := by
  apply le_antisymm _ (le_inf le_sup_right he)
  rw [← sup_cast]
  rintro x ⟨hx, hx'⟩
  have hm : x ∈ extendScalars he ⊓ adjoin E (Ω : Set ℂ) := ⟨hx', hx⟩
  rw [(base_change h he).inf_eq_bot, mem_bot] at hm
  obtain ⟨e, rfl⟩ := hm
  exact e.property

theorem powers_independent {B : CoeffField} {x : ℂ} (hx : Transcendental B x) :
    LinearIndependent B (fun n : ℕ => x^n) := by
  have hi := (Polynomial.basisMonomials B).linearIndependent.map'
    (Polynomial.aeval (R := B) x).toLinearMap
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hx))
  simpa [Function.comp_def] using hi

theorem descent (h : Ω.LinearDisjoint F) (he : E ≤ F) {x : ℂ} (hx : x ∈ F)
    (ht : Transcendental E x) : Transcendental (adjoin E (Ω : Set ℂ)) x := by
  let L := extendScalars he
  let y : L := ⟨x, hx⟩
  have hi : LinearIndependent E (fun n : ℕ => y^n) :=
    LinearIndependent.of_comp L.val.toLinearMap (powers_independent ht)
  have hi' : LinearIndependent (adjoin E (Ω : Set ℂ)) (fun n : ℕ => x^n) :=
    (base_change h he).linearIndependent_left hi
  rintro ⟨p, hp, hx⟩
  rw [Polynomial.aeval_eq_sum_range] at hx
  have hc := linearIndependent_iff'.mp hi' _ p.coeff hx
  exact hp (Polynomial.ext fun n => by
    rw [Polynomial.coeff_zero]
    rcases lt_or_ge p.natDegree n with hn|hn
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt hn
    · exact hc n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))

end Champernowne.Old
