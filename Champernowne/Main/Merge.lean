module

public import Champernowne.Main.Split

/-! # Moving bounds after adjoining an independent left family -/

@[expose] public noncomputable section

namespace Champernowne

open OrbitProof NumberField Filter

variable {α β : Type} {Ω : CoeffField} {N : ℕ → ℕ} {f : α → ℂ}

/-- Grading by the exponents of the left variables converts a moving
polynomial in the combined family into the expression of Theorem D. -/
theorem Moving.merge (hf : Moving f N Ω) (hN : StrictMono N)
    {z : β → ℂ} (hz : AlgebraicIndependent k z) (hm : ∀ i, z i ∈ Ω) :
    Moving (Sum.elim z f) N ⊥ := by
  classical
  intro V J L hV hJ hL X κ hκ hli b hb K hK S D hd
  obtain ⟨W, hW, Y, e, he⟩ := Split.separate f z X
  let U := S.image (fun μ => (e μ).1)
  let T := S.image (fun μ => (e μ).2)
  have hu : ∀ μ ∈ S, (e μ).1 ∈ U := fun μ h => Finset.mem_image_of_mem _ h
  have ht : ∀ μ ∈ S, (e μ).2 ∈ T := fun μ h => Finset.mem_image_of_mem _ h
  let c (p : J × U) := κ p.1 * powers z p.2.val
  have hc (p : J × U) : c p ∈ Ω := mul_mem ((bot_le : (⊥ : CoeffField) ≤ Ω) (hκ p.1)) (powers_mem hm _)
  have hpw : LinearIndependent k (powers z ∘ (Subtype.val : U → β →₀ ℕ)) :=
    ((powers_iff k z).mpr hz).comp _ Subtype.val_injective
  have hl : LinearIndependent k c := Split.independent (I := U) (κ := κ)
    (z := powers z ∘ (Subtype.val : U → β →₀ ℕ)) hκ hli hpw
  let D' := D + |absLogHeight₁ (0:ℂ)|
  have hD : D ≤ D' := le_add_of_nonneg_right (abs_nonneg _)
  obtain ⟨A, ha, hA⟩ := hf W (J × U) L Y c hc hl b hb K T D' (hd.trans_le hD)
  refine ⟨A, ha, ?_⟩
  filter_upwards [hA, hN.tendsto_atTop.eventually_ge_atTop 1] with n hn hp a hax hsize
  let a' (p : J × U) (ν : W →₀ ℕ) := Split.pad S e a p.1 (p.2.val, ν)
  have ha' (p : J × U) (ν : W →₀ ℕ) (_ : ν ∈ T) (l : L) :
      a' p ν l ∈ K ∧ absLogHeight₁ (a' p ν l) ≤ D' * N n := by
    by_cases h : (p.2.val, ν) ∈ Set.range (fun μ : S => e μ.val)
    · obtain ⟨μ, hμ⟩ := h
      unfold a'
      rw [← hμ, Split.pad_mem S e a _ _ μ.property]
      obtain ⟨h1, h2⟩ := hax p.1 μ μ.property l
      exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right hD (by positivity))⟩
    · unfold a'
      rw [Split.pad_out S e a _ _ h, Pi.zero_apply]
      refine ⟨zero_mem _, le_trans ?_
        (le_mul_of_one_le_right (hd.trans_le hD).le (by exact_mod_cast hp))⟩
      exact (le_abs_self _).trans (le_add_of_nonneg_left hd.le)
  obtain ⟨j, μ, hμ, hh⟩ := hsize
  have hs : HasSize T (combine b a') D' (N n) := by
    refine ⟨(j, ⟨(e μ).1, hu μ hμ⟩), (e μ).2, ht μ hμ, ?_⟩
    have eq : combine b a' (j, ⟨(e μ).1, hu μ hμ⟩) (e μ).2 = combine b a j μ := by
      unfold combine a'
      simp only [Prod.mk.eta, Split.pad_mem S e a j μ hμ]
    rw [eq]
    exact (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hD) (by positivity))).trans hh
  rw [Split.poly_sum S e U T hu ht _ z _ he a b κ]
  exact hn a' ha' hs

theorem Moving.reduce_algebraic (hf : Moving f N Ω) (hN : StrictMono N)
    (E : CoeffField) {x : ℂ} (hx : x ∈ acl (Ω ⊔ E ⊔ IntermediateField.adjoin k (Set.range f))) :
    ∃ (I : Type) (Z : I → ℂ), AlgebraicIndependent (BOn N) Z ∧ Moving Z N ⊥ ∧
      IsAlgebraic (IntermediateField.adjoin E (Set.range Z)) x := by
  obtain ⟨T, ht, hsub, hΩ⟩ := exists_basis_in Ω
  let z := (Subtype.val : T → ℂ)
  have hz (i) : z i ∈ Ω := hsub i.property
  have hΩ' : Ω ≤ acl (IntermediateField.adjoin k (Set.range z)) := by
    unfold z
    rwa [Subtype.range_coe]
  refine ⟨T ⊕ α, Sum.elim z f, hf.paired hN ht hz, hf.merge hN ht hz, ?_⟩
  have h := basis_reduction E hΩ' hx
  rw [← adjoin_eq_sup] at h
  exact mem_acl.mp h

end Champernowne
