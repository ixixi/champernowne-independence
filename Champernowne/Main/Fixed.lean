module

public import Champernowne.Core.Translate

/-! # Fixed relations over the field of comparison values -/

@[expose] public noncomputable section

namespace Champernowne

open Filter OrbitProof NumberField MvPolynomial
open scoped Topology IntermediateField.algebraAdjoinAdjoin

variable {α V J : Type} {Ω : CoeffField} {N : ℕ → ℕ} {f : α → ℂ}

private theorem fixed_bound [Fintype V] [Fintype J] (hf : Moving f N Ω)
    (hN : StrictMono N) (X : V ↪ α) (κ : J → ℂ) (hκ : ∀ j, κ j ∈ Ω)
    (hli : LinearIndependent k κ) (S : Finset (V →₀ ℕ))
    (b : J → (V →₀ ℕ) → ℂ) (hb : ∀ j μ, b j μ ∈ BOn N)
    (he : PolySum S κ b (f ∘ X) = 0) : ∀ j μ, μ ∈ S → b j μ = 0 := by
  classical
  intro j μ hμ
  by_contra h
  let β (l : J × S) := b l.1 l.2.val
  let a (i : J) (ν : V →₀ ℕ) (l : J × S) : ℂ :=
    if (l.1, l.2.val) = (i, ν) then 1 else 0
  have hc (i : J) (ν) (hν : ν ∈ S) : combine β a i ν = b i ν := by
    unfold combine
    rw [Finset.sum_eq_single (i, ⟨ν, hν⟩)]
    · simp [a, β]
    · intro l _ hl
      have h' : (l.1, l.2.val) ≠ (i, ν) := fun eq => hl (Prod.ext
        (Prod.mk.inj eq |>.1) (Subtype.ext (Prod.mk.inj eq |>.2)))
      rw [show a i ν l = 0 from ite_eq_right h', zero_mul]
    · simp
  have he' : PolySum S κ (combine β a) (f ∘ X) = 0 := by
    rw [← he]
    exact Finset.sum_congr rfl fun i _ => congrArg (κ i * ·)
      (Finset.sum_congr rfl fun ν hν => by rw [hc i ν hν])
  let : NumberField (⊥ : NumField) := {}
  let D := |absLogHeight₁ (1:ℂ)| + |absLogHeight₁ (0:ℂ)| + 1
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨A, _, hA⟩ := hf V J (J × S) X κ hκ hli β
    (fun l => hb l.1 l.2.val) ⊥ S D hd
  have hsize : ∀ᶠ n in atTop, Real.exp (-D * N n) < ‖b j μ‖ :=
    ((exp_accuracy hd).comp hN.tendsto_atTop).eventually (gt_mem_nhds (norm_pos_iff.mpr h))
  obtain ⟨n, hn, hn', hn''⟩ :=
    (hA.and (hsize.and (hN.tendsto_atTop.eventually_ge_atTop 1))).exists
  have hD : D ≤ D * N n := le_mul_of_one_le_right hd.le (by exact_mod_cast hn'')
  have ha (i : J) (ν : V →₀ ℕ) (_ : ν ∈ S) (l : J × S) :
      a i ν l ∈ (⊥ : NumField) ∧ absLogHeight₁ (a i ν l) ≤ D * N n := by
    unfold a
    split
    · refine ⟨one_mem _, le_trans ?_ hD⟩
      unfold D
      linarith [le_abs_self (absLogHeight₁ (1:ℂ)), abs_nonneg (absLogHeight₁ (0:ℂ))]
    · refine ⟨zero_mem _, le_trans ?_ hD⟩
      unfold D
      linarith [le_abs_self (absLogHeight₁ (0:ℂ)), abs_nonneg (absLogHeight₁ (1:ℂ))]
  have contradiction := hn a ha ⟨j, μ, hμ, by rw [hc j μ hμ]; exact hn'.le⟩
  rw [he', norm_zero] at contradiction
  exact (Real.exp_pos _).not_ge contradiction

theorem Moving.finite_relations [Fintype V] [Fintype J] (hf : Moving f N Ω)
    (hN : StrictMono N) (X : V ↪ α) (κ : J → ℂ) (hκ : ∀ j, κ j ∈ Ω)
    (hli : LinearIndependent k κ) (p : J → MvPolynomial V (BOn N))
    (he : ∑ j, κ j * aeval (f ∘ X) (p j) = 0) : ∀ j, p j = 0 := by
  classical
  let S := Finset.univ.biUnion fun j => (p j).support
  have hs (j) : (p j).support ⊆ S :=
    Finset.subset_biUnion_of_mem (fun j => (p j).support) (Finset.mem_univ j)
  let b (j : J) (μ : V →₀ ℕ) : ℂ := (p j).coeff μ
  have he' : PolySum S κ b (f ∘ X) = 0 := by
    rw [← he]
    exact Finset.sum_congr rfl fun j _ => congrArg (κ j * ·)
      (eval_sum (p j) (algebraMap (BOn N) ℂ) (f ∘ X) S (hs j)).symm
  have hz := fixed_bound hf hN X κ hκ hli S b (fun j μ => ((p j).coeff μ).property) he'
  intro j
  ext1 μ
  by_cases hμ : μ ∈ S
  · rw [AddMonoidAlgebra.coeff_zero]
    exact Subtype.ext (hz j μ hμ)
  · rw [notMem_support_iff.mp (fun h => hμ (hs j h)), AddMonoidAlgebra.coeff_zero]; rfl

theorem Moving.relations [Fintype J] (hf : Moving f N Ω)
    (hN : StrictMono N) (κ : J → ℂ) (hκ : ∀ j, κ j ∈ Ω) (hli : LinearIndependent k κ)
    (p : J → MvPolynomial α (BOn N))
    (he : ∑ j, κ j * aeval f (p j) = 0) : ∀ j, p j = 0 := by
  classical
  let s := Finset.univ.biUnion fun j => (p j).vars
  let X : s ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  have hs (j) : ↑(p j).vars ⊆ Set.range X := by
    intro i hi
    exact ⟨⟨i, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hi⟩⟩, rfl⟩
  choose q hq using fun j => exists_rename_eq_of_vars_subset_range (p j) X X.injective (hs j)
  have hv : ∑ j, κ j * aeval (f ∘ X) (q j) = 0 := by
    simpa only [← aeval_rename, hq] using he
  intro j
  rw [← hq, hf.finite_relations hN X κ hκ hli q hv j, map_zero]

theorem Moving.independent (hf : Moving f N Ω) (hN : StrictMono N) :
    AlgebraicIndependent (BOn N) f := by
  rw [algebraicIndependent_iff]
  intro p hp
  exact hf.relations hN (fun _ : Unit => (1:ℂ)) (fun _ => one_mem _)
    (linearIndependent_unique_iff.mpr one_ne_zero) (fun _ => p) (by simpa using hp) ()

theorem Moving.extend_linear (hf : Moving f N Ω) (hN : StrictMono N)
    (κ : J → ℂ) (hκ : ∀ j, κ j ∈ Ω) (hli : LinearIndependent k κ) :
    LinearIndependent (IntermediateField.adjoin (BOn N) (Set.range f)) κ := by
  classical
  apply (LinearIndependent.iff_fractionRing (Algebra.adjoin (BOn N) (Set.range f))
    (IntermediateField.adjoin (BOn N) (Set.range f))).mp
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hp (i : s) : ∃ p : MvPolynomial α (BOn N), aeval f p = (g i).val := by
    have hh (z : ℂ) (hz : z ∈ Algebra.adjoin (BOn N) (Set.range f)) :
        ∃ p : MvPolynomial α (BOn N), aeval f p = z := by
      rwa [Algebra.adjoin_range_eq_range_aeval] at hz
    exact hh _ (g i).property
  choose p hp using hp
  have h : ∑ i : s, κ i * aeval f (p i) = 0 := by
    simp_rw [hp, mul_comm (κ _)]
    exact hg
  have hz := hf.relations hN (κ ∘ Subtype.val : s → ℂ) (fun i => hκ _)
    (hli.comp _ Subtype.val_injective) p h
  intro i
  apply Subtype.ext
  rw [← hp, hz, map_zero]
  rfl

theorem adjoin_eq_sup (B₀ : CoeffField) (s : Set ℂ) :
    (IntermediateField.adjoin B₀ s).restrictScalars k = B₀ ⊔ IntermediateField.adjoin k s := by
  rw [IntermediateField.restrictScalars_adjoin, IntermediateField.adjoin_union,
    IntermediateField.adjoin_self]

theorem Moving.disjoint (hf : Moving f N Ω) (hN : StrictMono N) :
    Ω.LinearDisjoint (BOn N ⊔ IntermediateField.adjoin k (Set.range f) : CoeffField) := by
  rw [← adjoin_eq_sup]
  let e := Module.Free.chooseBasis k Ω
  apply IntermediateField.LinearDisjoint.of_basis_left e
  exact hf.extend_linear hN _ (fun i => (e i).property)
    (e.linearIndependent.map' Ω.val.toLinearMap (LinearMap.ker_eq_bot.mpr Ω.val.injective))

end Champernowne
