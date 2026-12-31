module

public import Champernowne.Values.Normalize

/-! # Feeding a fixed resultant polynomial into the moving lower bound -/

@[expose] public noncomputable section

namespace Champernowne.Descent

open OrbitProof OrbitProof.Approx Polynomial NumberField Finset Filter Topology

variable {I V : Type} {N : ℕ → ℕ} {z : I → ℂ} {E : CoeffField} {d : ℕ}

theorem family_bound [Fintype V] (hN : StrictMono N) (hz : Moving z N ⊥)
    (e : V ↪ I) (hE : E ≤ BOn N)
    (F : FamilyRing V E d)
    (hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ c : Coeff d, ‖c‖ = 1 →
      ∃ μ ∈ F.support, δ ≤ ‖MvPolynomial.aeval c (F.coeff μ)‖) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop, ∀ P : ℤ[X], P.natDegree ≤ d →
      1 ≤ polyHeight P → Real.log (polyHeight P) ≤ N n →
      Real.exp (-A * N n) ≤ ‖plug E (normalized P d) (z ∘ e) F‖ := by
  classical
  obtain ⟨δ,hδ,h⟩ := hδ
  let L := (μ : F.support) × ↥(F.coeff μ.val).support
  let β (l : L) : ℂ := (F.coeff l.1.val).coeff l.2.val
  have hβ (l : L) : β l ∈ BOn N := hE ((F.coeff l.1.val).coeff l.2.val).property
  let D := 1 + ∑ l : L, weight l.2.val
  have hD : 0 < D := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => weight_nonneg _)
  let a (c : Coeff d) (_ : Unit) (μ : V →₀ ℕ) (l : L) : ℂ :=
    if l.1.val = μ then powers c l.2.val else 0
  have ha (c : Coeff d) (μ) (hμ : μ ∈ F.support) :
      combine β (a c) () μ = MvPolynomial.aeval c (F.coeff μ) := by
    unfold combine
    rw [Fintype.sum_sigma, sum_eq_single (⟨μ,hμ⟩ : F.support)]
    · rw [MvPolynomial.aeval_eq_eval₂Hom, Champernowne.eval_sum (F.coeff μ) _
        _ (F.coeff μ).support (Subset.refl _), sum_subtype (F.coeff μ).support (fun _ => Iff.rfl)]
      apply sum_congr rfl
      intro ν _
      simp only [a, β, ite_eq_left rfl, powers]
      exact mul_comm _ _
    · intro ν _ hne
      have h' : ν.val ≠ μ := fun h' => hne (Subtype.ext h')
      exact sum_eq_zero fun l _ => by simp [a,h']
    · simp
  let κ (_ : Unit) := (1:ℂ)
  let K : NumField := ⊥
  have : NumberField K := by unfold K; exact {}
  obtain ⟨A,hA,hb⟩ := hz V Unit L e κ (fun _ => one_mem _)
    (linearIndependent_unique_iff.mpr one_ne_zero) β hβ K F.support D hD
  refine ⟨A,hA,?_⟩
  filter_upwards [hb, ((exp_accuracy hD).comp hN.tendsto_atTop).eventually_le_const hδ]
    with n hn hn' P hdeg hH hlog
  let c := normalized P d
  have hm (j : Unit) (μ) (_ : μ ∈ F.support) (l : L) :
      a c j μ l ∈ K ∧ absLogHeight₁ (a c j μ l) ≤ D * N n := by
    unfold a
    split
    · obtain ⟨hk,hb⟩ := power_height hH l.2.val
      have hl : weight l.2.val ≤ D :=
        (single_le_sum (f := fun l : L => weight l.2.val)
          (fun _ _ => weight_nonneg _) (mem_univ l)).trans (le_add_of_nonneg_left zero_le_one)
      exact ⟨hk,hb.trans (mul_le_mul hl hlog (Real.log_nonneg hH) hD.le)⟩
    · refine ⟨K.zero_mem, ?_⟩
      change absLogHeight₁ (((0 : K) : ℂ)) ≤ _
      rw [absLogHeight_coe, OAI.NumberTheory.Transcendence.Arith.height_zero]
      positivity
  obtain ⟨μ,hμ,hc⟩ := h c (normalized_norm hdeg (zero_lt_one.trans_le hH))
  have hsize : HasSize F.support (combine β (a c)) D (N n) :=
    ⟨(), μ, hμ, by rw [ha c μ hμ]; exact hn'.trans hc⟩
  have hsum : PolySum F.support κ (combine β (a c)) (z ∘ e) = plug E c (z ∘ e) F := by
    rw [plug_sum]
    simp only [PolySum, κ, Fintype.sum_unique, one_mul]
    exact sum_congr rfl fun μ hμ => by rw [show (default : Unit) = () from rfl, ha c _ hμ]; rfl
  exact hsum ▸ hn _ hm hsize

theorem scale_bound (hN : StrictMono N) (hz : Moving z N ⊥)
    (hi : AlgebraicIndependent (BOn N) z) (hE : E ≤ BOn N)
    {x : ℂ} (ht : Transcendental E x)
    (hx : IsAlgebraic (IntermediateField.adjoin E (Set.range z)) x) (d : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop, ∀ P : ℤ[X], P.natDegree ≤ d →
      1 ≤ polyHeight P → Real.log (polyHeight P) ≤ N n →
      Real.exp (-A * N n) ≤ ‖aeval x P‖ := by
  obtain ⟨V, hV, e, S, p, hp⟩ := relation_exists ht hx
  obtain ⟨g,m,hg,hd,hm,hprim⟩ := primitive ht hp
  let F := fiber S g (z ∘ e)
  have htop : F.coeff m ≠ 0 := fiber_top ((independent_mono hE hi).comp e e.injective) hm
  have hm' : F.natDegree = m := natDegree_eq_of_le_of_coeff_ne_zero (fiber_degree_le hd) htop
  have hne : F ≠ 0 := fun h => htop (by rw [h, coeff_zero])
  have he : F.eval x = 0 := by rw [fiber_eval]; exact hg.2
  obtain ⟨C, hC, hu⟩ := resultant_upper d hne he
  obtain ⟨A,hA,h⟩ := family_bound hN hz e hE _ (determinant_lower d hd hm hprim)
  refine ⟨A+1,by positivity,?_⟩
  filter_upwards [h, hN.tendsto_atTop.eventually (exp_reserve A C)] with n hn he P hdeg hH hlog
  have hh := hn P hdeg hH hlog
  rw [plug_det, ← hm'] at hh
  have hu' := hh.trans (hu (normalized P d) (normalized_norm hdeg (zero_lt_one.trans_le hH)))
  rw [normalized_eval hdeg, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (zero_le_one.trans hH)] at hu'
  apply le_trans _ (div_le_self (norm_nonneg (aeval x P)) hH)
  exact le_of_mul_le_mul_left (he.trans hu') hC

end Champernowne.Descent
