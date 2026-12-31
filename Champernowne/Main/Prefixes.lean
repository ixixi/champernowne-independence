module

public import Champernowne.Main.Period
public import Champernowne.Digits.Limits

/-! # The intersection, the prefix bounds and the liminf criterion -/

@[expose] public noncomputable section

namespace Champernowne

open OrbitProof OAI.NumberTheory.Transcendence Digits Filter

variable {N : ℕ → ℕ} {Ω E : CoeffField}

theorem intersection (hΩ : ST₀ Ω) (hN : StrictMono N) (hE : E ≤ BOn N) :
    acl (Ω ⊔ E ⊔ CField) ⊓ acl (BOn N) = acl E :=
  (theoremD N hN Ω hΩ).intersection hN hE

theorem theoremC (hΩ : ST₀ Ω) (hE : E ≤ B) (x : ℝ)
    (hx : (x : ℂ) ∈ acl (Ω ⊔ E ⊔ CField)) (ho : (x : ℂ) ∉ acl E) :
    prefixConsequences x := by
  apply prefixConsequences_of_not_mem
  intro N hN he
  apply ho
  rw [← intersection hΩ hN (hE.trans (B_le_BOn hN))]
  exact ⟨hx, le_acl _ he⟩

theorem common_scale_independence (hΩ : ST₀ Ω) (hN : StrictMono N) (s : Set ℂ)
    (hs : s ⊆ BOn N) :
    AlgebraicIndependent (Ω ⊔ (B ⊔ IntermediateField.adjoin k s) : CoeffField) codedFamily ∧
    Ω.LinearDisjoint (B ⊔ IntermediateField.adjoin k s ⊔ CField : CoeffField) := by
  have he : B ⊔ IntermediateField.adjoin k s ≤ BOn N :=
    sup_le (B_le_BOn hN) (IntermediateField.adjoin_le_iff.mpr hs)
  exact ⟨independent_mono (sup_le_sup_left he Ω) (independent_on N hN Ω hΩ),
    (disjoint_on N hN Ω hΩ).of_le_right (sup_le_sup_right he _)⟩

theorem common_lengths_independence (hΩ : ST₀ Ω) {J : Type}
    (b : J → Base) (x : J → ℝ) (D : J → ℕ)
    (h : ∃ᶠ n in atTop, ∀ j, factorCount (digit (b j) (x j)) n ≤ D j * n) :
    let S := Set.range fun j => (x j : ℂ)
    AlgebraicIndependent (Ω ⊔ (B ⊔ IntermediateField.adjoin k S) : CoeffField) codedFamily ∧
    Ω.LinearDisjoint (B ⊔ IntermediateField.adjoin k S ⊔ CField : CoeffField) := by
  obtain ⟨N, hN, hm⟩ := mem_of_common_lengths b x D h
  exact common_scale_independence hΩ hN _ fun _ ⟨j, hj⟩ => hj ▸ hm j

theorem liminf_criterion (hΩ : ST₀ Ω) (b : Base) (x : ℝ) (hi : Irrational x)
    (h : GoodLengths (digit b x)) :
    Transcendental (Ω ⊔ CField : CoeffField) (x : ℂ) ∧
    AlgebraicIndependent (Ω ⊔ (B ⊔ IntermediateField.adjoin k {(x : ℂ)}) : CoeffField)
      codedFamily ∧
    Ω.LinearDisjoint (B ⊔ IntermediateField.adjoin k {(x : ℂ)} ⊔ CField : CoeffField) := by
  obtain ⟨N, hN, hm⟩ := mem_of_good_lengths b x h
  have ht := (transcendental_of_good_lengths b x hi h).extendScalars (⊥ : CoeffField)
  refine ⟨fun halg => ht (mem_acl.mp ?_), common_scale_independence hΩ hN _
    (Set.singleton_subset_iff.mpr hm)⟩
  rw [← intersection hΩ hN bot_le, sup_bot_eq]
  exact ⟨mem_acl.mpr halg, le_acl _ hm⟩

theorem C_prefixes (b : ℕ) (hb : 2 ≤ b) : prefixConsequences (C b hb).re := by
  have ht : Transcendental DM (C b hb) :=
    theoremA_classical.transcendental ⟨⟨b,hb⟩, .inl 1⟩
  apply theoremC st₀_bot DM_le_B
  · have hx : C b hb ∈ CField := moment_mem _ _
    simpa [C, moment] using le_acl (⊥ ⊔ DM ⊔ CField)
      ((le_sup_right : CField ≤ ⊥ ⊔ DM ⊔ CField) hx)
  · simpa [C, moment] using (fun he => ht (mem_acl.mp he) : C b hb ∉ acl DM)

theorem C_nonneg (b : ℕ) (hb : 2 ≤ b) : 0 ≤ (C b hb).re := by
  simp only [C, moment, Complex.ofReal_re]
  exact tsum_nonneg fun _ => Finset.sum_nonneg fun _ _ => by positivity

theorem sqrt_prefixes (b : ℕ) (hb : 2 ≤ b) :
    prefixConsequences (Real.sqrt (Real.pi + (C b hb).re)) := by
  let x := Real.sqrt (Real.pi + (C b hb).re)
  have hs : (x : ℂ)^2 = (Real.pi : ℂ) + C b hb := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (add_nonneg Real.pi_pos.le (C_nonneg b hb))]
    simp [C, moment]
  have ht : Transcendental (Curves.periodField ⊔ DM : CoeffField) (C b hb) :=
    period_independent.1.transcendental ⟨⟨b,hb⟩, .inl 1⟩
  have hp : (Real.pi : ℂ) ∈ Curves.periodField ⊔ DM :=
    (le_sup_left : Curves.periodField ≤ Curves.periodField ⊔ DM) piBridge.1
  apply theoremC st₀_period DM_le_B
  · apply mem_acl.mpr
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [hs]
    apply mem_acl.mp
    apply le_acl
    exact add_mem ((le_sup_left : Curves.periodField ⊔ DM ≤ Curves.periodField ⊔ DM ⊔ CField) hp)
      ((le_sup_right : CField ≤ Curves.periodField ⊔ DM ⊔ CField) (moment_mem ⟨b,hb⟩ 1))
  · intro hx
    have he := pow_mem (acl_mono (le_sup_right : DM ≤ Curves.periodField ⊔ DM) hx) 2
    rw [hs] at he
    apply ht
    apply mem_acl.mp
    simpa using sub_mem he (le_acl _ hp)

end Champernowne
