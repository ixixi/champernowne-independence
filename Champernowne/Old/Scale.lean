module

public import Champernowne.Old.Model
public import Champernowne.Old.Separation

/-!
# The two choices of scales

On all scales we approximate at floor(σ n). For a common subsequence N
we use N i to supply the new generators at the old index ceil(N i / σ).
-/

@[expose] public noncomputable section

namespace Champernowne.Old

open OrbitProof Filter NumberField IntermediateField

variable {K : NumField} {m : ℕ} {I : Type} [Finite I] {y : I → ℕ → ℂ}
  {N : ℕ → ℕ} {z : ℂ}

theorem galois_cover (K : NumField) [NumberField K] :
    ∃ F : NumField, NumberField F ∧ IsGalois ℚ F ∧ K ≤ F := by
  let F := normalClosure ℚ K ℂ
  have : Normal ℚ F := (Algebra.IsAlgebraic.isNormalClosure_normalClosure
    (F := ℚ) (K := K) (L := ℂ) (fun _ => IsAlgClosed.splits _)).normal
  exact ⟨F, {}, {}, fun z hz => K.val.fieldRange_le_normalClosure ⟨⟨z, hz⟩, rfl⟩⟩

theorem model_all [NumberField K] (hm : 0 < m)
    (hy : ∀ i, (∀ n, y i n ∈ K) ∧ HeightO id (y i)) (h : Model id K m y z) :
    z ∈ orbitField := by
  obtain ⟨F, hn, hg, hK⟩ := galois_cover K
  obtain ⟨C, hC, hc⟩ := uniform_height (fun i => (hy i).2)
  refine ⟨F, hn, hg, m, hm, I, inferInstance, 1, C, hC, ?_⟩
  intro σ hs hs' A _
  let q (i : ℕ) := ⌊σ * i⌋₊
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop hs
  have hq : Tendsto q atTop atTop := tendsto_nat_floor_atTop.comp ht
  suffices h' : ApproxOn id F m I 1 C σ A (fun _ : Unit => z) from h'
  apply model_approx (fun i => (hy i).1) h hK hC hc hs hs' hq
  filter_upwards [ht.eventually_ge_atTop 2] with i hi
  change 2 ≤ σ * i at hi
  simp only [id_eq, q]
  exact ⟨by linarith [Nat.lt_floor_add_one (σ*i)], Nat.floor_le (by positivity)⟩

theorem model_on [NumberField K] (hm : 0 < m) (hN : Tendsto N atTop atTop)
    (hy : ∀ i, (∀ n, y i n ∈ K) ∧ HeightO N (y i)) (h : Model N K m y z) :
    z ∈ fieldOn N hN := by
  obtain ⟨F, hn, hg, hK⟩ := galois_cover K
  obtain ⟨C, hC, hc⟩ := uniform_height (fun i => (hy i).2)
  refine ⟨F, hn, hg, m, hm, I, inferInstance, 1, C, hC, ?_⟩
  intro σ hs hs' A _
  apply model_approx (fun i => (hy i).1) h hK hC hc hs hs' (tendsto_id (α := ℕ))
  filter_upwards [hN.eventually_ge_atTop 1] with i hi
  let x := (N i : ℝ)
  have hx : 1 ≤ x := by unfold x; exact_mod_cast hi
  have h₁ := Nat.ceil_lt_add_one (show 0 ≤ x/σ by unfold x; positivity)
  have h₂ := mul_lt_mul_of_pos_left h₁ hs
  rw [mul_add, mul_div_cancel₀ _ hs.ne', mul_one] at h₂
  change σ/2 * (⌈x/σ⌉₊ : ℝ) ≤ x ∧ x ≤ σ * (⌈x/σ⌉₊ : ℝ)
  exact ⟨by linarith, (div_le_iff₀' hs).mp (Nat.le_ceil _)⟩

end Champernowne.Old

namespace Champernowne

open OrbitProof Filter IntermediateField Old

theorem B_le_orbit : B ≤ orbitField := by
  apply adjoin_le_iff.mpr
  rintro z ⟨K, _, m, hm, I, _, y, hy, h⟩
  exact model_all hm hy (model_of_rep tendsto_id h)

theorem BOn_le_flexible {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    BOn N ≤ fieldOn N hN := by
  apply adjoin_le_iff.mpr
  rintro z ⟨K, _, m, hm, I, _, y, hy, h⟩
  exact model_on hm hN hy (model_of_rep hN h)

/-- Separation on one common sequence. No bounded-ratio assumption is needed. -/
theorem oldScale {Ω : CoeffField} (hΩ : ST Ω) {N : ℕ → ℕ} (hN : StrictMono N) :
    Ω.LinearDisjoint (orbitField ⊔ BOn N : CoeffField) :=
  (separation_on hN.tendsto_atTop hΩ).of_le_right
    (sup_le (old_le_fieldOn _) (BOn_le_flexible _))

end Champernowne
