module

public import Champernowne.Old.Flexible
public import OrbitProof.Algebra.Disjoint

/-!
# Linear disjointness on a common sequence of scales

Adapted from OrbitProof.Algebra.Separation at a3d8ac123c83.
The real scales in the scalar estimate are the chosen rounded scales.
The proof takes the degree and number of small-height variables from the
joint approximation before asking for a threshold in the scalar estimate.
-/

public section
namespace Champernowne.Old

open OrbitProof

open Filter NumberField MvPolynomial
open scoped TensorProduct Topology

variable {ι : Type} [Fintype ι] {Ω : IntermediateField k ℂ} {N : ℕ → ℕ}

private theorem cancel_numerators (c u g : ι → ℂ) {b : ℂ} (hb : b ≠ 0)
    (h : ∑ i, c i * u i = 0) {δ q : ℝ} (he : ∀ i, ‖g i / b - u i‖ ≤ δ)
    (hq : (∑ i, ‖c i‖) * δ ≤ q) :
    ‖∑ i, c i * g i‖ ≤ ‖b‖ * q := by
  have hsum : ∑ i, c i * (g i / b - u i) = (∑ i, c i * g i) / b := by
    simp only [mul_sub, Finset.sum_sub_distrib, h, sub_zero, ← mul_div_assoc, Finset.sum_div]
  rw [mul_comm, ← div_le_iff₀ (norm_pos_iff.mpr hb), ← norm_div, ← hsum]
  refine (norm_sum_le _ _).trans (le_trans ?_ hq)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (he i) (norm_nonneg _)

/-- No element of the numeric kernel can have a nonzero formal expansion. -/
theorem kernel_on (hN : Tendsto N atTop atTop) (hs : ScalarBound Ω) (c : ι → Ω) (u : ι → ℂ)
    (hu : ∀ i, u i ∈ fieldOn N hN) (h : ∑ i, (c i : ℂ)*u i = 0) :
    (∑ i, c i ⊗ₜ[k] u i) = 0 := by
  by_contra hne
  obtain ⟨K, _, _, m, hm, Y, _, D, C, hC, ha⟩ := (admissibleOn_iff (u := u) hN).mpr hu
  obtain ⟨η, hη, hbound⟩ := hs K Y D m hm 1 one_pos
  let σ := min 1 (η/C)
  have hσ : 0 < σ := lt_min one_pos (div_pos hη hC)
  have hc : C*σ ≤ η := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (min_le_right _ _)
  obtain ⟨Z, T, _, _, U, P, t, y, z, hb, hz, happ⟩ :=
    ha σ hσ (min_le_left _ _) 2 (by norm_num)
  obtain ⟨j, hj⟩ : ∃ j, ∃ᶠ n in atTop, t n = j :=
    frequently_exists.mp (Eventually.of_forall (fun i => ⟨t i, rfl⟩)).frequently
  obtain ⟨φ, hφ, hf⟩ := extraction_of_frequently_atTop hj
  have ht := hφ.tendsto_atTop
  have htN := (large_tendsto hN hσ).comp ht
  let b (i : ℕ) : ℂ := eval (Sum.elim (y (φ i)) (z (φ i))) (P j).den
  have ha' : ∀ᶠ i in atTop, (P j).Approx (y (φ i)) (z (φ i)) u
      (Real.exp (-(2:ℝ) * large N σ (φ i))) := by
    filter_upwards [ht.eventually happ] with i hi
    simpa only [hf i] using hi.2
  have hb' : ∀ᶠ i in atTop, b i ≠ 0 := by
    filter_upwards [ha'] with i hi
    simpa [b] using hi.1
  refine hbound Z U ι (P j).num c (fun i => large N σ (φ i)) (y ∘ φ) (z ∘ φ) b _
    (hb j).2 (tendsto_natCast_atTop_atTop.comp htN) ?_ (fun l => (hz l).subseq ht)
    hb' hne ?_ ?_
  · filter_upwards [ht.eventually happ] with i hi
    exact fun l => (hi.1 l).trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
  · apply TensorTendsto.sum_tmul
    intro l
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) (ha'.mono fun _ h => h.2 l)
      ((exp_accuracy (A := 2) (by norm_num)).comp htN)
  · filter_upwards [ha', hb', htN.eventually (exp_reserve 1 (∑ l, ‖(c l : ℂ)‖))]
      with i hi hbi hi'
    refine cancel_numerators (fun l => (c l : ℂ)) u _ hbi h hi.2 ?_
    simpa only [one_add_one_eq_two, Function.comp_apply] using hi'

/-- Separation of the entire flexible field. -/
theorem separation_on (hN : Tendsto N atTop atTop) (hΩ : ST Ω) :
    Ω.LinearDisjoint (fieldOn N hN) := by
  rw [IntermediateField.linearDisjoint_iff', Subalgebra.linearDisjoint_iff_injective]
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let f := Algebra.TensorProduct.map (AlgHom.id k Ω) (fieldOn N hN).val
  have hinj : Function.Injective f := scalarExtension_injective (fieldOn N hN).val Subtype.val_injective
  apply hinj
  obtain ⟨n, c, u, rfl⟩ := TensorProduct.exists_sum_tmul_eq x
  simp only [map_sum, Subalgebra.mulMap_tmul] at hx
  simp only [f, map_sum, map_zero, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  exact kernel_on hN (scalarEstimate hΩ) c (fun i => u i) (fun i => (u i).property) hx

end Champernowne.Old
