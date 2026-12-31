module

public import Champernowne.Blocks.Remainder
public import Champernowne.Blocks.Scales
public import Champernowne.Old.Scale

/-!
# Inclusion in the approximation field

The block prefix is the only nonconstant small variable. The rational
factor in each retained jump is already an admissible auxiliary variable
by the sublinear height estimate. This also handles arbitrary masks.
-/

@[expose] public noncomputable section

namespace Champernowne

open Filter OrbitProof Old

variable {ι : Base → Type} (σ : (b : Base) → ι b → Mask) (a : Label ι)

theorem block_accuracy (p : ℕ) :
    ∃ t : ℕ, ∀ᶠ n in atTop, ‖family σ a - ((blockPrefix σ a n : ℂ) +
      ∑ s ∈ Finset.range t, (blockU a.fst n s : ℂ) * (blockJ σ a n s : ℂ))‖ ≤
      Real.exp (-(p : ℝ) * n) := by
  have hb := Blocks.base_gt a.fst
  have ht := ((tendsto_pow_atTop_atTop_of_one_lt hb).atTop_mul_const
    (Real.log_pos hb)).atTop_div_const (zero_lt_one.trans hb)
  obtain ⟨t, h⟩ := (ht.eventually_gt_atTop ((p : ℝ)+1)).exists
  refine ⟨t, ?_⟩
  filter_upwards [blockU_decay a.fst t _ h, block_remainder σ a t 1 one_pos] with n hn hn'
  refine hn'.trans ((mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add, show -((p : ℝ)+1)*n + 1*n = -(p : ℝ)*n by ring]

private theorem rat_mem (q : ℚ) : (q : ℂ) ∈ (⊥ : NumField) :=
  (⊥ : NumField).algebraMap_mem q

private def weights (i : Bool) (n : ℕ) : ℂ :=
  if i then 1 else (blockPrefix σ a n : ℂ)

private theorem weights_model :
    Model id ⊥ a.fst.val (weights σ a) (family σ a) := by
  intro p
  obtain ⟨t, ht⟩ := block_accuracy σ a p
  let c : Option (Fin t) → ℕ → ℂ :=
    fun o => o.elim 1 (fun s n => (blockU a.fst n s.val : ℂ))
  let u : Option (Fin t) → ℕ → ℂ :=
    fun o => o.elim 1 (fun s n => (blockJ σ a n s.val : ℂ))
  have h1 : Aux id ⊥ a.fst.val (fun _ => 1) :=
    unit_aux (UnitSeq.one _ _ strictMono_id)
  refine ⟨Option (Fin t), inferInstance, Option.isSome, c, u, ?_, ?_, ?_⟩
  · rintro (_|s)
    · exact h1
    · exact unit_aux (blockU_unit a.fst _ (dvd_refl _) s.val)
  · rintro (_|s)
    · exact h1
    · exact ⟨fun n => rat_mem _, Or.inr (blockJ_small σ a s.val)⟩
  · filter_upwards [ht] with n hn
    rw [Fintype.sum_option]
    simp only [Option.isSome_none, Option.isSome_some, weights, Bool.false_eq_true, ↓reduceIte,
      c, u, Option.elim_none, Option.elim_some, Pi.one_apply, one_mul, mul_one, id_eq]
    rw [Fin.sum_univ_eq_sum_range (fun s =>
      (blockU a.fst n s : ℂ) * (blockJ σ a n s : ℂ)) t]
    exact hn

theorem family_mem_orbit : family σ a ∈ orbitField := by
  let : NumberField (⊥ : NumField) := {}
  apply model_all (show 0 < a.fst.val by have := a.fst.property; omega) _ (weights_model σ a)
  rintro (_|_)
  · exact ⟨fun n => rat_mem _, blockPrefix_height σ a⟩
  · exact ⟨fun _ => one_mem _, HeightO.const strictMono_id 1⟩

/-- Proposition 8.1, with arbitrary masks. -/
theorem oldInclusion :
    B ⊔ IntermediateField.adjoin k (Set.range (family σ)) ≤ orbitField := by
  apply sup_le B_le_orbit
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨a, rfl⟩
  exact family_mem_orbit σ a

end Champernowne
