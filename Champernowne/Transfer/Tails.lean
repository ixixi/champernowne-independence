module

public import Champernowne.Transfer.Expansion
public import Champernowne.Blocks.Germs

/-! # Homogeneity and matching of the actual block expansion -/

@[expose] public noncomputable section

namespace Champernowne.Transfer

open Filter HahnSeries Support Blocks

variable {F : Ultrafilter ℕ} {K : NumField} {Γ : Type} [AddCommGroup Γ]
    {P : UnitFrame K (SeqField F K) Γ} {M : ℕ → ℕ}

section Formal

variable {L : Type} [Field L]

/-- At a cutoff equal to a weight, the corresponding term is omitted. -/
theorem agree_partial {w : ℕ → ℝ} (hw : StrictMono w) (u : ℕ → L) (t : ℕ) :
    Agree (w t) (formalSeries w u hw) (∑ i ∈ Finset.range t, single (w i) (u i)) := by
  intro a ha
  rw [HahnSeries.coeff_sum]
  by_cases hm : a ∈ Set.range w
  · obtain ⟨i, rfl⟩ := hm
    rw [formalSeries_coeff, Finset.sum_eq_single_of_mem i
      (Finset.mem_range.mpr (hw.lt_iff_lt.mp ha))]
    · simp
    · intro j _ hne
      exact coeff_single_of_ne (fun h => hne (hw.injective h.symm))
  · rw [formalSeries_zero _ _ _ hm]
    exact (Finset.sum_eq_zero fun i _ => coeff_single_of_ne
      (show a ≠ w i from fun he => hm ⟨i, he.symm⟩)).symm

theorem blockF_mem (W : Subfield L) {x y : L} (hx : x ∈ W) (hy : y ∈ W)
    (r : ℕ) : blockF x y r ∈ W := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero => rw [blockF]; exact W.inv_mem (W.sub_mem hy W.one_mem)
    | succ r =>
      rw [blockF]
      exact W.div_mem (W.add_mem (W.pow_mem hx _) (W.sum_mem fun i _ =>
        W.mul_mem (natCast_mem W _) (ih i i.isLt))) (W.sub_mem hy W.one_mem)

theorem blockRev_mem (W : Subfield L) {x y : L} (hx : x ∈ W) (hy : y ∈ W) :
    blockRev x y ∈ W :=
  W.sub_mem (W.div_mem (W.sub_mem hx W.one_mem) (W.sub_mem hy W.one_mem))
    (W.div_mem W.one_mem (W.pow_mem (W.sub_mem hy W.one_mem) _))

theorem blockJump_mem (W : Subfield L) {x : L} (hx : x ∈ W)
    (b : Base) (r : ℕ) (prev next : Bool) : blockJump b r prev next x ∈ W := by
  have hb : (b.val : L) ∈ W := natCast_mem W _
  have hbx := W.mul_mem hb hx
  apply W.sub_mem
  · unfold blockFront
    split
    · exact blockRev_mem _ hbx hbx
    · exact blockF_mem _ hx hbx _
  · unfold blockBack
    split
    · exact blockRev_mem _ (W.div_mem hx hb) hx
    · exact blockF_mem _ hx hx _

end Formal

theorem realizes_formal {w : ℕ → ℝ} (hw : StrictMono w) (ht : Tendsto w atTop atTop)
    {u : ℕ → SeqField F K} (hu : ∀ i, Fraction P (u i) (single (w i) (u i)))
    {x : SeqField F ℂ}
    (hr : ∀ t, Rate M (w t) (x - ∑ i ∈ Finset.range t, toComplexSeq F K (u i))) :
    Realizes M P x (formalSeries w u hw) := by
  refine ⟨⟨w 0, by simpa using hr 0⟩, ?_⟩
  intro a
  obtain ⟨t, hta⟩ := (ht.eventually (eventually_ge_atTop a)).exists
  refine ⟨∑ i ∈ Finset.range t, u i, ∑ i ∈ Finset.range t, single (w i) (u i),
    Fraction.sum (fun i _ => hu i), ?_, (agree_partial hw u t).mono hta⟩
  rw [map_sum]
  exact (hr t).mono hta

variable (K : NumField) [NumberField K] (hM : Tendsto M (F : Filter ℕ) atTop)
    {ι : Base → Type} (σ : (b : Base) → ι b → Mask)

theorem Z_scalar (b : Base) : Z F K M b ∈ scalars (frame K hM) := by
  obtain ⟨g, c, -, he, hw⟩ := Z_degree K hM b
  rw [mem_scalars, he, ← hw]
  exact (Lift.gen g c).fraction

theorem jump_scalar (a : Label ι) (t : ℕ) : jump F K M σ a t ∈ scalars (frame K hM) :=
  blockJump_mem (scalars (frame K hM)).toSubfield
    (mul_mem (pow_mem (natCast_mem _ _) _) (Z_scalar K hM a.fst)) _ _ _ _

theorem block_fraction (a : Label ι) (t : ℕ) :
    Fraction (frame K hM) (U F K M a.fst t * jump F K M σ a t)
      (single (wt hM a.fst t) (U F K M a.fst t * jump F K M σ a t)) := by
  apply single_mul_of_mem_scalars _ (jump_scalar K hM σ a t)
  obtain ⟨g, c, -, he, hw⟩ := U_degree K hM a.fst t
  rw [he, ← hw]
  exact Lift.gen g c

theorem realizes_series (a : Label ι)
    (hr : ∀ t, Rate M (wt hM a.fst t)
      ((Germ.const (family σ a) - toComplexSeq F K (prefixGerm F K M σ a)) -
        ∑ i ∈ Finset.range t, toComplexSeq F K (U F K M a.fst i * jump F K M σ a i))) :
    Realizes M (frame K hM)
      ((fun n => family σ a - (blockPrefix σ a (M n) : ℂ)) : SeqField F ℂ)
      (series K hM σ a) := by
  have he : ((fun n => family σ a - (blockPrefix σ a (M n) : ℂ)) : SeqField F ℂ) =
      Germ.const (family σ a) - toComplexSeq F K (prefixGerm F K M σ a) := by
    rw [prefixGerm, toComplexSeq_coe]
    change _ = ((fun _ : ℕ => family σ a) : SeqField F ℂ) - _
    rw [← Germ.coe_sub]
    congr 1
  rw [he]
  exact realizes_formal (wt_strict hM _) (wt_tendsto hM _) (block_fraction K hM σ a) hr

end Champernowne.Transfer
