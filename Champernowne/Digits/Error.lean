module

public import Champernowne.Digits.Scales

/-! # Logarithmic Hamming perturbations on a common sequence of prefixes -/

@[expose] public noncomputable section
namespace Champernowne.Digits
open Finset Filter OrbitProof
open scoped Classical

variable {α β : Type}

theorem complexity_map (g : α → β) (w : ℕ → α) (M n : ℕ) :
    complexity (g ∘ w) M n ≤ complexity w M n := by
  have h : window (g ∘ w) n = (fun u => g ∘ u) ∘ window w n := rfl
  rw [complexity, complexity, h, ← image_image]
  exact card_image_le

theorem factorCount_map (g : α → β) {w : ℕ → α} (hw : (Set.range w).Finite) (n : ℕ) :
    factorCount (g ∘ w) n ≤ factorCount w n := by
  have h : window (g ∘ w) n = (fun u => g ∘ u) ∘ window w n := rfl
  rw [factorCount, factorCount, h, Set.range_comp]
  exact Set.ncard_image_le (finite_windows hw n)

theorem hamming_map (g : α → β) (w v : ℕ → α) (M : ℕ) :
    hamming (g ∘ w) (g ∘ v) M ≤ hamming w v M := by
  unfold hamming
  apply card_le_card
  intro j hj
  obtain ⟨hj,he⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hj, fun he' => he (congrArg g he')⟩

/-- Retraction to the original alphabet. New letters need no height assumption. -/
def project (w : ℕ → α) (x : α) : α := if x ∈ Set.range w then x else w 0

theorem project_mem (w : ℕ → α) (x : α) : project w x ∈ Set.range w := by
  unfold project
  split
  · assumption
  · exact ⟨0,rfl⟩

theorem project_self (w : ℕ → α) (j : ℕ) : project w (w j) = w j :=
  ite_eq_left ⟨j,rfl⟩

theorem projected_changes (w v : ℕ → α) {n t M : ℕ} (h : t ≤ M) :
    changes w (project w ∘ v) n t ⊆
      ((range M).filter fun j => w j ≠ v j).filter (fun j => n ≤ j ∧ j < t) := by
  intro j hj
  obtain ⟨hj,he⟩ := mem_filter.mp hj
  have h1 := mem_Ico.mp hj
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (h1.2.trans_le h), ?_⟩,h1⟩
  intro hh
  exact he (by rw [Function.comp_apply, ← hh, project_self])

variable {J : Type} [Fintype J] {c d : ℝ}

/-- Common prefixes for a tuple. The arguments and alphabets can differ. -/
theorem represented_tuple_of_edits {a : J → ℂ} {w : J → ℕ → ℂ}
    (ha : ∀ j, a j ∈ k) (hne : ∀ j, a j ≠ 0) (habs : ∀ j, ‖a j‖ < 1)
    (hf : ∀ j, (Set.range (w j)).Finite) (hw : ∀ j r, w j r ∈ k)
    (hed : ∃ᶠ M in atTop, ∀ j : J, ∃ v : ℕ → ℂ,
      SimplePrefix v c M ∧ (hamming (w j) v M : ℝ) ≤ d * Real.log M) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ ∀ j, Represented N (series (a j) (w j)) := by
  let P (M : ℕ) := ∀ j : J, ∃ v : ℕ → ℂ,
    SimplePrefix v c M ∧ (hamming (w j) v M : ℝ) ≤ d * Real.log M
  let v (M : ℕ) (j : J) := if h : P M then (h j).choose else w j
  have hv (M) (h : P M) (j) : SimplePrefix (v M j) c M ∧
      (hamming (w j) (v M j) M : ℝ) ≤ d * Real.log M := by
    rw [show v M j = (h j).choose from dite_eq_left h]
    exact (h j).choose_spec
  let E (M : ℕ) := univ.biUnion (fun j => (range M).filter fun r => w j r ≠ v M j r)
  have hsize : ∃ᶠ M in atTop, P M ∧ ((E M).card : ℝ) ≤
      (Fintype.card J : ℝ) * d * Real.log M := by
    apply hed.mono
    intro M h
    refine ⟨h,?_⟩
    have hc : (E M).card ≤ ∑ j, hamming (w j) (v M j) M := card_biUnion_le
    apply (Nat.cast_le.mpr hc : ((E M).card : ℝ) ≤ _).trans
    rw [Nat.cast_sum, mul_assoc]
    simpa using sum_le_sum (s := univ) (fun j _ => (hv M h j).2)
  obtain ⟨N,M,hN,hM,hp,he⟩ := common_scales hsize
  obtain ⟨C,hC⟩ := exists_nat_gt c
  refine ⟨N,hN,?_⟩
  intro j
  let s := (hf j).toFinset
  have hs (x) (hx : x ∈ s) : x ∈ k := by
    obtain ⟨r,rfl⟩ := (hf j).mem_toFinset.mp hx
    exact hw _ _
  let u (i) := project (w j) ∘ v (M i) j
  refine represented_with_changes (v := u) (C := C) hN hM (ha j) (hne j) (habs j) hs
    (fun r => (hf j).mem_toFinset.mpr ⟨r,rfl⟩)
    (fun i r => (hf j).mem_toFinset.mpr (project_mem ..)) ?_ ?_
  · filter_upwards [hN.tendsto_atTop.eventually_ge_atTop 1, hM 1] with i hn hm
    rw [one_mul] at hm
    have hl := (hv (M i) (hp i) j).1 (N i) hn hm
    apply (complexity_map _ _ _ _).trans
    exact_mod_cast hl.trans (mul_le_mul_of_nonneg_right hC.le (Nat.cast_nonneg _))
  · intro r
    obtain ⟨D,hD⟩ := he r
    refine ⟨D, ?_⟩
    filter_upwards [hD,hM r] with i hd hi
    refine (card_le_card ?_).trans hd
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp (projected_changes (w j) (v (M i) j) hi hx)
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,mem_univ _,hx⟩, hx'⟩

theorem represented_of_edits {a : ℂ} {w : ℕ → ℂ}
    (ha : a ∈ k) (hne : a ≠ 0) (habs : ‖a‖ < 1)
    (hf : (Set.range w).Finite) (hw : ∀ r, w r ∈ k)
    (hed : ∃ᶠ M in atTop, ∃ v : ℕ → ℂ, SimplePrefix v c M ∧
      (hamming w v M : ℝ) ≤ d * Real.log M) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ Represented N (series a w) := by
  obtain ⟨N,hN,h⟩ := represented_tuple_of_edits (J := Unit) (a := fun _ => a)
    (w := fun _ => w) (c := c) (d := d) (fun _ => ha) (fun _ => hne) (fun _ => habs)
    (fun _ => hf) (fun _ => hw) (hed.mono fun _ h _ => h)
  exact ⟨N,hN,h ()⟩

end Champernowne.Digits
