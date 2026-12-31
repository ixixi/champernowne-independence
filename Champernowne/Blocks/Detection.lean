module

public import Champernowne.Blocks.Regularity
public import Champernowne.Blocks.Pairing

/-!
# Detection at the first pole

The selected direction at a given base consists of all the jumps at a single
index. Their common unit can be cancelled before taking principal terms.
-/

@[expose] public noncomputable section
namespace Champernowne.Blocks

open Filter Poles HahnSeries

variable {F : Ultrafilter ℕ} {M : ℕ → ℕ} (K : NumField) [NumberField K]
variable (hM : Tendsto M (F : Filter ℕ) atTop)
variable {ι : Base → Type} (σ : (b : Base) → ι b → Mask)
local notation "L" => SeqField F K

def selected (F : Ultrafilter ℕ) (M : ℕ → ℕ) (b : Base) (t : ℕ) (a : Label ι) :
    SeqField F K :=
  if a.fst = b then jump F K M σ a t else 0

theorem regular_other_terms (b : Base) (D : LocalRings K hM b)
    (a : Label ι) (ha : a.fst ≤ b) :
    RegularBelow (wt hM b) D.V (fun t => series K hM σ a -
      single (wt hM b t) (U F K M b t * selected K σ F M b t a)) := by
  intro g
  filter_upwards [first_collision hM K b a.fst ha g] with t h
  intro z hz
  rw [coeff_sub, series, coeff_single]
  by_cases he : a.fst = b ∧ z = wt hM b t
  · obtain ⟨hb, rfl⟩ := he
    rw [selected, ite_eq_left hb, ite_eq_left rfl]
    subst b
    rw [formalSeries_coeff, sub_self]
    exact zero_mem _
  have hs : (if z = wt hM b t then U F K M b t * selected K σ F M b t a else 0) = 0 := by
    split
    · rename_i h'
      simp [selected, show a.fst ≠ b from fun he' => he ⟨he',h'⟩]
    · rfl
  rw [hs, sub_zero]
  by_cases hw : z ∈ Set.range (wt hM a.fst)
  · obtain ⟨s,rfl⟩ := hw
    obtain ⟨h₁,h₂⟩ := h s hz
    rw [formalSeries_coeff]
    apply (D.V t).mul_mem (D.regular _ _ (U_mem K hM _ _))
    apply jump_mem a.fst _ _ _ (D.regular _ _ (base_inv_mem K hM _))
      (D.regular _ _ (Z_mem K hM _ _)) (D.inverse _ _ _ h₁)
    rw [z_succ]
    apply D.inverse
    intro hh
    obtain ⟨hb, rfl⟩ := h₂ hh
    exact he ⟨hb, by rw [hb]⟩
  · rw [formalSeries_zero _ _ _ hw]
    exact zero_mem _

theorem parameter_mem (b : Base) (D : LocalRings K hM b) (t : ℕ) :
    parameter K F M b t ∈ D.V t :=
  (D.V t).sub_mem (D.regular _ _ (Z_mem K hM _ _)) (one_mem _)

theorem selected_principal (b : Base) (D : LocalRings K hM b)
    (r t : ℕ) (a : Label ι) (ha : a.fst = b → blockDegree a ≤ r) :
    Congr (D.V t) (parameter K F M b t)
      (parameter K F M b t ^ (r+1) * selected K σ F M b t a)
      (leading F M σ b r t a) := by
  by_cases h : a.fst = b
  · subst b
    rw [selected, ite_eq_left rfl]
    have hinv : (((a.fst.val : L)^t * Z F K M a.fst - 1)⁻¹) ∈ D.V t :=
      D.inverse _ _ _ (fun e => Nat.ne_of_lt (Nat.lt_succ_self t)
        (Z_at_injective K F M a.fst e))
    have h₀ := jump_principal a.fst (blockDegree a) (bit F M σ a t) (bit F M σ a (t+1))
      (D.regular _ _ (base_inv_mem K hM _)) (D.regular _ _ (Z_mem K hM _ _)) hinv
      (by rw [z_succ]; exact sub_ne_zero.mpr (Z_at_ne_one K hM _ _)) (bit_degree F M σ a _)
    rw [z_succ] at h₀
    rcases (ha rfl).eq_or_lt with he|he
    · subst r
      simpa only [leading, and_self, ite_true, parameter, jump] using h₀
    · have hl : (if bit F M σ a (t+1) then (-1:L) else (blockDegree a).factorial) ∈ D.V t := by
        split
        · exact (D.V t).neg_mem (one_mem _)
        · exact natCast_mem _ _
      simpa only [leading, he.ne, and_false, ite_false, parameter, jump] using
        h₀.high (parameter_mem K hM a.fst D t) hl he
  · refine ⟨0, zero_mem _, ?_⟩
    simp [selected, leading, h]

end Champernowne.Blocks
