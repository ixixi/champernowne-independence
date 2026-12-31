module

public import Champernowne.Support.Frame

/-! # Simultaneous replacement of coordinate forms -/

@[expose] public noncomputable section
namespace Champernowne.Support

open Finset
open scoped Classical

variable {D J : Type} [DecidableEq J]

def replaceRows (p : D ↪ J) (M : D → J → ℂ) : Matrix J J ℂ :=
  Matrix.of fun i j => if h : ∃ a, p a = i then M h.choose j else (1 : Matrix J J ℂ) i j

theorem replaceRows_apply (p : D ↪ J) (M : D → J → ℂ) (a : D) (j : J) :
    replaceRows p M (p a) j = M a j := by
  have h : ∃ b, p b = p a := ⟨a,rfl⟩
  simp only [replaceRows, Matrix.of_apply, dite_eq_left h, p.injective h.choose_spec]

theorem replaceRows_other (p : D ↪ J) (M : D → J → ℂ) {i : J} (h : i ∉ Set.range p) (j : J) :
    replaceRows p M i j = (1 : Matrix J J ℂ) i j := dite_eq_right h

theorem replaceRows_mem {Ω : CoeffField} (p : D ↪ J) (M : D → J → ℂ)
    (h : ∀ i j, M i j ∈ Ω) (i j : J) : replaceRows p M i j ∈ Ω := by
  by_cases hi : i ∈ Set.range p
  · obtain ⟨a, rfl⟩ := hi
    rw [replaceRows_apply]
    exact h a j
  · rw [replaceRows_other p M hi, Matrix.one_apply]
    split <;> simp

variable [Fintype J]

theorem replaceRows_other_mulVec (p : D ↪ J) (M : D → J → ℂ) {i : J}
    (h : i ∉ Set.range p) (x : J → ℂ) : (replaceRows p M).mulVec x i = x i := by
  change (replaceRows p M i) ⬝ᵥ x = _
  rw [funext (replaceRows_other p M h)]
  exact congrFun (Matrix.one_mulVec x) i

theorem replaceRows_li [Fintype D] [LinearOrder D] (p : D ↪ J) (M : D → J → ℂ)
    (hdiag : ∀ a, M a (p a) ≠ 0) (htri : ∀ a b, b < a → M a (p b) = 0) :
    LinearIndependent ℂ (replaceRows p M).row := by
  apply Matrix.linearIndependent_rows_of_det_ne_zero (A := replaceRows p M)
  intro he
  obtain ⟨x, hx, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  have hz (i : J) (hi : i ∉ Set.range p) : x i = 0 := by
    rw [← replaceRows_other_mulVec p M hi x, hmul, Pi.zero_apply]
  let s := univ.filter fun a => x (p a) ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    have hr : i ∈ Set.range p := by_contra fun h => hi (hz i h)
    obtain ⟨a,rfl⟩ := hr
    exact ⟨a, mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let a := s.max' hs
  have ha : x (p a) ≠ 0 := (mem_filter.mp (s.max'_mem hs)).2
  have hh := congrFun hmul (p a)
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, replaceRows_apply, Pi.zero_apply] at hh
  rw [sum_eq_single_of_mem (p a) (mem_univ _)] at hh
  · exact mul_ne_zero (hdiag a) ha hh
  · intro i _ hi
    by_cases hi' : i ∈ Set.range p
    · obtain ⟨b,rfl⟩ := hi'
      by_cases hb : x (p b) = 0
      · rw [hb,mul_zero]
      have hba : b ≤ a := le_max' s b (mem_filter.mpr ⟨mem_univ _,hb⟩)
      rw [htri a b (lt_of_le_of_ne hba (fun he => hi (congrArg p he))), zero_mul]
    · rw [hz i hi',mul_zero]

end Champernowne.Support
