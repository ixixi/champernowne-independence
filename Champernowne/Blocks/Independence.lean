module

public import Champernowne.Blocks.FirstVariation

/-!
# From moving coefficients to algebraic independence
-/

@[expose] public noncomputable section

namespace Champernowne.Poles

open Filter HahnSeries MvPolynomial

section Derivative
variable {I A : Type} [CommRing A]

private theorem derivative_support {p : MvPolynomial I A} {i : I} {s : I →₀ ℕ}
    (hs : s ∈ (pderiv i p).support) : s + Finsupp.single i 1 ∈ p.support := by
  rw [mem_support_iff, coeff_pderiv] at hs
  exact mem_support_iff.mpr (left_ne_zero_of_mul hs)

theorem derivative_vars (p : MvPolynomial I A) (i : I) : (pderiv i p).vars ⊆ p.vars := by
  classical
  intro j hj
  obtain ⟨s, hs, hj'⟩ := (mem_vars_iff_mem_support _).mp hj
  refine (mem_vars_iff_mem_support _).mpr ⟨_, derivative_support hs, ?_⟩
  rw [Finsupp.mem_support_iff] at hj' ⊢
  rw [Finsupp.add_apply]
  omega

theorem derivative_ne_zero [IsDomain A] [CharZero A] {p : MvPolynomial I A} {i : I} (hi : i ∈ p.vars) :
    pderiv i p ≠ 0 := by
  classical
  obtain ⟨s, hs, h⟩ := (mem_vars_iff_mem_support _).mp hi
  rw [Finsupp.mem_support_iff] at h
  intro he
  have hn := congrArg (fun q : MvPolynomial I A => q.coeff (s - Finsupp.single i 1)) he
  rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel h, AddMonoidAlgebra.coeff_zero] at hn
  exact (mul_ne_zero (mem_support_iff.mp hs) (by
    rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))) hn

theorem derivative_degree_lt {p : MvPolynomial I A} {i : I} (hi : i ∈ p.vars) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  have ht : 0 < p.totalDegree := by
    by_contra! h
    have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    rw [he, vars_C] at hi
    exact Finset.notMem_empty _ hi
  unfold totalDegree
  apply (Finset.sup_lt_iff ht).mpr
  intro s hs
  have h := le_totalDegree (derivative_support hs)
  rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp)] at h
  exact h

end Derivative

variable {L I : Type} [Field L] [Fintype I]
variable (A : Subring (HahnSeries ℝ L)) (W : Subring L) (S : I → HahnSeries ℝ L)

/-- For each finite set of active variables, one of them can be detected
by looking at a single moving weight modulo a varying ring of regular values. -/
def Detects : Prop :=
  ∀ J : Finset I, J.Nonempty →
    ∃ (i : I) (_ : i ∈ J) (w : ℕ → ℝ) (E : ℕ → I → L) (V : ℕ → Subring L),
      Tendsto w atTop atTop ∧
      (∀ a ∈ A, ∀ t z, a.coeff z ∈ V t) ∧
      (∀ j ∈ J, RegularBelow w V (fun t => S j - single (w t) (E t j))) ∧
      (∀ j ∉ J, ∀ t, E t j = 0) ∧
      ∀ d : I → L, (∀ j, d j ∈ W) → d i ≠ 0 → (∀ j ∉ J, d j = 0) →
        ∃ᶠ t in atTop, (∑ j, E t j * d j) ∉ V t

omit [Fintype I] in
theorem aeval_mem (hA : ∀ a ∈ A, ∀ z, a.coeff z ∈ W)
    (hS : ∀ i z, (S i).coeff z ∈ W)
    (p : MvPolynomial I A) (z : ℝ) : (aeval S p).coeff z ∈ W := by
  induction p using MvPolynomial.induction_on generalizing z with
  | C a =>
    rw [aeval_C]
    exact hA a a.property _
  | add p q hp hq =>
    rw [map_add, HahnSeries.coeff_add]
    exact W.add_mem (hp z) (hq z)
  | mul_X p i hp =>
    rw [map_mul, aeval_X, HahnSeries.coeff_mul]
    exact W.sum_mem (fun ij _ => W.mul_mem (hp _) (hS i _))

theorem independent [CharZero L] (hA : ∀ a ∈ A, ∀ z, a.coeff z ∈ W)
    (hS : ∀ i z, (S i).coeff z ∈ W) (h : Detects A W S) :
    AlgebraicIndependent A S := by
  classical
  let : CharZero (HahnSeries ℝ L) := ⟨fun m n h => Nat.cast_injective (R := L) <|
    HahnSeries.C_injective (Γ := ℝ) (by rw [map_natCast, map_natCast]; exact h)⟩
  rw [algebraicIndependent_iff]
  intro p
  induction p using WellFounded.induction (measure (MvPolynomial.totalDegree (R := A) (σ := I))).wf with
  | h p ih =>
    intro hp
    by_cases hv : p.vars = ∅
    · have e := vars_eq_empty_iff_eq_C.mp hv
      rw [e, aeval_C] at hp
      have hz : p.coeff 0 = 0 := Subtype.ext hp
      rw [e, hz, map_zero]
    obtain ⟨i, hi, w, E, V, hw, hAV, hSV, he, hd⟩ := h p.vars (Finset.nonempty_iff_ne_empty.mpr hv)
    let S' (j : I) := if j ∈ p.vars then S j else 0
    have hcong (q : MvPolynomial I A) (hq : q.vars ⊆ p.vars) :
        aeval S' q = aeval S q :=
      eval₂Hom_congr' rfl (fun j hj _ => ite_eq_left (hq hj)) rfl
    have hne : aeval S (pderiv i p) ≠ 0 := fun h₀ =>
      derivative_ne_zero hi (ih _ (derivative_degree_lt hi) h₀)
    obtain ⟨g, hg⟩ : ∃ g, (aeval S (pderiv i p)).coeff g ≠ 0 := by
      by_contra! hh
      apply hne
      ext z
      exact hh z
    let d (j : I) := (aeval S (pderiv j p)).coeff g
    have hbad := hd d (fun j => aeval_mem A W S hA hS _ _) hg (by
      intro j hj
      simp [d, pderiv_eq_zero_of_notMem_vars hj])
    have hS' : ∀ j, RegularBelow w V (fun t => S' j - single (w t) (E t j)) := by
      intro j
      by_cases hj : j ∈ p.vars
      · simpa [S', hj] using hSV j hj
      · intro u
        filter_upwards with t z _
        simp [S', hj, he j hj]
    obtain ⟨t, ht, hreg⟩ := (hbad.and_eventually
      (regular_variation S' w E V hw hAV hS' p g)).exists
    specialize hreg (g+w t) le_rfl
    dsimp only at hreg
    rw [hcong p (Finset.Subset.refl _), hp, zero_sub, HahnSeries.coeff_neg,
      variation_coeff] at hreg
    exfalso
    apply ht
    simpa only [hcong _ (derivative_vars p _), neg_mem_iff, d] using hreg

end Champernowne.Poles
