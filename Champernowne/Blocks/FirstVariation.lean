module

public import Champernowne.Blocks.Basic

/-!
# First variation at a moving weight

A coefficient ring may contain arbitrary negative weights.  For a polynomial
in the series we subtract the differential at the full tuple.  Below a moving
cutoff the result is regular because products of two differential terms have
twice the moving weight, up to an additive constant.
-/

@[expose] public noncomputable section

namespace Champernowne.Poles

open Filter HahnSeries MvPolynomial

variable {L I : Type} [Field L] [Fintype I]
variable {A : Subring (HahnSeries ℝ L)}
variable (S : I → HahnSeries ℝ L) (w : ℕ → ℝ) (E : ℕ → I → L)
variable (V : ℕ → Subring L)

/-- Differential in the direction of one designated term of each series. -/
def variation (p : MvPolynomial I A) (t : ℕ) : HahnSeries ℝ L :=
  ∑ i, single (w t) (E t i) * aeval S (pderiv i p)

theorem variation_coeff (p : MvPolynomial I A) (g : ℝ) (t : ℕ) :
    (variation S w E p t).coeff (g + w t) =
      ∑ i, E t i * (aeval S (pderiv i p)).coeff g := by
  simp only [variation, HahnSeries.coeff_sum, coeff_single_mul_add]

theorem variation_mul (p q : MvPolynomial I A) (t : ℕ) :
    variation S w E (p * q) t =
      variation S w E p t * aeval S q + aeval S p * variation S w E q t := by
  simp only [variation, pderiv_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

private theorem variation_lower (p : MvPolynomial I A) :
    ∃ m : ℝ, ∀ t z, z < m + w t → (variation S w E p t).coeff z = 0 := by
  obtain ⟨m, hm⟩ := Finite.bddBelow_range (fun i => (aeval S (pderiv i p)).order)
  refine ⟨m, fun t z hz => ?_⟩
  rw [← sub_add_cancel z (w t), variation_coeff]
  refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
  exact coeff_eq_zero_of_lt_order
    ((sub_lt_iff_lt_add.mpr hz).trans_le (hm (Set.mem_range_self i)))

/-- The coefficient at every weight below a fixed translate of the moving
weight is eventually regular, simultaneously for the whole interval. -/
def RegularBelow (X : ℕ → HahnSeries ℝ L) : Prop :=
  ∀ g : ℝ, ∀ᶠ t in atTop, ∀ z ≤ g + w t, (X t).coeff z ∈ V t

private theorem regular_mul (hw : Tendsto w atTop atTop)
    {p q : MvPolynomial I A}
    (hp : RegularBelow w V (fun t => aeval S p - variation S w E p t))
    (hq : RegularBelow w V (fun t => aeval S q - variation S w E q t)) :
    RegularBelow w V (fun t => aeval S (p*q) - variation S w E (p*q) t) := by
  obtain ⟨a, ha⟩ := variation_lower S w E p
  obtain ⟨b, hb⟩ := variation_lower S w E q
  let c := min a (aeval S p).order
  let d := min b (aeval S q).order
  intro g
  filter_upwards [hp (g-d), hq (g-c), hw.eventually (eventually_gt_atTop (g-a-b)),
    hw.eventually (eventually_ge_atTop 0)] with t ht hu hv hw'
  intro z hz
  let x := aeval S p - variation S w E p t
  let y := aeval S q - variation S w E q t
  have lowx : ∀ r ∈ x.support, c ≤ r := by
    intro r hr
    simp only [mem_support, x, HahnSeries.coeff_sub] at hr
    by_contra! h
    exact hr (by rw [coeff_eq_zero_of_lt_order (h.trans_le (min_le_right _ _)),
      ha _ _ (by linarith [h.trans_le (min_le_left a (aeval S p).order)]), sub_zero])
  have lowy : ∀ r ∈ y.support, d ≤ r := by
    intro r hr
    simp only [mem_support, y, HahnSeries.coeff_sub] at hr
    by_contra! h
    exact hr (by rw [coeff_eq_zero_of_lt_order (h.trans_le (min_le_right _ _)),
      hb _ _ (by linarith [h.trans_le (min_le_left b (aeval S q).order)]), sub_zero])
  have hh : aeval S (p * q) - variation S w E (p * q) t =
      x * y - variation S w E p t * variation S w E q t := by
    rw [map_mul, variation_mul]
    dsimp [x, y]
    ring
  have hh' : (variation S w E p t * variation S w E q t).coeff z = 0 := by
    rw [HahnSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro ij hij
    obtain ⟨_, _, h⟩ := Finset.mem_antidiagonal.mp hij
    by_cases h' : ij.1 < a + w t
    · rw [ha _ _ h', zero_mul]
    · rw [hb t ij.2 (by linarith), mul_zero]
  rw [hh, HahnSeries.coeff_sub, hh', sub_zero, HahnSeries.coeff_mul]
  refine (V t).sum_mem (fun ij hij => ?_)
  obtain ⟨h₁, h₂, h⟩ := Finset.mem_antidiagonal.mp hij
  exact (V t).mul_mem (ht ij.1 (by linarith [lowy _ h₂])) (hu ij.2 (by linarith [lowx _ h₁]))

theorem regular_variation (hw : Tendsto w atTop atTop)
    (hA : ∀ a ∈ A, ∀ t z, a.coeff z ∈ V t)
    (hS : ∀ i, RegularBelow w V (fun t => S i - single (w t) (E t i)))
    (p : MvPolynomial I A) :
    RegularBelow w V (fun t => aeval S p - variation S w E p t) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    intro g
    filter_upwards with t
    intro z _
    simp [variation]
    exact hA a a.property t z
  | add p q hp hq =>
    intro g
    filter_upwards [hp g, hq g] with t ht hu
    intro z hz
    have h : variation S w E (p+q) t = variation S w E p t + variation S w E q t := by
      simp only [variation, map_add, mul_add, Finset.sum_add_distrib]
    rw [map_add, h, add_sub_add_comm, HahnSeries.coeff_add]
    exact (V t).add_mem (ht z hz) (hu z hz)
  | mul_X p i hp =>
    apply regular_mul S w E V hw hp
    have h (t : ℕ) : variation S w E (X i : MvPolynomial I A) t =
        single (w t) (E t i) := by
      simp [variation, Pi.single_apply, apply_ite]
    simpa only [aeval_X, h] using hS i

end Champernowne.Poles
