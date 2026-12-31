module

public import Champernowne.Support.Germ
public import OrbitProof.Estimates.Marked
public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Escape
import OAI.NumberTheory.Transcendence.Arith.Place.Padic
import OrbitProof.Input.Periods

/-! # A projective obstruction for sums of units

Assume the coordinates and their sum are units outside the marked places.
Replacing one maximal coordinate at every place by the sum gives a
normalized product at most exp (−(m+1) h). This uses rational forms at
the finite places, independently of the coefficient field in Section 2.
-/

@[expose] public noncomputable section
namespace Champernowne.Support

open Filter NumberField OrbitProof Real Finset
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.CurvePeriods
open scoped Classical

variable {K J : Type} [Field K] [NumberField K] [Fintype J]
variable {S : Marks K}

def IsMarkedUnit (S : Marks K) (x : K) : Prop := x ≠ 0 ∧ ∀ v ∉ S, v.abv x = 1

def sumValues (p : S → J) (v : S) (x : J → K) (i : J) :=
  if i = p v then v.val.abv (∑ j, x j) else v.val.abv (x i)

def sumMatrix (R : Type) [Field R] (p : J) : Matrix J J R :=
  (1 : Matrix J J R).updateRow p (fun _ => 1)

theorem sumMatrix_det (R : Type) [Field R] (p : J) : (sumMatrix R p).det = 1 := by
  have h := Matrix.det_updateRow_sum (1 : Matrix J J R) p (fun _ => 1)
  have e : ∑ i : J, (1 : R) • (1 : Matrix J J R) i = fun _ => (1 : R) := by
    funext j
    rw [Finset.sum_apply]
    simp [Matrix.one_apply]
  rw [e, Matrix.det_one, one_smul] at h
  exact h

omit [Fintype J] in
theorem sumMatrix_apply (R : Type) [Field R] (p i j : J) :
    sumMatrix R p i j = if i = p then 1 else if i = j then 1 else 0 := by
  by_cases h : i = p <;> simp [sumMatrix, h, Matrix.one_apply]

theorem sumMatrix_mulVec (R : Type) [Field R] (p i : J) (x : J → R) :
    (sumMatrix R p).mulVec x i = if i = p then ∑ j, x j else x i := by
  by_cases h : i = p <;>
    simp [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, sumMatrix_apply, h]

attribute [local instance] Arith.primes_fact

theorem sumConclusion (hd : 2 ≤ Fintype.card J) (p : S → J) :
    ProductConclusion S (sumValues p) := by
  let τ : ∀ v : S.finite, K →+* closureAt (S.fin v).val.base :=
    fun v => PPlace.embedding (K := K) (p := v.val.resPrime.val) ⟨v.val, rfl⟩
  have hτ (v : S.finite) (x : K) : ‖τ v x‖ = (S.fin v).val.abv x :=
    PPlace.norm_embedding (K := K) (p := v.val.resPrime.val) ⟨v.val, rfl⟩ x
  let σ : ∀ v : S, K →+* closureAt v.val.base := S.elim InfinitePlace.embedding τ
  have hσ : ∀ v x, ‖σ v x‖ = v.val.abv x := S.elim InfinitePlace.norm_embedding_eq hτ
  let A := fun v : S => sumMatrix (closureAt v.val.base) (p v)
  have ha : ∀ v : S, LinearIndependent (closureAt v.val.base) (A v).row :=
    fun v => Matrix.linearIndependent_rows_of_det_ne_zero (A := A v) (by
      unfold A
      rw [sumMatrix_det]
      exact one_ne_zero)
  have hA (v : S) (i j : J) :
      A v i j ∈ coeffFieldAt (Curves.periodField.restrictScalars ℚ) v.val.base := by
    unfold A
    rw [sumMatrix_apply]
    split_ifs <;> simp
  have he : sumValues p =
      (fun v x i => ‖(A v).mulVec (fun j => σ v (x j)) i‖) := by
    funext v x i
    unfold A sumValues
    rw [sumMatrix_mulVec, ← map_sum, apply_ite (‖·‖), hσ, hσ]
  rw [he]
  exact curvePeriodProjective K S J hd σ hσ A ha hA

theorem sum_raw_eq {x : J → K} (p : S → J)
    (hp : ∀ v : S, v.val.abv (x (p v)) = supNormAt v.val x)
    (hx : ∀ i, IsMarkedUnit S (x i)) (hs : IsMarkedUnit S (∑ i, x i)) :
    rawProduct (sumValues p) x *
      exp (∑ v : S, v.val.weight * log (supNormAt v.val x)) = 1 := by
  let y := ∑ j, x j
  let a (v : S) (t : K) := v.val.abv t ^ v.val.weight
  have he (v : S) : (∏ j, sumValues p v x j ^ v.val.weight) *
      exp (v.val.weight * log (supNormAt v.val x)) = (∏ j, a v (x j)) * a v y := by
    rw [← hp, mul_comm (v.val.weight), ← Real.rpow_def_of_pos (v.val.abv.pos (hx _).1)]
    rw [← prod_erase_mul _ _ (mem_univ (p v)), ← prod_erase_mul _ (fun j => a v (x j)) (mem_univ (p v))]
    have h : (∏ j ∈ univ.erase (p v), sumValues p v x j ^ v.val.weight) =
        ∏ j ∈ univ.erase (p v), a v (x j) :=
      prod_congr rfl fun j hj => by simp [sumValues, (mem_erase.mp hj).1, a]
    rw [h, mul_right_comm]
    simp [sumValues, a, y]
  rw [rawProduct, exp_sum, ← Finset.prod_mul_distrib]
  simp_rw [he]
  rw [prod_mul_distrib, Finset.prod_comm]
  change (∏ j, marked S (x j)) * marked S y = 1
  rw [marked_eq_one S hs.1 hs.2, mul_one]
  exact prod_eq_one fun j _ => marked_eq_one S (hx j).1 (hx j).2

theorem sum_normalized_lt {x : J → K} (p : S → J)
    (hp : ∀ v : S, v.val.abv (x (p v)) = supNormAt v.val x)
    (hx : ∀ i, IsMarkedUnit S (x i)) (hs : IsMarkedUnit S (∑ i, x i))
    (hpos : 0 < projHt x) (hne : x ≠ 0) :
    normalizedProduct (sumValues p) x < exp (-(Fintype.card J + (1:ℝ)/2) * projHt x) := by
  have hi : IntegralOutside S x := fun v hv i => ((hx i).2 v hv).le
  have hm : ∀ v i, 0 ≤ sumValues p v x i := by
    intro v i
    unfold sumValues
    split <;> exact AbsoluteValue.nonneg _ _
  have hr := sum_raw_eq p hp hx hs
  rw [normalizedProduct_eq hne hm, div_lt_iff₀ (exp_pos _), ← exp_add,
    ← mul_lt_mul_iff_left₀ (exp_pos (∑ v : S, v.val.weight * log (supNormAt v.val x))),
    hr, ← exp_add, one_lt_exp_iff]
  have h := hi.height_le
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (Fintype.card J) : (0:ℝ) ≤ _)]

theorem no_unit_sum {F : Ultrafilter ℕ} {x : ℕ → J → K}
    (hd : 2 ≤ Fintype.card J) (h : Escapes K x (F : Filter ℕ))
    (hx : ∀ᶠ n in (F : Filter ℕ), ∀ i, IsMarkedUnit S (x n i))
    (hs : ∀ᶠ n in (F : Filter ℕ), IsMarkedUnit S (∑ i, x n i)) : False := by
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have he : ∀ᶠ n in (F : Filter ℕ), ∃ p : S → J,
      ∀ v : S, v.val.abv (x n (p v)) = supNormAt v.val (x n) := by
    refine Eventually.of_forall fun n => ?_
    have hp (v : S) : ∃ i, v.val.abv (x n i) = supNormAt v.val (x n) := exists_eq_ciSup_of_finite
    choose p h using hp
    exact ⟨p,h⟩
  obtain ⟨p, hp⟩ := frequently_exists.mp he.frequently
  obtain ⟨U, hu, hc⟩ := sumConclusion hd p (1/2) (by norm_num)
  have hpos := (h.tendsto_projHt hd).eventually (eventually_gt_atTop 0)
  obtain ⟨n, hn, h₁, h₂, h₃, h₄, h₅⟩ := (hp.and_eventually
    (hx.and (hs.and (hpos.and (h.eventually_ne.and (h.avoids U hu)))))).exists
  obtain ⟨W, hw, hw'⟩ := hc (x n) h₄ (sum_normalized_lt p hn h₁ h₂ h₃ h₄)
  exact h₅ W hw hw'

end Champernowne.Support
