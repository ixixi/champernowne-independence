module

public import Champernowne.Transfer.Tag

/-!
# Finite evaluations with homogeneous denominators

Denominators can vary with the required cutoff.  One common homogeneous
denominator suffices for any given finite comparison.
-/

@[expose] public noncomputable section

namespace Champernowne.Transfer

open HahnSeries

variable {K L Γ : Type} [Field K] [Field L] [Algebra K L] [AddCommGroup Γ]
variable {P : UnitFrame K L Γ}

/-- A nonzero homogeneous regular element. -/
def Den (P : UnitFrame K L Γ) (r : ℝ) (x : L) : Prop :=
  x ≠ 0 ∧ Lift P x (single r x)

/-- A finite expansion evaluated after clearing a homogeneous denominator. -/
def Fraction (P : UnitFrame K L Γ) (x : L) (t : HahnSeries ℝ L) : Prop :=
  ∃ r d, Den P r d ∧ Lift P (x * d) (t * single r d)

variable {x y d e : L} {s t : HahnSeries ℝ L} {r q : ℝ}

theorem Den.one : Den P 0 1 := ⟨one_ne_zero, by rw [single_zero_one]; exact Lift.one⟩

theorem Den.mul (h : Den P r d) (k : Den P q e) : Den P (r + q) (d * e) :=
  ⟨mul_ne_zero h.1 k.1, by rw [← single_mul_single]; exact h.2.mul k.2⟩

theorem Lift.fraction (h : Lift P x s) : Fraction P x s :=
  ⟨0, 1, Den.one, by simpa using h⟩

namespace Fraction

theorem zero : Fraction P 0 0 := Lift.zero.fraction

theorem one : Fraction P 1 1 := Lift.one.fraction

theorem mul (h : Fraction P x s) (k : Fraction P y t) : Fraction P (x * y) (s * t) := by
  obtain ⟨r, d, hd, hh⟩ := h
  obtain ⟨q, e, he, hk⟩ := k
  refine ⟨_, _, hd.mul he, ?_⟩
  rw [← single_mul_single, mul_mul_mul_comm x, mul_mul_mul_comm s]
  exact hh.mul hk

theorem add (h : Fraction P x s) (k : Fraction P y t) : Fraction P (x + y) (s + t) := by
  obtain ⟨r, d, hd, hh⟩ := h
  obtain ⟨q, e, he, hk⟩ := k
  refine ⟨_, _, hd.mul he, ?_⟩
  rw [← single_mul_single, add_mul, add_mul]
  convert (hh.mul he.2).add (hk.mul hd.2) using 1 <;> ring

theorem sub (h : Fraction P x s) (k : Fraction P y t) : Fraction P (x - y) (s - t) := by
  obtain ⟨r, d, hd, hh⟩ := h
  obtain ⟨q, e, he, hk⟩ := k
  refine ⟨_, _, hd.mul he, ?_⟩
  rw [← single_mul_single, sub_mul, sub_mul]
  convert (hh.mul he.2).sub (hk.mul hd.2) using 1 <;> ring

theorem sum {I : Type} {f : I → L} {g : I → HahnSeries ℝ L} {u : Finset I}
    (h : ∀ i ∈ u, Fraction P (f i) (g i)) :
    Fraction P (∑ i ∈ u, f i) (∑ i ∈ u, g i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (zero (P := P))
  | @insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem homogeneous_inv (h : Fraction P x (single r x)) :
    Fraction P x⁻¹ (single (-r) x⁻¹) := by
  by_cases hx : x = 0
  · simpa [hx] using (zero (P := P))
  obtain ⟨q, d, hd, hh⟩ := h
  rw [single_mul_single] at hh
  refine ⟨r + q, x * d, ⟨mul_ne_zero hx hd.1, hh⟩, ?_⟩
  rw [single_mul_single, neg_add_cancel_left, inv_mul_cancel_left₀ hx]
  exact hd.2

theorem common {I : Type} {f : I → L} {g : I → HahnSeries ℝ L} (u : Finset I)
    (h : ∀ i ∈ u, Fraction P (f i) (g i)) :
    ∃ r d, Den P r d ∧ ∀ i ∈ u, Lift P (f i * d) (g i * single r d) := by
  classical
  induction u using Finset.induction_on with
  | empty => exact ⟨0, 1, Den.one, by simp⟩
  | @insert a u ha ih =>
    obtain ⟨r, d, hd, hh⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨q, e, he, hk⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨_, _, hd.mul he, ?_⟩
    intro i hi
    rw [← single_mul_single]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [← mul_assoc, ← mul_assoc]
      exact hh.mul he.2
    · rw [mul_comm d, mul_comm (single r d), ← mul_assoc, ← mul_assoc]
      exact (hk i hi).mul hd.2

theorem finite (h : Fraction P x s) : s.support.Finite := by
  obtain ⟨r, d, hd, hh⟩ := h
  apply (hh.finite.image (fun q => q - r)).subset
  intro q hq
  refine ⟨q + r, ?_, add_sub_cancel_right _ _⟩
  rw [mem_support, coeff_mul_single_add]
  exact mul_ne_zero hq hd.1

end Fraction

/-- Weight-zero homogeneous fractions form a field. -/
def scalars (P : UnitFrame K L Γ) : IntermediateField K L where
  carrier := {x | Fraction P x (single 0 x)}
  zero_mem' := by simpa using (Fraction.zero (P := P))
  one_mem' := by simpa using (Fraction.one (P := P))
  add_mem' := by
    intro x y hx hy
    rw [Set.mem_ofPred_eq, single_add]
    exact Fraction.add hx hy
  mul_mem' := by
    intro x y hx hy
    simpa [single_mul_single] using Fraction.mul (P := P) (x := x) (y := y)
      (s := single 0 x) (t := single 0 y) hx hy
  inv_mem' := by
    intro x hx
    simpa using Fraction.homogeneous_inv (P := P) (x := x) (r := 0) hx
  algebraMap_mem' := by
    intro a
    obtain ⟨c, hc⟩ := P.one_as_smul
    have he : (a * c) • P.u 0 = algebraMap K L a := by
      rw [mul_smul, ← hc, Algebra.smul_def, mul_one]
    simpa only [Set.mem_ofPred_eq, map_zero, he] using (Lift.gen (P := P) 0 (a * c)).fraction

theorem mem_scalars : x ∈ scalars P ↔ Fraction P x (single 0 x) := Iff.rfl

theorem single_mul_of_mem_scalars (h : Lift P x (single r x)) (hy : y ∈ scalars P) :
    Fraction P (x * y) (single r (x * y)) := by
  simpa [single_mul_single] using h.fraction.mul (mem_scalars.mp hy)

end Champernowne.Transfer
