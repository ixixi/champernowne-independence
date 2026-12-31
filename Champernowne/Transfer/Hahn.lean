module

public import Mathlib.RingTheory.HahnSeries.Multiplication
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Stabilization of finite tagged sums

Only agreement of the coefficients below a real cutoff is used.  Constructing
the limiting series this way does not require summing the series of numerical
values, or even giving its coefficient field a topology.
-/

@[expose] public noncomputable section

namespace Champernowne.Transfer

open HahnSeries

variable {L : Type} [Field L]

/-- Agreement at all weights strictly below the indicated cutoff. -/
def Agree (a : ℝ) (x y : HahnSeries ℝ L) : Prop :=
  ∀ r < a, x.coeff r = y.coeff r

namespace Agree

variable {a b : ℝ} {x y z w : HahnSeries ℝ L}

theorem refl (a : ℝ) (x : HahnSeries ℝ L) : Agree a x x := fun _ _ => rfl

theorem symm (h : Agree a x y) : Agree a y x := fun r hr => (h r hr).symm

theorem trans (h : Agree a x y) (k : Agree a y z) : Agree a x z :=
  fun r hr => (h r hr).trans (k r hr)

theorem mono (h : Agree a x y) (hle : b ≤ a) : Agree b x y :=
  fun r hr => h r (hr.trans_le hle)

theorem add (h : Agree a x y) (k : Agree a z w) : Agree a (x + z) (y + w) := by
  intro r hr
  simp [h r hr, k r hr]

theorem sub (h : Agree a x y) (k : Agree a z w) : Agree a (x - z) (y - w) := by
  intro r hr
  simp [h r hr, k r hr]

theorem sub_zero_iff : Agree a (x - y) 0 ↔ Agree a x y := by
  simp [Agree, sub_eq_zero]

theorem order_iff : Agree a x 0 ↔ (a : WithTop ℝ) ≤ x.orderTop := by
  simp [Agree, le_orderTop_iff_forall]

theorem mul_zero (h : Agree a x 0) (k : Agree b y 0) : Agree (a + b) (x * y) 0 := by
  rw [order_iff, orderTop_mul, WithTop.coe_add]
  exact add_le_add (order_iff.mp h) (order_iff.mp k)

theorem mul_right (h : Agree a x y) (k : Agree b z 0) :
    Agree (a + b) (x * z) (y * z) := by
  rw [← sub_zero_iff, ← sub_mul]
  exact (sub_zero_iff.mpr h).mul_zero k

theorem mul_left (h : Agree a x y) (k : Agree b z 0) :
    Agree (a + b) (z * x) (z * y) := by
  rw [mul_comm z, mul_comm z]
  exact h.mul_right k

theorem bound (x : HahnSeries ℝ L) : ∃ b, Agree b x 0 := by
  refine ⟨x.order, order_iff.mpr ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  exact (order_eq_orderTop_of_ne_zero hx).le

theorem eq_of_all (h : ∀ a, Agree a x y) : x = y := by
  ext r
  exact h (r + 1) r (by linarith)

end Agree

/-- A family of compatible finite expansions determines one series.  Every
descending chain of weights lies below a single cutoff, so well-ordering
follows already from well-ordering at each finite stage. -/
theorem stabilize (x : ℝ → HahnSeries ℝ L)
    (h : ∀ a b, Agree (min a b) (x a) (x b)) :
    ∃ y, ∀ a, Agree a y (x a) := by
  let c : ℝ → L := fun r => (x (r + 1)).coeff r
  have hc : ∀ a r, r < a → c r = (x a).coeff r :=
    fun a r hr => h (r + 1) a r (lt_min (by linarith) hr)
  have hwell : (Function.support c).IsPWO := by
    rw [Set.isPWO_iff_isWF, Set.isWF_iff_no_descending_seq]
    intro f hf hcf
    have hw := (x (f 0 + 1)).isPWO_support.isWF
    apply Set.isWF_iff_no_descending_seq.mp hw f hf
    intro n
    change (x (f 0 + 1)).coeff (f n) ≠ 0
    rw [← hc _ _ ((hf.antitone (Nat.zero_le n)).trans_lt (by linarith))]
    exact hcf n
  exact ⟨⟨c, hwell⟩, hc⟩

/-- The pole argument only requires regularity of the individual coefficients.
The finite-below condition for our limits is obtained separately. -/
def regular (R : Subring L) : Subring (HahnSeries ℝ L) where
  carrier := {x | ∀ r, x.coeff r ∈ R}
  zero_mem' := by simp
  one_mem' := by
    intro r
    by_cases hr : r = 0 <;> simp [hr]
  add_mem' := by
    intro x y hx hy r
    exact R.add_mem (hx r) (hy r)
  neg_mem' := by
    intro x hx r
    exact R.neg_mem (hx r)
  mul_mem' := by
    intro x y hx hy r
    rw [coeff_mul]
    exact R.sum_mem fun i _ => R.mul_mem (hx _) (hy _)

theorem mem_regular {R : Subring L} {x : HahnSeries ℝ L} :
    x ∈ regular R ↔ ∀ r, x.coeff r ∈ R := Iff.rfl

theorem finite_below {x : HahnSeries ℝ L}
    (h : ∀ a, ∃ y, y.support.Finite ∧ Agree a x y) (a : ℝ) :
    {r | x.coeff r ≠ 0 ∧ r < a}.Finite := by
  obtain ⟨y, hy, he⟩ := h a
  apply hy.subset
  rintro r ⟨hr, ha⟩
  change y.coeff r ≠ 0
  rwa [← he r ha]

end Champernowne.Transfer
