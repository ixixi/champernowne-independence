module

public import Champernowne.Transfer.Hahn
public import Champernowne.Support.Frame

/-!
# Finite regular expansions and homogeneous denominators

The coefficient of a weight is the sum of all degrees of that weight.
No ordering or independence of the weights themselves is required.
-/

@[expose] public noncomputable section

namespace Champernowne.Transfer

open HahnSeries

variable {K L Γ : Type} [Field K] [Field L] [Algebra K L] [AddCommGroup Γ]
variable (P : UnitFrame K L Γ)

abbrev evaluate := Finsupp.linearCombination K P.u

def tag : (Γ →₀ K) →ₗ[K] HahnSeries ℝ L :=
  Finsupp.linearCombination K (fun g => single (P.w g) (P.u g))

@[simp]
theorem tag_single (g : Γ) (a : K) :
    tag P (Finsupp.single g a) = single (P.w g) (a • P.u g) := by
  rw [tag, Finsupp.linearCombination_single]
  ext r
  by_cases hr : r = P.w g <;> simp [hr]

theorem tag_finite (c : Γ →₀ K) : (tag P c).support.Finite := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    rw [map_add]
    exact (hc.union hd).subset (support_add_subset _ _)
  | single g a =>
    rw [tag_single]
    exact (Set.finite_singleton _).subset support_single_subset

theorem tag_coeff (c : Γ →₀ K) (r : ℝ) :
    (tag P c).coeff r = evaluate P (c.filter (fun g => P.w g = r)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp [Finsupp.filter_zero]
  | add c d hc hd =>
    rw [map_add, coeff_add, hc, hd, ← map_add]
    congr 1
    ext g
    by_cases h : P.w g = r <;> simp [h]
  | single g a =>
    rw [tag_single, coeff_single]
    by_cases h : P.w g = r
    · rw [ite_eq_left h.symm, Finsupp.filter_single_of_pos (fun g => P.w g = r) h, evaluate,
        Finsupp.linearCombination_single]
    · rw [ite_eq_right (Ne.symm h), Finsupp.filter_single_of_neg (fun g => P.w g = r) h, map_zero]

theorem tag_coeff_eq_zero_iff (c : Γ →₀ K) (r : ℝ) :
    (tag P c).coeff r = 0 ↔ ∀ g, P.w g = r → c g = 0 := by
  rw [tag_coeff, show evaluate P (c.filter fun g => P.w g = r) = 0 ↔
      c.filter (fun g => P.w g = r) = 0 from map_eq_zero_iff _ P.li]
  constructor
  · intro h g hg
    simpa [Finsupp.filter_apply, hg] using DFunLike.congr_fun h g
  · intro h
    ext g
    by_cases hg : P.w g = r <;> simp [hg, h]

theorem tag_agree_zero (c : Γ →₀ K) (b : ℝ) :
    Agree b (tag P c) 0 ↔ ∀ g, P.w g < b → c g = 0 := by
  constructor
  · intro h g hg
    exact (tag_coeff_eq_zero_iff P c (P.w g)).mp (h _ hg) g rfl
  · intro h r hr
    exact (tag_coeff_eq_zero_iff P c r).mpr fun g hg => h g (hg.trans_lt hr)

theorem eval_mem (c : Γ →₀ K) : evaluate P c ∈ P.R₀ := by
  change evaluate P c ∈ P.R₀.toSubmodule
  rw [P.span_eq, ← Finsupp.range_linearCombination]
  exact ⟨c, rfl⟩

theorem tag_regular (c : Γ →₀ K) : tag P c ∈ regular P.R₀.toSubring := by
  apply mem_regular.mpr
  intro r
  rw [tag_coeff]
  exact eval_mem _ _

/-- Graph of the finite expansion map. -/
def Lift (x : L) (t : HahnSeries ℝ L) : Prop :=
  ∃ c : Γ →₀ K, evaluate P c = x ∧ tag P c = t

variable {P} {x y d e : L} {s t : HahnSeries ℝ L} {r q : ℝ}

namespace Lift

theorem exists_iff : (∃ t, Lift P x t) ↔ x ∈ P.R₀ := by
  constructor
  · rintro ⟨_, c, rfl, rfl⟩
    exact eval_mem _ _
  · intro hx
    change x ∈ P.R₀.toSubmodule at hx
    rw [P.span_eq, ← Finsupp.range_linearCombination] at hx
    obtain ⟨c, rfl⟩ := hx
    exact ⟨_, c, rfl, rfl⟩

theorem unique (h : Lift P x s) (k : Lift P x t) : s = t := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨d, hd, rfl⟩ := k
  exact congrArg _ (P.li (hc.trans hd.symm))

theorem injective (h : Lift P x s) (k : Lift P y s) : x = y := by
  obtain ⟨c, rfl, hc⟩ := h
  obtain ⟨d, rfl, hd⟩ := k
  have hz : tag P (c - d) = 0 := by rw [map_sub, hc, hd, sub_self]
  have hcd : c - d = 0 := by
    ext g
    exact (tag_coeff_eq_zero_iff P _ _).mp (by rw [hz, coeff_zero]) g rfl
  rw [sub_eq_zero.mp hcd]

theorem gen (g : Γ) (a : K) : Lift P (a • P.u g) (single (P.w g) (a • P.u g)) :=
  ⟨Finsupp.single g a, Finsupp.linearCombination_single _ _ _, tag_single P g a⟩

theorem unit (g : Γ) : Lift P (P.u g) (single (P.w g) (P.u g)) := by
  simpa using gen (P := P) g (1 : K)

theorem one : Lift P 1 1 := by
  obtain ⟨c, hc⟩ := P.one_as_smul
  simpa only [map_zero, ← hc, single_zero_one] using gen (P := P) 0 c

theorem zero : Lift P 0 0 := ⟨0, map_zero _, map_zero _⟩

theorem add (h : Lift P x s) (k : Lift P y t) : Lift P (x + y) (s + t) := by
  obtain ⟨c, rfl, rfl⟩ := h
  obtain ⟨d, rfl, rfl⟩ := k
  exact ⟨c + d, map_add _ _ _, map_add _ _ _⟩

theorem sub (h : Lift P x s) (k : Lift P y t) : Lift P (x - y) (s - t) := by
  obtain ⟨c, rfl, rfl⟩ := h
  obtain ⟨d, rfl, rfl⟩ := k
  exact ⟨c - d, map_sub _ _ _, map_sub _ _ _⟩

theorem mul (h : Lift P x s) (k : Lift P y t) : Lift P (x * y) (s * t) := by
  obtain ⟨c, rfl, rfl⟩ := h
  obtain ⟨d, rfl, rfl⟩ := k
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero, zero_mul]; exact zero
  | add a b ha hb => simpa only [map_add, add_mul] using ha.add hb
  | single g a =>
    induction d using Finsupp.induction_linear with
    | zero => simp only [map_zero, mul_zero]; exact zero
    | add a b ha hb => simpa only [map_add, mul_add] using ha.add hb
    | single h b =>
      obtain ⟨e, _, he⟩ := P.mul g h
      rw [tag_single, tag_single, single_mul_single, evaluate, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, ← map_add, smul_mul_assoc, mul_smul_comm, he,
        smul_smul, smul_smul]
      exact gen _ _

theorem finite (h : Lift P x s) : s.support.Finite := by
  obtain ⟨c, rfl, rfl⟩ := h
  exact tag_finite P c

theorem regular (h : Lift P x s) : s ∈ regular P.R₀.toSubring := by
  obtain ⟨c, rfl, rfl⟩ := h
  exact tag_regular P c

end Lift

end Champernowne.Transfer
