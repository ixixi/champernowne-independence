module

public import Champernowne.Digits.Encoding
public import Champernowne.Core.Scale

/-! # Uniform tails and sparse changes to the coefficients -/

@[expose] public noncomputable section
namespace Champernowne.Digits
open Finset Filter OrbitProof NumberField
open scoped Classical

variable {K : NumField} [NumberField K] {a : ℂ} {w v : ℕ → ℂ} {N : ℕ → ℕ}

theorem tail_bound (ha : ‖a‖ < 1) (hw : (Set.range w).Finite) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℕ, ‖series a w - segment a w 0 t‖ ≤ C * ‖a‖^t := by
  obtain ⟨B,hB⟩ := (hw.image norm).bddAbove
  have hb (i : ℕ) : ‖w i‖ ≤ B := hB ⟨_, ⟨i,rfl⟩, rfl⟩
  have hg : Summable (fun j : ℕ => B * ‖a‖^j) :=
    (summable_geometric_of_lt_one (norm_nonneg _) ha).mul_left _
  have he (j : ℕ) : ‖w j * a^j‖ ≤ B * ‖a‖^j := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hb _) (by positivity)
  have hs : Summable (fun j : ℕ => w j * a^j) := Summable.of_norm_bounded hg he
  refine ⟨max 1 (∑' j : ℕ, B * ‖a‖^j), le_max_left .., ?_⟩
  intro t
  rw [series, ← hs.sum_add_tsum_nat_add t, segment]
  simp only [Nat.zero_add, add_sub_cancel_left]
  have ht := (summable_nat_add_iff (f := fun j : ℕ => B * ‖a‖^j) t).mpr hg
  have hs' := (summable_nat_add_iff (f := fun j : ℕ => w j * a^j) t).mpr hs
  refine (norm_tsum_le_tsum_norm hs'.norm).trans ((hs'.norm.tsum_le_tsum (fun i => he (i+t)) ht).trans ?_)
  simp only [pow_add, ← mul_assoc, tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem series_precision (ha : ‖a‖ < 1) (hw : (Set.range w).Finite) (A : ℕ) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ n t : ℕ, 1 ≤ n → r*n ≤ t →
      ‖series a w - segment a w 0 t‖ ≤ Real.exp (-(A : ℝ)*n) := by
  obtain ⟨C,hC,ht⟩ := tail_bound ha hw
  have hCp : 0 < C := lt_of_lt_of_le zero_lt_one hC
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one (show 0 < Real.exp (-(A : ℝ))/C by positivity) ha
  refine ⟨r+1, by omega, ?_⟩
  intro n t hn hnt
  refine (ht t).trans ?_
  rw [mul_comm (-(A : ℝ)), Real.exp_nat_mul]
  calc
    C * ‖a‖ ^ t ≤ C^n * ‖a‖^(r*n) := by
      apply mul_le_mul (le_self_pow₀ hC (by omega)) _ (by positivity) (by positivity)
      exact pow_le_pow_of_le_one (norm_nonneg _) ha.le ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hnt)
    _ = (‖a‖^r * C)^n := by rw [pow_mul, mul_pow, mul_comm]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) ((lt_div_iff₀ hCp).mp hr).le _

def changes {α : Type} (w v : ℕ → α) (n t : ℕ) : Finset ℕ :=
  (Ico n t).filter fun j => w j ≠ v j

def SparseChanges {α : Type} (N : ℕ → ℕ) (w : ℕ → α) (v : ℕ → ℕ → α) : Prop :=
  ∀ C : ℕ, ∃ D : ℕ, ∀ᶠ i in atTop, (changes w (v i) (N i) (C*N i)).card ≤ D

theorem prefix_correction (a : ℂ) (w v : ℕ → ℂ) {n t : ℕ} (ht : n ≤ t) :
    segment a w 0 t =
    segment a v 0 t + (segment a w 0 n - segment a v 0 n) +
      ∑ j ∈ changes w v n t, (w j - v j) * a^j := by
  have he : ∑ j ∈ changes w v n t, (w j - v j) * a^j =
      ∑ j ∈ Ico n t, (w j - v j) * a^j := by
    apply sum_subset (filter_subset _ _)
    intro j hj h
    have he : w j = v j := by by_contra he; exact h (mem_filter.mpr ⟨hj, he⟩)
    rw [he, sub_self, zero_mul]
  rw [he]
  simp only [segment, Nat.zero_add, sub_mul, sum_sub_distrib]
  rw [← sum_range_add_sum_Ico (fun j => w j * a^j) ht,
    ← sum_range_add_sum_Ico (fun j => v j * a^j) ht]
  ring

theorem Encoded.changes_sum {I : Type} {m : ℕ} (ha : a ∈ K) (hm : IsAuxUnit m a)
    (y : I → ℕ → ℂ) (i : I) (hi : ∀ n, y i n = 1) {s : Finset ℂ}
    (hs : ∀ x ∈ s, x ∈ K) (hw : ∀ j, w j ∈ s) {v : ℕ → ℕ → ℂ} (hv : ∀ r j, v r j ∈ s)
    (herr : SparseChanges N w v) (t : ℕ → ℕ) {C : ℕ} (ht : ∀ᶠ r in atTop, t r ≤ C*N r) :
    Encoded N K m y (fun r => ∑ j ∈ changes w (v r) (N r) (t r), (w j - v r j)*a^j) := by
  obtain ⟨D,hD⟩ := herr C
  refine Encoded.sparse ha hm y i hi (fun r => changes w (v r) (N r) (t r))
    (fun r j => w j - v r j) (D := D) (C := C) ?_ (fun r j => sub_mem (hs _ (hw j)) (hs _ (hv r j))) ?_
  · filter_upwards [hD, ht] with r hr hr'
    constructor
    · refine (card_le_card ?_).trans hr
      exact filter_subset_filter _ (Ico_subset_Ico le_rfl hr')
    · intro j hj
      exact ((mem_Ico.mp (mem_filter.mp hj).1).2.le.trans hr')
  · apply ((s.finite_toSet.prod s.finite_toSet).image (fun p => p.1 - p.2)).subset
    rintro _ ⟨⟨r, j⟩, rfl⟩
    exact ⟨(w j, v r j), ⟨hw j, hv r j⟩, rfl⟩

theorem exists_budget (s : Finset ℂ) (hs : ∀ x ∈ s, x ∈ k) (ha : a ∈ k) :
    ∃ (K : NumField) (_ : NumberField K) (H : ℝ), 0 ≤ H ∧ Budget K H a ∧
      ∀ x ∈ s, Budget K H x := by
  let T : Set ℂ := insert a ↑s
  have ht : T.Finite := s.finite_toSet.insert _
  let inst := ht.fintype
  let K := IntermediateField.adjoin ℚ T
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    intro x hx
    apply IsAlgebraic.isIntegral
    apply mem_algebraicClosure_iff.mp
    exact hx.elim (fun h => h ▸ ha) (hs x))
  obtain ⟨B,hB⟩ := (ht.image absLogHeight₁).bddAbove
  have h (x : ℂ) (hx : x ∈ T) : Budget K (max 0 B) x :=
    ⟨IntermediateField.subset_adjoin _ _ hx, (hB ⟨x,hx,rfl⟩).trans (le_max_right _ _)⟩
  exact ⟨K, {}, _, le_max_left .., h a (Set.mem_insert ..), fun x hx => h x (Set.mem_insert_of_mem _ hx)⟩

end Champernowne.Digits
