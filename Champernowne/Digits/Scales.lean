module

public import Champernowne.Digits.Representation

/-! # One dyadic scale for finitely many sets of errors -/

@[expose] public noncomputable section
namespace Champernowne.Digits
open Finset Filter
open scoped Classical

/-- Select a maximum of the cumulative count minus a linear function of the
dyadic index. This also bounds the count in the next `j` shells by `4 D j`. -/
theorem choose_shell (E : Finset ℕ) {H D : ℕ} (hD : 0 < D) (hc : E.card ≤ D*H) :
    ∃ h : ℕ, H/4 ≤ h ∧ 2*h ≤ H ∧ ∀ j ≤ h,
      (E.filter fun x => 2^h ≤ x ∧ x < 2^(h+j)).card ≤ 4*D*j := by
  let F (k : ℕ) := E.filter fun x => x < 2^k
  let score (k : ℕ) := (F k).card + 4*D*(H-k)
  have h0 : H/4 ∈ Icc (H/4) H := mem_Icc.mpr ⟨le_rfl, by omega⟩
  obtain ⟨h,hh,hmax⟩ := exists_max_image _ score ⟨_,h0⟩
  obtain ⟨hl,hu⟩ := mem_Icc.mp hh
  have hmid : 2*h ≤ H := by
    have h1 := hmax _ h0
    unfold score at h1
    have h2 : (F h).card ≤ D*H := (card_filter_le _ _).trans hc
    rw [Nat.mul_sub, Nat.mul_sub] at h1
    have h3 := Nat.mul_le_mul_left (4*D) hu
    have h4 := Nat.mul_le_mul_left D (show 4*(H/4) ≤ H by omega)
    by_contra! hbad
    have h5 := Nat.mul_lt_mul_of_pos_left hbad hD
    have h6 : 4*D*(H/4) ≤ D*H := by nlinarith
    have h7 : 2*(D*H) < 4*D*h := by nlinarith
    omega
  refine ⟨h,hl,hmid,?_⟩
  intro j hj
  have h1 := hmax (h+j) (mem_Icc.mpr ⟨by omega,by omega⟩)
  unfold score at h1
  rw [show H-h=H-(h+j)+j by omega, Nat.mul_add] at h1
  have hsub : F h ⊆ F (h+j) := by
    intro x hx
    obtain ⟨hx, hlt⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, hlt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have he : E.filter (fun x => 2^h ≤ x ∧ x < 2^(h+j)) = F (h+j) \ F h := by
    ext x
    simp only [F, Finset.mem_sdiff, mem_filter]
    grind
  rw [he, card_sdiff_of_subset hsub]
  omega

theorem log_bound {M : ℕ} (hM : 2 ≤ M) :
    Real.log M ≤ 2 * (Nat.log 2 M : ℝ) := by
  have hM' : 0 < M := by omega
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
  have h1 := Real.log_le_log (show (0 : ℝ) < M by positivity)
    (show (M : ℝ) ≤ 2 ^ (Nat.log 2 M).succ by exact_mod_cast h.le)
  rw [Real.log_pow] at h1
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have h3 : 1 ≤ (Nat.log 2 M : ℝ) := by
    exact_mod_cast (Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^1 ≤ M by simpa))
  push_cast at h1
  nlinarith

/-- Only the union of the error positions is used, so each member of the
tuple can be corrected at the same selected lengths. -/
theorem common_scales {E : ℕ → Finset ℕ} {P : ℕ → Prop} {d : ℝ}
    (h : ∃ᶠ M in atTop, P M ∧ ((E M).card : ℝ) ≤ d * Real.log M) :
    ∃ (N M : ℕ → ℕ), StrictMono N ∧ LongPrefixes N M ∧ (∀ i, P (M i)) ∧
      ∀ r : ℕ, ∃ D : ℕ, ∀ᶠ i in atTop,
        ((E (M i)).filter fun j => N i ≤ j ∧ j < r*N i).card ≤ D := by
  obtain ⟨B,hB⟩ := exists_nat_gt d
  let D := 2*(B+1)
  have hD : 0 < D := by unfold D; omega
  have hgood : ∃ᶠ k in atTop, ∃ M : ℕ, P M ∧ 2^(k+k) ≤ M ∧
      ∀ j ≤ k, ((E M).filter fun x => 2^k ≤ x ∧ x < 2^(k+j)).card ≤ 4*D*j := by
    rw [frequently_atTop]
    intro u
    obtain ⟨M,hM,hP,hcard⟩ := frequently_atTop.mp h (max 2 (2^(4*u)))
    obtain ⟨hM₁, hM₂⟩ := max_le_iff.mp hM
    have hc : (E M).card ≤ D * Nat.log 2 M := by
      have hle := (hcard.trans (mul_le_mul_of_nonneg_right hB.le (Real.log_natCast_nonneg M))).trans
        (mul_le_mul_of_nonneg_left (log_bound hM₁) (Nat.cast_nonneg B))
      have hle' : (B : ℝ) * (2 * (Nat.log 2 M : ℝ)) ≤ (D : ℝ) * Nat.log 2 M := by
        unfold D
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 M)]
      exact_mod_cast hle.trans hle'
    obtain ⟨k,hk,hk',hchoice⟩ := choose_shell _ hD hc
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) hM₂
    refine ⟨k, by omega, M, hP, ?_, hchoice⟩
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show k+k ≤ Nat.log 2 M by omega)).trans
      (Nat.pow_log_le_self _ (by omega))
  obtain ⟨φ,hφ,hall⟩ := extraction_of_frequently_atTop hgood
  choose M hP hM he using hall
  let N : ℕ → ℕ := fun i => 2^(φ i)
  have hN : StrictMono N := (pow_right_strictMono₀ (by decide : 1 < 2)).comp hφ
  refine ⟨N,M,hN,?_,hP,?_⟩
  · intro r
    filter_upwards [hN.tendsto_atTop.eventually_ge_atTop r] with i hi
    refine (Nat.mul_le_mul_right (N i) hi).trans ?_
    simpa only [N, pow_add] using hM i
  · intro r
    refine ⟨4*D*r, ?_⟩
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop r] with i hi
    refine (card_le_card ?_).trans (he i r hi)
    intro j hj
    obtain ⟨hj,hlo,hhi⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hj, hlo, hhi.trans_le ?_⟩
    rw [pow_add, mul_comm (2^φ i)]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le

end Champernowne.Digits
