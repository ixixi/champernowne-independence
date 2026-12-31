module

public import Champernowne.Blocks.Heights

/-!
# Digit lengths on a common scale
-/

@[expose] public noncomputable section
namespace Champernowne

open Filter Topology

theorem kBlock_next (b : Base) (n : ℕ) :
    n < (kBlock b n + 1) * b.val ^ (kBlock b n + 1) := by
  by_contra! h
  have hb : 0 < b.val := by have := b.property; omega
  have h' : kBlock b n + 1 ≤ n :=
    (Nat.le_mul_of_pos_right _ (pow_pos hb _)).trans h
  exact Nat.findGreatest_is_greatest (P := fun k => k * b.val ^ k ≤ n)
    (k := kBlock b n + 1) (n := n) (Nat.lt_succ_self _) h' h

/-- Closed identity without truncated division. -/
theorem N_identity (b : Base) (j : ℕ) :
    (N b.val j : ℝ) * (b.val - 1 : ℝ) + (b.val : ℝ)^j =
      j * (b.val : ℝ)^j * (b.val - 1 : ℝ) + 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : b.val^j ≤ b.val^(j+1) :=
      Nat.pow_le_pow_right (by have := b.property; omega) (Nat.le_succ _)
    rw [N_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_sub h]
    push_cast
    rw [pow_succ]
    linear_combination ih

theorem N_estimate (b : Base) (j : ℕ) :
    ((j : ℝ)-1) * (b.val : ℝ)^j ≤ N b.val j ∧
      (N b.val j : ℝ) ≤ (j : ℝ) * (b.val : ℝ)^j := by
  have hb : (2 : ℝ) ≤ b.val := by exact_mod_cast b.property
  have h := N_identity b j
  have h₁ := one_le_pow₀ (show (1 : ℝ) ≤ b.val by linarith) (n := j)
  have h₂ : (0 : ℝ) < b.val - 1 := by linarith
  constructor
  · apply le_of_mul_le_mul_right _ h₂
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show (0 : ℝ) ≤ (b.val : ℝ)^j by positivity)]
  · apply le_of_mul_le_mul_right _ h₂
    linarith

namespace Blocks

theorem base_gt (b : Base) : (1 : ℝ) < b.val := by exact_mod_cast b.property

theorem k_real (b : Base) :
    Tendsto (fun n => (kBlock b n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (kBlock_tendsto b)

def scaleRatio (b : Base) (n : ℕ) : ℝ :=
  (kBlock b n : ℝ) * (b.val : ℝ) ^ kBlock b n / n

theorem scaleRatio_bounds (b : Base) :
    ∀ᶠ n in atTop, 0 ≤ scaleRatio b n ∧ scaleRatio b n ≤ 1 ∧
      1 / (b.val : ℝ) ≤ scaleRatio b n + (b.val : ℝ) ^ kBlock b n / n := by
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by positivity
  have hb := base_gt b
  have hb' : (0 : ℝ) < b.val := by linarith
  unfold scaleRatio
  refine ⟨by positivity, (div_le_one hn').mpr (by exact_mod_cast kBlock_le b n), ?_⟩
  rw [← add_div, div_le_div_iff₀ hb' hn']
  have h : (n : ℝ) < (kBlock b n + 1 : ℝ) * (b.val : ℝ) ^ (kBlock b n + 1) :=
    by exact_mod_cast kBlock_next b n
  rw [pow_succ] at h
  linarith

theorem blockZ_div (b : Base) :
    Tendsto (fun n : ℕ => (b.val : ℝ) ^ kBlock b n / n) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((k_real b).const_div_atTop 1) (Eventually.of_forall (fun n => by positivity))
  filter_upwards [(kBlock_tendsto b).eventually_gt_atTop 0, eventually_gt_atTop 0] with n hk hn
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm, one_mul]
  exact_mod_cast kBlock_le b n

/-- The logarithm of the scale per digit tends to the logarithm of the base. -/
theorem log_per_digit (b : Base) :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) / kBlock b n) atTop (𝓝 (Real.log b.val)) := by
  have hb := base_gt b
  let k (n : ℕ) := (kBlock b n : ℝ)
  have hk : Tendsto k atTop atTop := k_real b
  have h₁ : Tendsto (fun n => Real.log (k n + 1) / (k n + 1)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) hk)
  have h₂ : Tendsto (fun n => (k n + 1) / k n) atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)) |>.add (hk.const_div_atTop 1)
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [hk.eventually_gt_atTop 0] with n hn
    rw [add_div, div_self hn.ne']
  have h₃ := (h₁.add (tendsto_const_nhds (x := Real.log b.val))).mul h₂
  rw [zero_add, mul_one] at h₃
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₃
  · filter_upwards [(kBlock_tendsto b).eventually_ge_atTop 1] with n hn
    have hk' : (0 : ℝ) < kBlock b n := by exact_mod_cast hn
    have h : (b.val : ℝ)^kBlock b n ≤ n := by
      exact_mod_cast (Nat.le_mul_of_pos_left _ hn).trans (kBlock_le b n)
    rw [le_div_iff₀ hk', mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) h
  · filter_upwards [hk.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hk' hn
    have h : (n : ℝ) < (k n + 1) * (b.val : ℝ)^(kBlock b n + 1) := by
      unfold k
      exact_mod_cast kBlock_next b n
    have h' := Real.log_le_log (by positivity) h.le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_add,
      Nat.cast_one] at h'
    change Real.log n / k n ≤ _
    rw [← mul_div_assoc, add_mul, div_mul_cancel₀ _ (by positivity), mul_comm (Real.log _)]
    exact div_le_div_of_nonneg_right h' hk'.le

theorem log_Z (b : Base) :
    Tendsto (fun n => Real.log ((b.val : ℝ) ^ kBlock b n) / Real.log n) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := Real.log b.val)).div (log_per_digit b)
    (Real.log_pos (base_gt b)).ne'
  rw [div_self (Real.log_pos (base_gt b)).ne'] at h
  apply h.congr'
  filter_upwards with n
  rw [Pi.div_apply, Real.log_pow, div_div_eq_mul_div, mul_comm]


theorem N_rate_bounds (b : Base) (n t : ℕ) :
    (b.val : ℝ)^t * (scaleRatio b n - (b.val : ℝ)^kBlock b n / n)
      ≤ (N b.val (kBlock b n+t) : ℝ) / n ∧
    (N b.val (kBlock b n+t) : ℝ) / n ≤
      (b.val : ℝ)^t * (scaleRatio b n + t * ((b.val : ℝ)^kBlock b n / n)) := by
  obtain ⟨h₁,h₂⟩ := N_estimate b (kBlock b n + t)
  rw [Nat.cast_add, pow_add] at h₁ h₂
  unfold scaleRatio
  rw [← sub_div, ← mul_div_assoc, ← mul_div_assoc (t : ℝ), ← add_div, ← mul_div_assoc]
  constructor
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    nlinarith [show (0 : ℝ) ≤ t * (b.val : ℝ)^kBlock b n * (b.val : ℝ)^t by positivity]
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    linarith

theorem blockU_log (b : Base) (n t : ℕ) :
    -Real.log ‖(blockU b n t : ℂ)‖ = N b.val (kBlock b n+t) * Real.log b.val := by
  simp [blockU, Real.log_inv, Real.log_pow]

end Blocks

open Blocks in
theorem blockU_decay (b : Base) (t : ℕ) (a : ℝ)
    (ha : a < (b.val : ℝ)^t * Real.log b.val / b.val) :
    ∀ᶠ n in atTop, ‖(blockU b n t : ℂ)‖ ≤ Real.exp (-a * n) := by
  have hb := base_gt b
  have hr : Tendsto (fun n : ℕ => (b.val : ℝ)^t *
      (1 / (b.val : ℝ) - 2 * ((b.val : ℝ)^kBlock b n / n)) * Real.log b.val)
      atTop (𝓝 ((b.val : ℝ)^t * Real.log b.val / b.val)) := by
    have h := (((blockZ_div b).const_mul 2).const_sub (1 / (b.val : ℝ))).const_mul
      ((b.val : ℝ)^t) |>.mul_const (Real.log b.val)
    simpa only [mul_zero, sub_zero, ← mul_div_assoc, mul_one, div_mul_eq_mul_div] using h
  filter_upwards [hr.eventually (lt_mem_nhds ha), scaleRatio_bounds b,
    eventually_gt_atTop 0] with n hn h hn'
  have hl := le_trans (mul_le_mul_of_nonneg_left
    (show 1 / (b.val : ℝ) - 2 * ((b.val : ℝ)^kBlock b n / n) ≤
      scaleRatio b n - (b.val : ℝ)^kBlock b n / n by linarith [h.2.2]) (by positivity))
    (N_rate_bounds b n t).1
  have hle := hn.trans_le (mul_le_mul_of_nonneg_right hl (Real.log_pos hb).le)
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity), ← blockU_log] at hle
  by_cases hz : ‖(blockU b n t : ℂ)‖ = 0
  · rw [hz]; exact (Real.exp_pos _).le
  rw [← Real.log_le_iff_le_exp (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))]
  linarith

namespace Blocks
variable {F : Ultrafilter ℕ} {M : ℕ → ℕ}

theorem ratio_exists (hM : Tendsto M (F : Filter ℕ) atTop) (b : Base) :
    ∃ r : ℝ, r ∈ Set.Icc (1 / (b.val : ℝ)) 1 ∧
      Tendsto (fun n => scaleRatio b (M n)) (F : Filter ℕ) (𝓝 r) := by
  let f := fun n => scaleRatio b (M n)
  have h : Set.Icc (0:ℝ) 1 ∈ F.map f := by
    change ∀ᶠ n in (F : Filter ℕ), f n ∈ Set.Icc (0:ℝ) 1
    exact (hM.eventually (scaleRatio_bounds b)).mono (fun _ hs => ⟨hs.1, hs.2.1⟩)
  obtain ⟨r, hr, ht⟩ := isCompact_Icc.ultrafilter_le_nhds' (F.map f) h
  rw [Ultrafilter.coe_map] at ht
  refine ⟨r, ⟨?_, hr.2⟩, ht⟩
  have h' := (show Tendsto f (F : Filter ℕ) (𝓝 r) from ht).add ((blockZ_div b).comp hM)
  rw [add_zero] at h'
  exact ge_of_tendsto h' ((hM.eventually (scaleRatio_bounds b)).mono fun _ hs => hs.2.2)

def rho (hM : Tendsto M (F : Filter ℕ) atTop) (b : Base) :=
  (ratio_exists hM b).choose

theorem rho_range (hM : Tendsto M (F : Filter ℕ) atTop) (b : Base) :
    rho hM b ∈ Set.Icc (1 / (b.val : ℝ)) 1 := (ratio_exists hM b).choose_spec.1

theorem rho_limit (hM : Tendsto M (F : Filter ℕ) atTop) (b : Base) :
    Tendsto (fun n => scaleRatio b (M n)) (F : Filter ℕ) (𝓝 (rho hM b)) :=
  (ratio_exists hM b).choose_spec.2

def wt (hM : Tendsto M (F : Filter ℕ) atTop) (b : Base) (t : ℕ) :=
  (b.val : ℝ)^t * (rho hM b * Real.log b.val)

theorem wt_pos (hM : Tendsto M (F : Filter ℕ) atTop) (b : Base) (t : ℕ) :
    0 < wt hM b t := by
  have h := base_gt b
  have hr : 0 < rho hM b := lt_of_lt_of_le (by positivity) (rho_range hM b).1
  unfold wt
  exact mul_pos (by positivity) (mul_pos hr (Real.log_pos h))

theorem wt_strict (hM : Tendsto M (F : Filter ℕ) atTop) (b : Base) :
    StrictMono (wt hM b) := by
  have h := wt_pos hM b 0
  simp only [wt, pow_zero, one_mul] at h
  exact fun _ _ h' => mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (base_gt b) h') h

theorem wt_tendsto (hM : Tendsto M (F : Filter ℕ) atTop) (b : Base) :
    Tendsto (wt hM b) atTop atTop := by
  have h := wt_pos hM b 0
  simp only [wt, pow_zero, one_mul] at h
  exact (tendsto_pow_atTop_atTop_of_one_lt (base_gt b)).atTop_mul_const h

theorem wt_limit (hM : Tendsto M (F : Filter ℕ) atTop) (b : Base) (t : ℕ) :
    Tendsto (fun n => -Real.log ‖(blockU b (M n) t : ℂ)‖ / M n) (F : Filter ℕ)
      (𝓝 (wt hM b t)) := by
  have h₁ := (rho_limit hM b).sub ((blockZ_div b).comp hM)
  have h₂ := (rho_limit hM b).add (((blockZ_div b).comp hM).const_mul (t : ℝ))
  rw [sub_zero] at h₁
  rw [mul_zero, add_zero] at h₂
  have h : Tendsto (fun n => (N b.val (kBlock b (M n)+t) : ℝ) / M n)
      (F : Filter ℕ) (𝓝 ((b.val : ℝ)^t * rho hM b)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (h₁.const_mul _) (h₂.const_mul _)
      (Eventually.of_forall fun n => (N_rate_bounds b (M n) t).1)
      (Eventually.of_forall fun n => (N_rate_bounds b (M n) t).2)
  simpa only [wt, blockU_log, div_mul_eq_mul_div, mul_assoc] using h.mul_const (Real.log b.val)

theorem wt_comparison (hM : Tendsto M (F : Filter ℕ) atTop) (b : Base) (t : ℕ) :
    Tendsto (fun n => (b.val : ℝ)^(kBlock b (M n) + t) * Real.log (M n) / M n)
      (F : Filter ℕ) (𝓝 (wt hM b t)) := by
  have h := ((rho_limit hM b).mul ((log_per_digit b).comp hM)).const_mul ((b.val : ℝ)^t)
  apply h.congr'
  filter_upwards [(kBlock_tendsto b |>.comp hM).eventually_gt_atTop 0, hM.eventually_gt_atTop 0] with n hn hn₀
  dsimp only [Function.comp_apply] at hn
  have hn' : (kBlock b (M n) : ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply, scaleRatio, pow_add]
  field_simp

end Blocks
end Champernowne
