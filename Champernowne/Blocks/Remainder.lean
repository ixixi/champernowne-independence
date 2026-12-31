module

public import Champernowne.Blocks.Finite
public import Champernowne.Blocks.Identification

/-!
# Telescoping the blocks

The sum of the first t jumps and the prefix is a complete sum of blocks
plus a single continuation. Keeping the last term explicit is essential
when estimating the truncation at a boundary weight.
-/

@[expose] public noncomputable section

namespace Champernowne

open Filter Finset OrbitProof OAI.NumberTheory.Transcendence.Arith

namespace Blocks

def corrected (b : Base) (r : ℕ) (mask : Mask) (j : ℕ) : ℚ :=
  (∑ i ∈ range j, rationalBlock b r (mask (i+1)) i) +
    ((b.val : ℚ)^N b.val j)⁻¹ * blockBack b r (mask j) ((b.val : ℚ)^j)

theorem corrected_succ (b : Base) (r : ℕ) (mask : Mask) (j : ℕ) :
    corrected b r mask (j+1) =
      (∑ i ∈ range j, rationalBlock b r (mask (i+1)) i) +
        ((b.val : ℚ)^N b.val j)⁻¹ * blockFront b r (mask (j+1)) ((b.val : ℚ)^j) := by
  rw [corrected, sum_range_succ, rationalBlock_eq b r _ j]
  ring

theorem corrected_eq_prefix (b : Base) (r : ℕ) (mask : Mask) {k : ℕ} (hk : 0 < k) :
    corrected b r mask k = prefixAt b r mask k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact corrected_succ b r mask j

theorem corrected_step (b : Base) (r : ℕ) (mask : Mask) (j : ℕ) :
    corrected b r mask j +
       ((b.val : ℚ)^N b.val j)⁻¹ * blockJump b r (mask j) (mask (j+1)) ((b.val : ℚ)^j) =
      corrected b r mask (j+1) := by
  rw [corrected_succ, corrected, blockJump]
  ring

theorem Slow.exp_bound {f : ℕ → ℚ} (hf : Slow f) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ‖(f n : ℂ)‖ ≤ Real.exp (ε * n) := by
  filter_upwards [hf ε hε] with n hn
  refine (norm_map_le (algebraMap ℚ ℂ) (f n)).trans (Real.exp_le_exp.mpr ?_)
  exact (mul_le_mul_of_nonneg_right
    (show ((minpoly ℚ (f n)).natDegree : ℝ) ≤ 1 by
      exact_mod_cast (minpoly.natDegree_le (A := ℚ) (f n)).trans_eq (Module.finrank_self ℚ))
    (height_nonneg _)).trans (by simpa)

theorem small_back (b : Base) (r : ℕ) (mask : Mask) (t : ℕ) :
    Slow (fun n => blockBack b r (mask (kBlock b n + t))
      ((b.val : ℚ)^(kBlock b n + t))) := by
  apply blockBack_slow
  simp only [pow_add]
  exact (blockZ_slow b).mul (.const _)

theorem double_exp (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.exp (ε/2*n) + Real.exp (ε/2*n) ≤ Real.exp (ε*n) := by
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hε)
  filter_upwards [ht.eventually_ge_atTop (Real.log 2)] with n hn
  change Real.log 2 ≤ ε/2*n at hn
  rw [← two_mul, show ε * n = ε/2*n + ε/2*n by ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_right ((Real.log_le_iff_le_exp (by norm_num)).mp hn)
    (Real.exp_pos _).le

end Blocks

open Blocks

variable {ι : Base → Type} (σ : (b : Base) → ι b → Mask) (a : Label ι)

theorem block_telescope (n t : ℕ) (hn : 0 < kBlock a.fst n) :
    blockPrefix σ a n + ∑ s ∈ range t, blockU a.fst n s * blockJ σ a n s =
      corrected a.fst (blockDegree a) (blockMask σ a) (kBlock a.fst n + t) := by
  induction t with
  | zero =>
    rw [sum_range_zero, add_zero, add_zero, corrected_eq_prefix _ _ _ hn, blockPrefix]
  | succ t ih =>
    rw [sum_range_succ, ← add_assoc, ih]
    rw [blockU, blockJ, blockZ, mul_comm ((a.fst.val : ℚ)^t), ← pow_add]
    exact corrected_step _ _ _ _

theorem block_remainder (t : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ‖family σ a - ((blockPrefix σ a n : ℂ) +
      ∑ s ∈ range t, (blockU a.fst n s : ℂ) * (blockJ σ a n s : ℂ))‖ ≤
      ‖(blockU a.fst n t : ℂ)‖ * Real.exp (ε * n) := by
  have he := half_pos hε
  filter_upwards [(kBlock_tendsto a.fst).eventually_ge_atTop 1,
    rationalBlock_tail a.fst (blockDegree a) (blockMask σ a) t _ he,
    (small_back a.fst (blockDegree a) (blockMask σ a) t).exp_bound _ he,
    double_exp ε hε] with n hn ht hb he'
  have ht' := congrArg (fun q : ℚ => (q : ℂ)) (block_telescope σ a n t hn)
  simp only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul] at ht'
  rw [ht', corrected, Rat.cast_add, Rat.cast_mul, ← sub_sub, family_blocks]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add ht (mul_le_mul_of_nonneg_left hb (norm_nonneg (blockU a.fst n t : ℂ)))).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left he' (norm_nonneg _)

end Champernowne
