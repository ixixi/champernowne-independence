module

public import Champernowne.Blocks.PrefixHeight

/-!
# A geometric majorant for the actual blocks

At every sufficiently large length the majorant for the next block is
at most half that for the current one. The polynomial growth in the
largest integer of the first omitted block costs an arbitrarily small
exponential factor in the scale.
-/

@[expose] public noncomputable section

namespace Champernowne

open Finset Filter

namespace Blocks

def bound (b : Base) (r j : ℕ) : ℝ :=
  (b.val : ℝ)^((j+1)*(r+2)) / (b.val : ℝ)^N b.val j

theorem norm_block_le (b : Base) (r : ℕ) (rev : Bool) (j : ℕ) :
    ‖(rationalBlock b r rev j : ℂ)‖ ≤ bound b r j := by
  have hb : 1 < (b.val : ℝ) := by exact_mod_cast (show 1 < b.val from b.property)
  have hb' : 0 < (b.val : ℝ) := by linarith
  rw [Complex.norm_ratCast]
  simp only [rationalBlock, Rat.cast_sum, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow]
  rw [abs_of_nonneg (sum_nonneg fun _ _ => by positivity)]
  calc
    _ ≤ ∑ _h ∈ range (b.val^(j+1) - b.val^j),
          (b.val : ℝ)^((j+1)*(r+1)) / (b.val : ℝ)^N b.val j := by
      apply sum_le_sum
      intro h hh
      apply div_le_div₀ _ _ _ _
      · positivity
      · exact_mod_cast entry_le b (j+1) r rev (Nat.lt_succ_self _) (mem_range.mp hh)
      · positivity
      · exact pow_le_pow_right₀ hb.le (Nat.le_add_right _ _)
    _ ≤ (b.val : ℝ)^(j+1) * ((b.val : ℝ)^((j+1)*(r+1)) / (b.val : ℝ)^N b.val j) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (b.val^(j+1)) (b.val^j))
        (by positivity)
    _ = _ := by
      rw [← mul_div_assoc, ← pow_add, bound, show j+1 + (j+1)*(r+1) = (j+1)*(r+2) by ring]

theorem bound_step (b : Base) (r j : ℕ) (hj : r+2 ≤ j) :
    bound b r (j+1) ≤ bound b r j * (1/2) := by
  have hb : 2 ≤ (b.val : ℝ) := by exact_mod_cast b.property
  have hb' : 0 < (b.val : ℝ) := by linarith
  have h := pow_lt_pow_right₀ (show 1 < b.val from b.property) (Nat.lt_succ_self j)
  have he : N b.val j + (r+2) + 1 ≤ N b.val (j+1) := by
    rw [N_succ, add_assoc]
    exact Nat.add_le_add_left ((Nat.succ_le_succ hj).trans
      (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt h))) _
  unfold bound
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (b.val : ℝ)^((j+1)*(r+2)) * (1/2) * (b.val : ℝ)^(N b.val j + (r+2) + 1) := by
      rw [show (j+1+1)*(r+2) = (j+1)*(r+2)+(r+2) by ring,
        pow_add, pow_succ _ (N b.val j + (r+2)), pow_add _ (N b.val j) (r+2)]
      nlinarith only [mul_le_mul_of_nonneg_right hb
        (show 0 ≤ (b.val : ℝ)^((j+1)*(r+2)) * (b.val : ℝ)^N b.val j * (b.val : ℝ)^(r+2)
          by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) he) (by positivity)

theorem geometric (b : Base) (r : ℕ) (mask : Mask) {k : ℕ} (hk : r+2 ≤ k) (i : ℕ) :
    ‖(rationalBlock b r (mask (i+k+1)) (i+k) : ℂ)‖ ≤ bound b r k * (1/2)^i := by
  refine (norm_block_le _ _ _ _).trans ?_
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show i+1+k=i+k+1 by omega, pow_succ, ← mul_assoc]
    exact (bound_step b r _ (by omega)).trans (mul_le_mul_of_nonneg_right ih (by norm_num))

theorem summable_blocks (b : Base) (r : ℕ) (mask : Mask) :
    Summable (fun j => (rationalBlock b r (mask (j+1)) j : ℂ)) := by
  apply (summable_nat_add_iff (r+2)).mp
  exact Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left
      (bound b r (r+2))) (geometric b r mask le_rfl)

theorem tail_bound (b : Base) (r : ℕ) (mask : Mask) {k : ℕ} (hk : r+2 ≤ k) :
    ‖(∑' j, (rationalBlock b r (mask (j+1)) j : ℂ)) -
        ((∑ j ∈ range k, rationalBlock b r (mask (j+1)) j : ℚ) : ℂ)‖ ≤ bound b r k * 2 := by
  have hs := summable_blocks b r mask
  have hs' := ((summable_nat_add_iff k).mpr hs).norm
  rw [Rat.cast_sum, ← hs.sum_add_tsum_nat_add k, add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm hs').trans ?_
  refine (hs'.tsum_le_tsum (geometric b r mask hk)
    ((summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left
      (bound b r k))).trans ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem prefix_cost (b : Base) (r t : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      (b.val : ℝ)^((kBlock b n + t + 1)*(r+2)) * 2 ≤ Real.exp (ε*n) := by
  have hb : 1 < (b.val : ℝ) := by exact_mod_cast (show 1 < b.val from b.property)
  have hb' : 0 < (b.val : ℝ) := by linarith
  let c : ℝ := (r+2) * Real.log b.val
  have hc : 0 < c := mul_pos (by positivity) (Real.log_pos hb)
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hε)
  filter_upwards [kBlock_small b (ε/2/c) (by positivity),
    ht.eventually_ge_atTop (((t : ℝ)+1)*c + Real.log 2)] with n hn hn'
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by norm_num),
    Real.log_pow]
  push_cast
  have hk := mul_le_mul_of_nonneg_right hn hc.le
  rw [mul_right_comm, div_mul_cancel₀ _ hc.ne'] at hk
  change ((t : ℝ)+1)*c + Real.log 2 ≤ ε/2*n at hn'
  unfold c at hk hn'
  linarith

end Blocks

theorem summable_rationalBlock (b : Base) (r : ℕ) (mask : Mask) :
    Summable (fun j => (rationalBlock b r (mask (j+1)) j : ℝ)) := by
  rw [← Complex.summable_ofReal]
  simpa using Blocks.summable_blocks b r mask

theorem rationalBlock_tail (b : Base) (r : ℕ) (mask : Mask) (t : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ‖(∑' j, (rationalBlock b r (mask (j+1)) j : ℂ)) -
      ((∑ j ∈ range (kBlock b n + t), rationalBlock b r (mask (j+1)) j : ℚ) : ℂ)‖ ≤
        ‖(blockU b n t : ℂ)‖ * Real.exp (ε * n) := by
  filter_upwards [(kBlock_tendsto b).eventually_ge_atTop (r+2),
    Blocks.prefix_cost b r t ε hε] with n hn hc
  refine (Blocks.tail_bound b r mask (k := kBlock b n + t) (by omega)).trans ?_
  rw [Blocks.bound, blockU, Complex.norm_ratCast, Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast,
    abs_of_nonneg (by positivity), div_eq_inv_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

end Champernowne
