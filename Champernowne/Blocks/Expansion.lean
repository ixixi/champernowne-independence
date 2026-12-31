module

public import Champernowne.Blocks.Scales
public import Champernowne.Blocks.Remainder

/-!
# Exact infinite expansion by jumps

The comparison with values uses only the finite identity. Here we also
recover the infinite expansion for each fixed starting length.
-/

@[expose] public noncomputable section

namespace Champernowne.Blocks

open Filter Topology Finset

theorem kBlock_at (b : Base) (j : ℕ) : kBlock b (j * b.val^j) = j := by
  have hb : 0 < b.val := by have := b.property; omega
  refine le_antisymm ?_ (Nat.le_findGreatest (P := fun k => k * b.val^k ≤ j * b.val^j)
    (Nat.le_mul_of_pos_right _ (pow_pos hb _)) le_rfl)
  by_contra! h
  exact (kBlock_le b _).not_gt
    (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h (pow_pos hb _))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb h.le)))

variable {ι : Base → Type} (σ : (b : Base) → ι b → Mask) (a : Label ι)

theorem summable_correction_error :
    Summable (fun j : ℕ => family σ a -
      (corrected a.fst (blockDegree a) (blockMask σ a) j : ℂ)) := by
  let b := a.fst
  let ε := Real.log b.val / b.val / 3
  have hb := base_gt b
  have hlog := Real.log_pos hb
  have hε : 0 < ε := by unfold ε; positivity
  have h₁ : 2*ε < (b.val : ℝ)^0 * Real.log b.val / b.val := by
    rw [pow_zero, one_mul]
    unfold ε at *
    linarith
  let n (j : ℕ) := j * b.val^j
  have hn (j) : j ≤ n j := Nat.le_mul_of_pos_right _
    (pow_pos (by have := b.property; omega) _)
  have hn' : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  apply Summable.of_norm_bounded_eventually_nat
    (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hε))
  filter_upwards [hn'.eventually (block_remainder σ a 0 ε hε),
    hn'.eventually (blockU_decay b 0 (2*ε) h₁), eventually_gt_atTop 0] with j hj hu hj'
  have h : kBlock a.fst (n j) = j := kBlock_at b j
  rw [sum_range_zero, add_zero, blockPrefix, h, ← corrected_eq_prefix _ _ _ hj'] at hj
  refine hj.trans ((mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [show (j:ℝ) ≤ n j by exact_mod_cast hn j]

/-- The term at digit length `j` in the expansion. -/
def jumpAt (j : ℕ) : ℚ :=
  ((a.fst.val : ℚ)^N a.fst.val j)⁻¹ *
    blockJump a.fst (blockDegree a) (blockMask σ a j) (blockMask σ a (j+1))
      ((a.fst.val : ℚ)^j)

/-- The jump series converges for every starting length, uniformly in the
sense that the same argument works for any binary ordering. -/
theorem block_expansion {k : ℕ} (hk : 0 < k) :
    HasSum (fun t => (jumpAt σ a (k+t) : ℂ))
      (family σ a - (prefixAt a.fst (blockDegree a) (blockMask σ a) k : ℂ)) := by
  let err (j : ℕ) := family σ a -
    (corrected a.fst (blockDegree a) (blockMask σ a) j : ℂ)
  have he : Summable err := summable_correction_error σ a
  have h (t : ℕ) : (jumpAt σ a (k+t) : ℂ) = err (k+t) - err (k+t+1) := by
    have hs : corrected a.fst (blockDegree a) (blockMask σ a) (k+t) + jumpAt σ a (k+t) =
        corrected a.fst (blockDegree a) (blockMask σ a) (k+t+1) := corrected_step _ _ _ _
    unfold err
    rw [← hs, Rat.cast_add]
    ring
  have h₁ : Summable (fun t => err (k+t)) :=
    he.comp_injective (fun _ _ hh => Nat.add_left_cancel hh)
  have h₂ : Summable (fun t => err (k+t+1)) :=
    he.comp_injective (fun _ _ hh => Nat.add_left_cancel (Nat.succ.inj hh))
  have hm : Summable (fun t => (jumpAt σ a (k+t) : ℂ)) := (h₁.sub h₂).congr (fun t => (h t).symm)
  rw [hm.hasSum_iff_tendsto_nat]
  have ht : Tendsto (fun n => err k - err (k+n)) atTop (𝓝 (err k)) := by
    simpa only [sub_zero] using h₁.tendsto_atTop_zero.const_sub (err k)
  rw [← corrected_eq_prefix _ _ _ hk]
  apply ht.congr'
  filter_upwards with n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, h, ← ih, ← Nat.add_assoc]
    abel

end Champernowne.Blocks
