module

public import Champernowne.Blocks.Identification

/-!
# Individual digit lengths and grouped moments
-/

@[expose] public noncomputable section
namespace Champernowne

open Filter Finset Topology

/-- Number of digits needed for the positive integers through `m`. -/
def digitTotal (b : Base) (m : ℕ) : ℕ :=
  ∑ i ∈ range m, (Nat.digits b.val (i+1)).length

private theorem base_pow_pos (b : Base) (j : ℕ) : 0 < b.val^j :=
  pow_pos (by have := b.property; omega) _

private theorem digitTotal_step (b : Base) (j h : ℕ) (hh : h ≤ b.val^(j+1) - b.val^j) :
    digitTotal b (b.val^j - 1 + h) = digitTotal b (b.val^j-1) + h * (j+1) := by
  have hp := base_pow_pos b j
  unfold digitTotal
  rw [sum_range_add]
  congr 1
  calc
    _ = ∑ _i ∈ range h, (j+1) := by
      refine sum_congr rfl (fun i hi => ?_)
      rw [mem_range] at hi
      rw [Nat.length_digits _ _ b.property (by omega),
        Nat.log_eq_of_pow_le_of_lt_pow (m := j) (by omega) (by omega)]
    _ = _ := by simp

private theorem block_end (b : Base) (j : ℕ) : b.val^(j+1)-1 =
    b.val^j - 1 + (b.val^(j+1)-b.val^j) := by
  have h := Nat.pow_le_pow_right (by have := b.property; omega : 0 < b.val) (show j ≤ j+1 by omega)
  have := base_pow_pos b j
  omega

theorem digitTotal_through (b : Base) (j : ℕ) : digitTotal b (b.val^j - 1) = N b.val j := by
  induction j with
  | zero => simp [digitTotal]
  | succ j ih =>
    rw [block_end, digitTotal_step _ _ _ le_rfl, ih, N_succ]

theorem digitTotal_block (b : Base) (j h : ℕ) (hh : h < b.val^(j+1) - b.val^j) :
    digitTotal b (b.val^j + h) = N b.val j + (h+1)*(j+1) := by
  have he := digitTotal_step b j (h+1) hh
  rw [digitTotal_through, show b.val^j - 1 + (h+1) = b.val^j + h by
    have := base_pow_pos b j; omega] at he
  exact he

def momentTerm (b : Base) (r i : ℕ) : ℝ :=
  ((i+1 : ℕ) : ℝ)^r / (b.val : ℝ) ^ digitTotal b (i+1)

theorem moment_partial (b : Base) (r j : ℕ) :
    ∑ i ∈ range (b.val^j - 1), momentTerm b r i =
      ∑ i ∈ range j, momentBlock b.val r i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [block_end, sum_range_add, ih, sum_range_succ, momentBlock]
    congr 1
    refine sum_congr rfl (fun h hh => ?_)
    rw [momentTerm, show b.val^j - 1 + h + 1 = b.val^j + h by
      have := base_pow_pos b j; omega, digitTotal_block b j h (mem_range.mp hh)]
    push_cast
    rfl

theorem moment_hasSum (b : Base) (r : ℕ) :
    HasSum (momentTerm b r) (∑' j, momentBlock b.val r j) := by
  have hp : ∀ i, 0 ≤ momentTerm b r i := fun i => by unfold momentTerm; positivity
  have hm : Monotone (fun n => ∑ i ∈ range n, momentTerm b r i) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (hp n)
  have ht : Tendsto (fun j : ℕ => b.val^j - 1) atTop atTop :=
    tendsto_atTop_mono (fun j => by simp only [id_eq]; have := Nat.lt_pow_self (n := j) b.property; omega) tendsto_id
  rw [hasSum_iff_tendsto_nat_of_nonneg hp, tendsto_iff_tendsto_subseq_of_monotone hm ht]
  simpa only [Function.comp_def, moment_partial] using
    (summable_momentBlock b r).hasSum.tendsto_sum_nat

/-- The block definition agrees with summing over individual positive integers. -/
theorem moment_eq_tsum (b : Base) (r : ℕ) :
    moment b r = ((∑' i : ℕ, ((i+1 : ℕ) : ℝ)^r /
      (b.val : ℝ)^digitTotal b (i+1) : ℝ) : ℂ) := by
  unfold moment
  exact congrArg Complex.ofReal (moment_hasSum b r).tsum_eq.symm

end Champernowne
