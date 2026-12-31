module

public import Champernowne.Blocks.Basic

/-! # Absolute estimates for blocks and for the effect of a reversal -/

@[expose] public noncomputable section

namespace Champernowne.Ordering

open Filter Finset Topology

variable (b : Base)

def count (j : ℕ) : ℕ := b.val^(j+1) - b.val^j

lemma base_gt : 1 < b.val := b.property
lemma base_pos : 0 < b.val := Nat.lt_trans Nat.zero_lt_one (base_gt b)
lemma base_real : (1 : ℝ) < b.val := by exact_mod_cast base_gt b
lemma base_real_pos : (0 : ℝ) < b.val := by exact_mod_cast base_pos b

lemma pow_le_count (j : ℕ) : b.val^j ≤ count b j := by
  have h := Nat.mul_le_mul_left (b.val^j) b.property
  unfold count
  rw [pow_succ]
  omega

lemma count_pos (j : ℕ) : 0 < count b j :=
  lt_of_lt_of_le (pow_pos (base_pos b) _) (pow_le_count b j)

lemma count_add (j : ℕ) : count b j + b.val^j = b.val^(j+1) :=
  Nat.sub_add_cancel (Nat.pow_le_pow_right (base_pos b) (by omega))

lemma count_cast (j : ℕ) : (count b j : ℝ) + (b.val : ℝ)^j = (b.val : ℝ)^(j+1) := by
  exact_mod_cast count_add b j

lemma N_step (j : ℕ) : N b.val (j+1) = N b.val j + count b j * (j+1) :=
  N_succ _ _

lemma N_strict : StrictMono (N b.val) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [N_step]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (count_pos b j) (by omega))

lemma N_upper (j : ℕ) : N b.val j ≤ b.val^j * j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [N_step, ← count_add, Nat.add_mul]
    have h := Nat.mul_le_mul_left (b.val^j) (show j ≤ j+1 by omega)
    omega

lemma N_double (j : ℕ) : 2 * N b.val j ≤ N b.val (j+1) := by
  rw [N_step]
  have h := (N_upper b j).trans (Nat.mul_le_mul (pow_le_count b j) (show j ≤ j+1 by omega))
  omega

lemma N_gap (j L : ℕ) : 2^L * N b.val j ≤ N b.val (j+L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ', Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 2 ih).trans (N_double b (j+L))

/-- Place value before integer number `h` in the block of length `j+1`. -/
def place (j h : ℕ) : ℝ := 1 / (b.val : ℝ)^(N b.val j + h*(j+1))

def scale (j : ℕ) : ℝ := 1 / (b.val : ℝ)^N b.val j

lemma place_pos (j h : ℕ) : 0 < place b j h := by
  have := base_real_pos b
  unfold place
  positivity

lemma scale_pos (j : ℕ) : 0 < scale b j := by
  have := base_real_pos b
  unfold scale
  positivity

@[simp] lemma place_zero (j : ℕ) : place b j 0 = scale b j := by simp [place, scale]

@[simp] lemma place_end (j : ℕ) : place b j (count b j) = scale b (j+1) := by
  rw [scale, N_step]
  rfl

lemma place_succ (j h : ℕ) : place b j (h+1) * (b.val : ℝ)^(j+1) = place b j h := by
  have := base_real_pos b
  rw [place, place, Nat.succ_mul, ← Nat.add_assoc, pow_add]
  field_simp

lemma place_diff (j h : ℕ) :
    ((b.val : ℝ)^(j+1) - 1) * place b j (h+1) = place b j h - place b j (h+1) := by
  rw [sub_mul, one_mul, mul_comm, place_succ]

lemma place_telescope (j n : ℕ) :
    ∑ h ∈ range n, (place b j h - place b j (h+1)) = scale b j - place b j n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

lemma scale_tendsto : Tendsto (scale b) atTop (𝓝 0) := by
  simpa [show scale b = fun j => ((b.val : ℝ)^N b.val j)⁻¹ by ext; simp [scale], Function.comp_def, Pi.inv_def] using
    ((tendsto_pow_atTop_atTop_of_one_lt (base_real b)).comp
      (N_strict b).tendsto_atTop).inv_tendsto_atTop

lemma scale_antitone : Antitone (scale b) := by
  intro i j hij
  exact one_div_le_one_div_of_le (pow_pos (base_real_pos b) _)
    (pow_le_pow_right₀ (base_real b).le ((N_strict b).monotone hij))

lemma scale_hasSum (n : ℕ) :
    HasSum (fun i => scale b (i+n) - scale b (i+n+1)) (scale b n) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i =>
    sub_nonneg.mpr (scale_antitone b (Nat.le_succ (i+n)))) _).mpr
  have h (m : ℕ) :
      ∑ i ∈ range m, (scale b (i+n) - scale b (i+n+1)) = scale b n - scale b (m+n) := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih, Nat.succ_add]; ring
  simp_rw [h]
  simpa using tendsto_const_nhds (x := scale b n) |>.sub
    ((scale_tendsto b).comp (tendsto_add_atTop_nat n))

/-- Any block of digits stays between the two endpoint place values. -/
lemma weighted_abs_le (j : ℕ) (w : ℕ → ℝ)
    (hw : ∀ h < count b j, |w h| ≤ (b.val : ℝ)^(j+1) - 1) :
    |∑ h ∈ range (count b j), w h * place b j (h+1)| ≤ scale b j - scale b (j+1) := by
  rw [← place_end, ← place_telescope]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun h hh => ?_)
  rw [abs_mul, abs_of_pos (place_pos b _ _), ← place_diff]
  exact mul_le_mul_of_nonneg_right (hw h (mem_range.mp hh)) (place_pos b _ _).le

lemma moment_one_bound (j : ℕ) :
    |momentBlock b.val 1 j| ≤ scale b j - scale b (j+1) := by
  have h := weighted_abs_le b j (fun h => (b.val : ℝ)^j + h) (by
    intro i hi
    rw [abs_of_nonneg (by positivity), le_sub_iff_add_le]
    have : b.val^j + i + 1 ≤ b.val^(j+1) := by have := count_add b j; omega
    exact_mod_cast this)
  simpa only [momentBlock, pow_one, count, place, mul_one_div] using h

lemma moment_zero_bound (j : ℕ) :
    |momentBlock b.val 0 j| ≤ scale b j - scale b (j+1) := by
  have h := weighted_abs_le b j (fun _ => 1) (by
    intro i _
    rw [abs_one, le_sub_iff_add_le]
    have : 1+1 ≤ b.val^(j+1) := Nat.one_lt_pow (by omega) (base_gt b)
    exact_mod_cast this)
  simpa only [momentBlock, pow_zero, count, place, one_mul] using h

def weight (j h : ℕ) : ℝ := (count b j : ℝ) - 1 - 2 * h

lemma change_eq (j : ℕ) :
    changeBlock b.val j = ∑ h ∈ range (count b j), weight b j h * place b j (h+1) := by
  simp only [changeBlock, weight, place, mul_one_div, count]

lemma weight_bound (j h : ℕ) (hh : h < count b j) :
    |weight b j h| ≤ (b.val : ℝ)^(j+1) - 1 := by
  have h₁ : (h : ℝ) + 1 ≤ count b j := by exact_mod_cast hh
  have h₂ : (0 : ℝ) ≤ b.val^j := by positivity
  have h₃ := count_cast b j
  have h₄ := Nat.cast_nonneg (α := ℝ) h
  unfold weight
  rw [abs_le]
  constructor <;> linarith

lemma change_bound (j : ℕ) :
    |changeBlock b.val j| ≤ scale b j - scale b (j+1) := by
  rw [change_eq]
  exact weighted_abs_le b j _ (weight_bound b j)

lemma summable_diff : Summable (fun i => scale b i - scale b (i+1)) := by
  simpa only [Nat.add_zero] using (scale_hasSum b 0).summable

lemma moment_one_summable : Summable (momentBlock b.val 1) :=
  Summable.of_norm_bounded (summable_diff b) (by simpa [Real.norm_eq_abs] using moment_one_bound b)

lemma moment_zero_summable : Summable (momentBlock b.val 0) :=
  Summable.of_norm_bounded (summable_diff b) (by simpa [Real.norm_eq_abs] using moment_zero_bound b)

lemma change_summable : Summable (changeBlock b.val) :=
  Summable.of_norm_bounded (summable_diff b) (by simpa [Real.norm_eq_abs] using change_bound b)

lemma masked_summable (σ : Mask) :
    Summable (fun j => if σ (j+1) then changeBlock b.val j else 0) := by
  apply Summable.of_norm_bounded (change_summable b).abs
  intro j
  simp only [Real.norm_eq_abs]
  split <;> simp [abs_nonneg]

/-- Except for its first integer, the entire block has at most the place
value after that integer. -/
lemma change_first (j : ℕ) :
    |changeBlock b.val j - weight b j 0 * place b j 1| ≤ place b j 1 := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (count_pos b j).ne'
  rw [change_eq, hm, sum_range_succ', add_sub_cancel_right]
  have htel : ∑ h ∈ range m, (place b j (h+1) - place b j (h+1+1)) =
      place b j 1 - place b j (m+1) := by
    have h := place_telescope b j (m+1)
    rw [sum_range_succ', place_zero] at h
    linarith
  calc
    _ ≤ ∑ h ∈ range m, |weight b j (h+1) * place b j (h+1+1)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ h ∈ range m, (place b j (h+1) - place b j (h+1+1)) := by
      apply sum_le_sum
      intro h hh
      rw [abs_mul, abs_of_pos (place_pos b _ _), ← place_diff]
      have := mem_range.mp hh
      exact mul_le_mul_of_nonneg_right (weight_bound b j _ (by omega)) (place_pos b _ _).le
    _ ≤ _ := by rw [htel]; exact sub_le_self _ (place_pos b _ _).le

lemma change_normalized (j : ℕ) :
    |changeBlock b.val j / scale b j - (1 - (b.val : ℝ)⁻¹)| ≤
      2 / (b.val : ℝ)^(j+1) := by
  have hs := scale_pos b j
  have hp := place_pos b j 1
  have hbp := base_real_pos b
  have hh := place_succ b j 0
  rw [place_zero] at hh
  have hw : weight b j 0 * place b j 1 =
      (1 - (b.val : ℝ)⁻¹) * scale b j - place b j 1 := by
    rw [← hh, weight, eq_sub_of_add_eq (count_cast b j), pow_succ]
    field_simp
    ring
  have h := change_first b j
  rw [hw, abs_le] at h
  rw [div_sub' hs.ne', abs_div, abs_of_pos hs, div_le_iff₀ hs]
  rw [show 2 / (b.val : ℝ)^(j+1) * scale b j = 2 * place b j 1 by
    rw [← hh]; field_simp]
  rw [abs_le]
  constructor <;> linarith

theorem change_limit : Tendsto (fun j => changeBlock b.val j / scale b j) atTop
    (𝓝 (1 - (b.val : ℝ)⁻¹)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hz : Tendsto (fun j : ℕ => 2 / (b.val : ℝ)^(j+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt (base_real b)).comp
      (tendsto_add_atTop_nat 1))
  exact squeeze_zero (fun _ => dist_nonneg) (fun j => by
    rw [Real.dist_eq]; exact change_normalized b j) hz

theorem change_dominates (C : ℝ) : ∀ᶠ j in atTop, C * scale b (j+1) < changeBlock b.val j := by
  have h₀ := base_real b
  have h₁ : 0 < 1 - (b.val : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ h₀)
  have h₂ : Tendsto (fun j : ℕ => C / (b.val : ℝ)^(count b j*(j+1))) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    apply (tendsto_pow_atTop_atTop_of_one_lt h₀).comp
    apply tendsto_atTop_mono _ tendsto_id
    intro j
    simp only [id_eq]
    exact le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (count_pos b j))
  filter_upwards [h₂.eventually_lt (change_limit b) h₁] with j hj
  have h := (lt_div_iff₀ (scale_pos b j)).mp hj
  rw [scale, N_step, pow_add]
  rw [scale] at h
  simpa only [div_eq_mul_inv, mul_inv_rev, one_mul, mul_assoc] using h

end Champernowne.Ordering
