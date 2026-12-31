module

public import Champernowne.Order.Variance

/-! # Frequencies in prefixes of arbitrary length -/

@[expose] public noncomputable section
namespace Champernowne.Ordering

open Filter Finset Digits Topology

variable {b : Base} {h : ℕ}

/-- Frequency uses the first `M` starting positions, including overlaps. -/
def NormalWord (b : Base) (w : ℕ → Fin b.val) : Prop :=
  ∀ (h : ℕ), 0 < h → ∀ u : Word b h, Tendsto
    (fun M : ℕ => (((range M).filter (fun i => window w h i = u)).card : ℝ) / M)
    atTop (𝓝 (mean b h))

/-- The canonical fractional expansion is normal in the indicated base. -/
def Normal (b : Base) (x : ℝ) : Prop := NormalWord b (digit b x)

/-- Starting position of slot `i` among the integers of width `j+1`. -/
def start (b : Base) (j i : ℕ) : ℕ := N b.val j + i*(j+1)

def slot (b : Base) (w : ℕ → Fin b.val) (j i : ℕ) : Word b (j+1) :=
  window w (j+1) (start b j i)

/-- The block words may appear in any order.  Leading zeros are even allowed
if the number of distinct words is unchanged. -/
def DistinctBlocks (b : Base) (w : ℕ → Fin b.val) : Prop :=
  ∀ j, Set.InjOn (slot b w j) ↑(range (count b j))

variable (u : Word b h) (w : ℕ → Fin b.val)

/-- Discrepancy for a segment of the sequence of starting positions. -/
def discrepancy (a m : ℕ) : ℝ := ∑ i ∈ range m, centered u (window w h (a+i))

lemma discrepancy_zero (m : ℕ) : discrepancy u w 0 m =
    (((range m).filter (fun i => window w h i = u)).card : ℝ) - m * mean b h := by
  simp only [discrepancy, zero_add, centered, sum_sub_distrib, sum_boole, sum_const, card_range,
    nsmul_eq_mul]

lemma discrepancy_add (a k l : ℕ) :
    discrepancy u w a (k+l) = discrepancy u w a k + discrepancy u w (a+k) l := by
  simp only [discrepancy, sum_range_add, Nat.add_assoc]

lemma discrepancy_length (a m : ℕ) : |discrepancy u w a m| ≤ m := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum (s := range m) (fun i _ => centered_abs u (window w h (a+i)))

lemma discrepancy_split (a k j : ℕ) :
    discrepancy u w a (k*j) = ∑ i ∈ range k, discrepancy u w (a+i*j) j := by
  induction k with
  | zero => simp [discrepancy]
  | succ k ih => rw [Nat.succ_mul, discrepancy_add, ih, sum_range_succ]

lemma discrepancy_boundary (a j : ℕ) :
    |discrepancy u w a j| ≤ |deviation u (window w j a)| + h := by
  have hh : |discrepancy u w a j - deviation u (window w j a)| ≤ h := by
    rw [discrepancy,deviation,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hs : ((range j).filter (fun i => ¬i+h ≤ j)).card ≤ h := by
      apply le_trans (card_le_card (t := Ico (j-h) j) ?_)
      · rw [Nat.card_Ico]; omega
      intro i hi
      simp only [mem_filter,mem_range,mem_Ico] at hi ⊢
      omega
    calc
      _ ≤ ∑ i ∈ range j, if ¬i+h ≤ j then (1 : ℝ) else 0 := by
        apply sum_le_sum
        intro i _
        by_cases hi : i+h ≤ j
        · have he : window w h (a+i) = window w j a ∘ subword (b := b) i hi := by
            funext k
            exact congrArg w (Nat.add_assoc a i k.val)
          simp [interior,hi,he]
        · simpa [interior,hi] using centered_abs u (window w h (a+i))
      _ ≤ _ := by rw [sum_boole]; exact_mod_cast hs
  linarith [abs_sub_abs_le_abs_sub (discrepancy u w a j) (deviation u (window w j a))]

variable {w} {δ : ℝ}

def cost (h : ℕ) (δ : ℝ) : ℝ := 2*((2*h+1)/δ) + h + 1

lemma cost_pos (h : ℕ) (hδ : 0 < δ) : 0 < cost h δ := by unfold cost; positivity

/-- Error for a prefix of a block, including any incomplete last integer. -/
lemma block_discrepancy (hw : DistinctBlocks b w) (hδ : 0 < δ) (j m : ℕ)
    (hm : m ≤ count b j * (j+1)) :
    |discrepancy u w (N b.val j) m| ≤ δ * m + cost h δ * count b j := by
  let k := m / (j+1)
  let r := m % (j+1)
  have hk : k ≤ count b j := Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hm)
  have hr : r ≤ count b j := (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos j))).trans
    ((Nat.lt_pow_self (base_gt b)).le.trans (pow_le_count b j))
  have hm' : m = k*(j+1) + r := (Nat.div_add_mod' m (j+1)).symm
  have hinj : Set.InjOn (slot b w j) ↑(range k) :=
    (hw j).mono (Finset.coe_subset.mpr (range_mono hk))
  have hdev := selected_deviations u _ hinj (Nat.succ_pos j) hδ
  have hb : (b.val : ℝ)^(j+1) ≤ 2 * count b j := by
    have h₁ := count_add b j
    have h₂ := pow_le_count b j
    exact_mod_cast (show b.val^(j+1) ≤ 2 * count b j by omega)
  have h₁ : |discrepancy u w (N b.val j) (k*(j+1))| ≤
      (∑ i ∈ range k, |deviation u (slot b w j i)|) + k * (h : ℝ) := by
    rw [discrepancy_split]
    apply (abs_sum_le_sum_abs _ _).trans
    simpa only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,slot,start] using
      sum_le_sum (s := range k) (fun i _ => discrepancy_boundary u w (start b j i) (j+1))
  have h₂ := discrepancy_length u w (N b.val j + k*(j+1)) r
  have hk' : (k : ℝ) ≤ count b j := by exact_mod_cast hk
  have hr' : (r : ℝ) ≤ count b j := by exact_mod_cast hr
  have hm'' : ((j+1 : ℕ) : ℝ) * k ≤ m := by
    exact_mod_cast (show (j+1)*k ≤ m by rw [Nat.mul_comm]; omega)
  rw [show discrepancy u w (N b.val j) m = _ from
    congrArg (discrepancy u w (N b.val j)) hm', discrepancy_add]
  apply (abs_add_le _ _).trans
  unfold cost
  linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ (2*h+1 : ℝ)/δ by positivity),
    mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg h : (0 : ℝ) ≤ h),
    mul_le_mul_of_nonneg_left hm'' hδ.le]

lemma prefix_discrepancy (hw : DistinctBlocks b w) (hδ : 0 < δ) (j : ℕ) :
    |discrepancy u w 0 (N b.val j)| ≤ δ * N b.val j + cost h δ * (b.val : ℝ)^j := by
  induction j with
  | zero => simpa [discrepancy] using (cost_pos h hδ).le
  | succ j ih =>
    rw [N_step, discrepancy_add,zero_add, Nat.cast_add, ← count_cast]
    exact (abs_add_le _ _).trans ((add_le_add ih
      (block_discrepancy u hw hδ j _ le_rfl)).trans (le_of_eq (by ring)))

lemma prefix_between (hw : DistinctBlocks b w) (hδ : 0 < δ) {j M : ℕ}
    (hl : N b.val j ≤ M) (hu : M ≤ N b.val (j+1)) :
    |discrepancy u w 0 M| ≤ δ * M + cost h δ * (b.val : ℝ)^(j+1) := by
  have hm : M - N b.val j ≤ count b j * (j+1) := by rw [N_step] at hu; omega
  have hd := block_discrepancy u hw hδ j _ hm
  have he := discrepancy_add u w 0 (N b.val j) (M - N b.val j)
  rw [Nat.add_sub_of_le hl, zero_add] at he
  rw [he, ← count_cast]
  apply (abs_add_le _ _).trans
  rw [Nat.cast_sub hl] at hd
  linarith [prefix_discrepancy u hw hδ j]

lemma enclosing_block (b : Base) (M : ℕ) :
    ∃ j, N b.val j ≤ M ∧ M < N b.val (j+1) := by
  have h : ∃ j, M < N b.val j := ((N_strict b).tendsto_atTop.eventually
    (eventually_gt_atTop M)).exists
  have hs := Nat.find_spec h
  cases he : Nat.find h with
  | zero => rw [he,N_zero] at hs; omega
  | succ j =>
    refine ⟨j, le_of_not_gt (Nat.find_min h (by omega)), ?_⟩
    rwa [he] at hs

lemma N_lower (b : Base) (j : ℕ) :
    b.val^j * (j+1) ≤ N b.val (j+1) := by
  rw [N_step]
  exact le_trans (Nat.mul_le_mul_right _ (pow_le_count b j)) (Nat.le_add_left _ _)

lemma discrepancy_small (hw : DistinctBlocks b w) (hδ : 0 < δ) :
    ∀ᶠ M in atTop, |discrepancy u w 0 M| < (δ+δ)*M := by
  obtain ⟨q,hq⟩ := exists_nat_gt (cost h δ * (b.val : ℝ)^2 / δ)
  filter_upwards [eventually_ge_atTop (N b.val (q+1))] with M hM
  obtain ⟨j,hl,hu⟩ := enclosing_block b M
  have hj : q+1 < j+1 := (N_strict b).lt_iff_lt.mp (lt_of_le_of_lt hM hu)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have h₁ : cost h δ * (b.val : ℝ)^2 < (k+1 : ℝ) * δ := by
    apply lt_of_lt_of_le ((div_lt_iff₀ hδ).mp hq)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show q ≤ k+1 by omega)) hδ.le
  have h₂ : (b.val : ℝ)^k * (k+1 : ℝ) ≤ M := by
    exact_mod_cast (N_lower b k).trans hl
  apply lt_of_le_of_lt (prefix_between u hw hδ hl hu.le)
  rw [add_mul, add_lt_add_iff_left, show k+1+1 = k+2 from rfl, pow_add]
  linarith [mul_lt_mul_of_pos_left h₁ (pow_pos (base_real_pos b) k),
    mul_le_mul_of_nonneg_left h₂ hδ.le]

/-- The normality argument applies to any permutation within each width. -/
theorem DistinctBlocks.normal (hw : DistinctBlocks b w) : NormalWord b w := by
  intro h _ u
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [discrepancy_small u hw (show 0 < ε/2 by linarith),
    eventually_gt_atTop 0] with M hm hM
  have hp : 0 < (M : ℝ) := by exact_mod_cast hM
  rw [Real.dist_eq, div_sub' hp.ne', abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  rw [discrepancy_zero, add_halves] at hm
  exact hm

end Champernowne.Ordering
