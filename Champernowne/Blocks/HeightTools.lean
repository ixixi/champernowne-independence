module

public import Champernowne.Blocks.Basic
public import Champernowne.Core.Height

/-!
# Heights of powers at a block cutoff

All estimates use the full sequence of integer scales. In particular the
sublinear height bounds do not require a choice of limiting block weights.
-/

@[expose] public noncomputable section

namespace Champernowne.Blocks

open Filter NumberField OrbitProof OAI.NumberTheory.Transcendence.Arith

/-- A rational sequence of sublinear absolute logarithmic height. -/
def Slow (q : ℕ → ℚ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, height (q n) ≤ ε * n

theorem height_rat (q : ℚ) : absLogHeight₁ (q : ℂ) = height q := by
  rw [absLogHeight_eq _ (by exact_mod_cast isIntegral_algebraMap)]
  exact height_map (algebraMap ℚ ℂ) q

namespace Slow

variable {f g : ℕ → ℚ}

theorem complex (hf : Slow f) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, absLogHeight₁ (f n : ℂ) ≤ ε * n := by
  simpa only [height_rat] using hf ε hε

theorem const (a : ℚ) : Slow (fun _ => a) := by
  intro ε hε
  exact (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop _

theorem op (hf : Slow f) (hg : Slow g) (p : ℚ → ℚ → ℚ) (c : ℝ)
    (hp : ∀ x y, height (p x y) ≤ c + (height x + height y)) :
    Slow (fun n => p (f n) (g n)) := by
  intro ε hε
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop (show 0 < ε / 3 by positivity)
  filter_upwards [hf (ε/3) (by positivity), hg (ε/3) (by positivity),
    ht.eventually_ge_atTop c] with n hn hn' hc
  change c ≤ ε/3 * n at hc
  exact (hp _ _).trans (by linarith)

theorem add (hf : Slow f) (hg : Slow g) : Slow (fun n => f n + g n) :=
  hf.op hg (· + ·) (Real.log 2) height_add_le

theorem sub (hf : Slow f) (hg : Slow g) : Slow (fun n => f n - g n) :=
  hf.op hg (· - ·) (Real.log 2) height_sub_le

theorem mul (hf : Slow f) (hg : Slow g) : Slow (fun n => f n * g n) :=
  hf.op hg (· * ·) 0 (by simpa using (height_mul_le (K := ℚ)))

theorem div (hf : Slow f) (hg : Slow g) : Slow (fun n => f n / g n) :=
  hf.op hg (· / ·) 0 (by simpa using (height_div_le (K := ℚ)))

theorem neg (hf : Slow f) : Slow (fun n => -f n) := by
  simpa only [Slow, height_neg] using hf

theorem inv (hf : Slow f) : Slow (fun n => (f n)⁻¹) := by
  simpa only [Slow, height_inv] using hf

theorem pow (hf : Slow f) (m : ℕ) : Slow (fun n => f n ^ m) := by
  induction m with
  | zero => simpa using const 1
  | succ m ih => simpa only [pow_succ] using ih.mul hf

theorem ite (p : ℕ → Prop) [DecidablePred p] (hf : Slow f) (hg : Slow g) :
    Slow (fun n => if p n then f n else g n) := by
  intro ε hε
  filter_upwards [hf ε hε, hg ε hε] with n hn hn'
  split <;> assumption

theorem sum {ι : Type} (s : Finset ι) (a : ι → ℕ → ℚ)
    (ha : ∀ i ∈ s, Slow (a i)) : Slow (fun n => ∑ i ∈ s, a i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

theorem eval (hf : Slow f) (P : Polynomial ℚ) : Slow (fun n => P.eval (f n)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial i c =>
    simpa only [Polynomial.eval_monomial] using (const c).mul (hf.pow i)

end Slow

theorem digits_le (b j : ℕ) (hb : 1 ≤ b) : N b j ≤ j * b ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [N_succ]
    have h := Nat.pow_le_pow_right hb (show j ≤ j+1 by omega)
    calc
      _ ≤ b ^ j * (j+1) + (b ^ (j+1) - b ^ j) * (j+1) :=
        Nat.add_le_add_right (ih.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega))) _
      _ = _ := by rw [← add_mul, Nat.add_sub_of_le h, mul_comm]

theorem digits_shift_le {b j n : ℕ} (hb : 1 ≤ b) (hj : 0 < j) (hn : j * b ^ j ≤ n)
    (t : ℕ) : N b (j+t) ≤ ((t+1) * b^t) * n := by
  refine (digits_le _ _ hb).trans ?_
  calc
    _ ≤ ((t+1)*j) * b^(j+t) := Nat.mul_le_mul_right _ (by
      rw [add_mul, one_mul, add_comm]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right t hj) j)
    _ = ((t+1) * b^t) * (j*b^j) := by rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hn

theorem small_power {b : ℕ} (hb : 1 < b) {j : ℕ → ℕ}
    (hj : ∀ᶠ n in atTop, j n * b ^ j n ≤ n) :
    Slow (fun n => (b : ℚ) ^ j n) := by
  intro ε hε
  obtain ⟨a, ha⟩ := exists_nat_gt (height (b : ℚ) / ε)
  have ha' : height (b : ℚ) ≤ ε * a := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hε).mp ha).le
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop hε
  filter_upwards [hj, ht.eventually_ge_atTop ((a : ℝ) * height (b : ℚ))] with n hn hn'
  rw [height_pow]
  rcases le_total (j n) a with h|h
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (height_nonneg _)).trans hn'
  · have h' : j n * a ≤ n :=
      (Nat.mul_le_mul_left _ (h.trans (Nat.lt_pow_self hb).le)).trans hn
    calc
      _ ≤ (j n : ℝ) * (ε * a) := mul_le_mul_of_nonneg_left ha' (by positivity)
      _ = ε * ((j n : ℝ) * a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast h') hε.le

theorem base_unit (b : Base) : IsAuxUnit b.val (b.val : ℂ) := by
  have hb : (b.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := b.property; omega)
  refine ⟨hb, 1, ?_, ?_⟩
  · rw [pow_one]
    exact (isIntegral_natCast (R := ℤ) _).mul (isIntegral_natCast _)
  · rw [pow_one, mul_inv_cancel₀ hb]
    exact isIntegral_one

theorem base_unit_inv (b : Base) : IsAuxUnit b.val (b.val : ℂ)⁻¹ := by
  obtain ⟨h, a, ha, ha'⟩ := base_unit b
  exact ⟨inv_ne_zero h, a, ha', by simpa using ha⟩

theorem digit_unit {j : ℕ → ℕ} (b : Base) (t : ℕ)
    (hj : ∀ᶠ n in atTop, 0 < j n ∧ j n * b.val ^ j n ≤ n) :
    UnitSeq id (⊥ : NumField) b.val (fun n => ((b.val : ℂ) ^ N b.val (j n + t))⁻¹) := by
  simp only [← inv_pow]
  let : NumberField (⊥ : NumField) := {}
  exact unitSeq_pow (inv_mem (natCast_mem _ _)) (base_unit_inv b) _
    ⟨(t+1) * b.val^t, hj.mono fun _ h =>
      digits_shift_le (by have := b.property; omega) h.1 h.2 t⟩

end Champernowne.Blocks
