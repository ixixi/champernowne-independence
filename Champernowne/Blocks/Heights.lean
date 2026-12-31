module

public import Champernowne.Blocks.Formula
public import Champernowne.Blocks.HeightTools

/-!
# Heights of the block shifts and rational factors

The estimates for the jump hold for arbitrary orderings on all large
scales. Thus they apply before passing to a subsequence of constant bits.
-/

@[expose] public noncomputable section

namespace Champernowne

open Filter NumberField OrbitProof Blocks

theorem kBlock_le (b : Base) (n : ℕ) : kBlock b n * b.val ^ kBlock b n ≤ n :=
  Nat.findGreatest_spec (P := fun k => k * b.val ^ k ≤ n) (Nat.zero_le n) (by simp)

theorem kBlock_tendsto (b : Base) : Tendsto (kBlock b) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop (k * b.val ^ k)] with n hn hn'
  exact Nat.le_findGreatest (P := fun k => k * b.val ^ k ≤ n) hn hn'

theorem kBlock_small (b : Base) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (kBlock b n : ℝ) ≤ ε * n := by
  obtain ⟨a, ha⟩ := exists_nat_gt (1 / ε)
  have ha' : 1 ≤ ε * a := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hε).mp ha).le
  filter_upwards [(kBlock_tendsto b).eventually_ge_atTop a] with n hn
  have he : kBlock b n * a ≤ n :=
    (Nat.mul_le_mul_left _ (hn.trans (Nat.lt_pow_self b.property).le)).trans (kBlock_le b n)
  calc
    _ ≤ (kBlock b n : ℝ) * (ε * a) := le_mul_of_one_le_right (by positivity) ha'
    _ = ε * ((kBlock b n : ℝ) * a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast he) hε.le

theorem N_shift_le (b : Base) (t : ℕ) :
    ∀ᶠ n in atTop, N b.val (kBlock b n + t) ≤ ((t+1) * b.val^t) * n := by
  filter_upwards [(kBlock_tendsto b).eventually_ge_atTop 1] with n hn
  exact digits_shift_le (by have := b.property; omega) hn (kBlock_le b n) t

theorem blockZ_unit (b : Base) (K : NumField) {m : ℕ} (hm : b.val ∣ m) :
    UnitSeq id K m (fun n => (blockZ b n : ℂ)) := by
  let : NumberField (⊥ : NumField) := {}
  simp only [blockZ, Rat.cast_pow, Rat.cast_natCast]
  have hb : UnitSeq id (⊥ : NumField) b.val (fun n => (b.val : ℂ) ^ kBlock b n) :=
    unitSeq_pow (natCast_mem _ _) (base_unit b) _ ⟨1, Eventually.of_forall fun n => by
      simpa only [one_mul, id_eq, kBlock] using
        (Nat.findGreatest_le (P := fun k => k * b.val ^ k ≤ n) n)⟩
  exact hb.mono bot_le hm

theorem blockU_unit (b : Base) (K : NumField) {m : ℕ} (hm : b.val ∣ m) (t : ℕ) :
    UnitSeq id K m (fun n => (blockU b n t : ℂ)) := by
  simp only [blockU, Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast]
  exact (digit_unit (j := kBlock b) b t
    (((kBlock_tendsto b).eventually_ge_atTop 1).mono fun n hn => ⟨hn, kBlock_le b n⟩)).mono
    bot_le hm

theorem blockZ_slow (b : Base) : Slow (blockZ b) :=
  small_power b.property (Eventually.of_forall (kBlock_le b))

theorem blockF_slow {A Z : ℕ → ℚ} (hA : Slow A) (hZ : Slow Z) (r : ℕ) :
    Slow (fun n => blockF (A n) (Z n) r) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero =>
      simp only [blockF]
      exact (hZ.sub (.const _)).inv
    | succ r =>
      simp only [blockF]
      apply Slow.div _ (hZ.sub (.const _))
      apply (hA.pow _).add
      apply Slow.sum Finset.univ
        (fun i : Fin (r+1) => fun n => ((r+1).choose i.val : ℚ) * blockF (A n) (Z n) i.val)
      exact fun i _ => (Slow.const _).mul (ih i.val i.isLt)

theorem blockRev_slow {A Z : ℕ → ℚ} (hA : Slow A) (hZ : Slow Z) :
    Slow (fun n => blockRev (A n) (Z n)) :=
  ((hA.sub (.const _)).div (hZ.sub (.const _))).sub
    ((Slow.const _).div ((hZ.sub (.const _)).pow 2))

theorem blockFront_slow (b : Base) (r : ℕ) (rev : ℕ → Bool) {Z : ℕ → ℚ} (hZ : Slow Z) :
    Slow (fun n => blockFront b r (rev n) (Z n)) := by
  have h := (Slow.const (b.val : ℚ)).mul hZ
  exact Slow.ite (fun n => rev n = true) (blockRev_slow h h) (blockF_slow hZ h r)

theorem blockBack_slow (b : Base) (r : ℕ) (rev : ℕ → Bool) {Z : ℕ → ℚ} (hZ : Slow Z) :
    Slow (fun n => blockBack b r (rev n) (Z n)) :=
  Slow.ite (fun n => rev n = true) (blockRev_slow (hZ.div (.const _)) hZ) (blockF_slow hZ hZ r)

theorem blockJ_slow {ι : Base → Type} (σ : (b : Base) → ι b → Mask) (a : Label ι) (t : ℕ) :
    Slow (fun n => blockJ σ a n t) := by
  have h := (Slow.const ((a.fst.val : ℚ)^t)).mul (blockZ_slow a.fst)
  exact (blockFront_slow a.fst (blockDegree a)
      (fun n => blockMask σ a (kBlock a.fst n + t + 1)) h).sub
    (blockBack_slow a.fst (blockDegree a) (fun n => blockMask σ a (kBlock a.fst n + t)) h)

theorem blockJ_small {ι : Base → Type} (σ : (b : Base) → ι b → Mask)
    (a : Label ι) (t : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, absLogHeight₁ (blockJ σ a n t : ℂ) ≤ ε * n :=
  (blockJ_slow σ a t).complex ε hε

end Champernowne
