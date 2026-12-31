module

public import Champernowne.Blocks.Germs

/-!
# First possible coincidence of poles
-/

@[expose] public noncomputable section
namespace Champernowne.Blocks

open Filter

variable {F : Ultrafilter ℕ} {M : ℕ → ℕ} {K : NumField}
variable (hM : Tendsto M (F : Filter ℕ) atTop)

theorem collision_weight {b c : Base} {t s : ℕ}
    (h : (c.val : SeqField F K)^s * Z F K M c = (b.val : SeqField F K)^t * Z F K M b) :
    wt hM c s = wt hM b t := by
  rw [Z_at, Z_at] at h
  apply tendsto_nhds_unique_of_eventuallyEq (wt_comparison hM c s) (wt_comparison hM b t)
  filter_upwards [Germ.coe_eq.mp h] with n he
  have h' : c.val^(kBlock c (M n)+s) = b.val^(kBlock b (M n)+t) := by exact_mod_cast he
  rw [show (c.val : ℝ)^(kBlock c (M n)+s) = (b.val : ℝ)^(kBlock b (M n)+t)
    by exact_mod_cast h']

theorem wt_succ (b : Base) (t : ℕ) : wt hM b (t+1) = b.val * wt hM b t := by
  unfold wt
  rw [pow_succ]
  ring

/-- Neither of the two possible denominators of a smaller base can vanish.
For the chosen base the front denominator vanishes precisely at the chosen
index. The other possibility has weight larger by an unbounded amount. -/
theorem first_collision (K : NumField) (b c : Base) (hc : c ≤ b) (g : ℝ) :
    ∀ᶠ t in atTop, ∀ s, wt hM c s ≤ g + wt hM b t →
      (c.val : SeqField F K)^s * Z F K M c ≠ (b.val : SeqField F K)^(t+1) * Z F K M b ∧
      ((c.val : SeqField F K)^(s+1) * Z F K M c = (b.val : SeqField F K)^(t+1) * Z F K M b →
        c = b ∧ s = t) := by
  filter_upwards [(wt_tendsto hM b).eventually_gt_atTop g,
    (wt_tendsto hM b).eventually_gt_atTop ((c.val : ℝ)*g)] with t ht hu
  intro s hs
  have hb : (2:ℝ) ≤ b.val := by exact_mod_cast b.property
  have hpos := wt_pos hM b t
  constructor
  · intro he
    have h := collision_weight hM he
    rw [wt_succ] at h
    nlinarith
  · intro he
    rcases hc.eq_or_lt with h|h
    · subst c
      exact ⟨rfl, Nat.succ.inj (Z_at_injective K F M b he)⟩
    have h' : (c.val : ℝ)+1 ≤ b.val := by exact_mod_cast (show c.val + 1 ≤ b.val from h)
    have hh := collision_weight hM he
    rw [wt_succ, wt_succ] at hh
    have h'' := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) c.val)
    nlinarith

end Champernowne.Blocks
