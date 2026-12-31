module

public import Champernowne.Blocks.Germs
public import Champernowne.Blocks.Remainder

/-!
# Numerical interpretation of a finite tail
-/

@[expose] public noncomputable section
namespace Champernowne.Blocks

open Filter Topology

variable (F : Ultrafilter ℕ) (K : NumField)

private def Q : (ℕ → ℚ) →+* SeqField F K :=
  (Germ.coeRingHom (F : Filter ℕ)).comp (RingHom.pi (fun n =>
    (Rat.castHom K).comp (Pi.evalRingHom _ n)))

private theorem Q_def (f : ℕ → ℚ) :
    Q F K f = ((fun n => (f n : K)) : SeqField F K) := rfl

private theorem Q_div (f g : ℕ → ℚ) :
    Q F K (f/g) = Q F K f / Q F K g := by
  simp only [Q_def, Pi.div_apply, Rat.cast_div]
  rfl

private theorem Q_inv (f : ℕ → ℚ) :
    Q F K f⁻¹ = (Q F K f)⁻¹ := by
  simp only [Q_def, Pi.inv_apply, Rat.cast_inv]
  rfl

private theorem Q_blockF (A Z : ℕ → ℚ) (r : ℕ) :
    Q F K (fun n => blockF (A n) (Z n) r) = blockF (Q F K A) (Q F K Z) r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero =>
      simp only [blockF]
      change Q F K (Z-1)⁻¹ = _
      rw [Q_inv, map_sub, map_one]
    | succ r =>
      simp only [blockF]
      let f : Fin (r+1) → ℕ → ℚ := fun i n => blockF (A n) (Z n) i
      have h (i : Fin (r+1)) : Q F K (f i) = blockF (Q F K A) (Q F K Z) i := ih _ i.isLt
      have he : (fun n => A n ^ (r+1) + ∑ i : Fin (r+1), ((r+1).choose i : ℚ) * f i n) =
          A^(r+1) + ∑ i : Fin (r+1), (((r+1).choose i : ℕ) : ℕ → ℚ) * f i := by
        funext n
        simp [Finset.sum_apply]
      change Q F K ((fun n => A n ^ (r+1) + ∑ i : Fin (r+1), ((r+1).choose i : ℚ) * f i n) / (Z-1)) = _
      rw [he]
      change Q F K ((A^(r+1) + ∑ i : Fin (r+1), (((r+1).choose i : ℕ) : ℕ → ℚ) * f i)
        / (Z-1)) = _
      simp only [Q_div, map_sub, map_one, map_add, map_pow, map_sum, map_mul, map_natCast, h]

private theorem Q_blockRev (A Z : ℕ → ℚ) :
    Q F K (fun n => blockRev (A n) (Z n)) = blockRev (Q F K A) (Q F K Z) := by
  change Q F K ((A-1)/(Z-1) - 1/(Z-1)^2) = _
  simp only [blockRev, map_sub, Q_div, map_one, map_pow]

private theorem Q_jump (b : Base) (r : ℕ) (prev next : Bool) (Z : ℕ → ℚ) :
    Q F K (fun n => blockJump b r prev next (Z n)) = blockJump b r prev next (Q F K Z) := by
  have front : Q F K (fun n => blockFront b r next (Z n)) = blockFront b r next (Q F K Z) := by
    cases next
    · simpa only [blockFront, Bool.false_eq_true, ite_false, map_mul, map_natCast,
        Pi.mul_apply, Pi.natCast_apply] using
        Q_blockF F K Z (b.val * Z) r
    · simpa only [blockFront, ite_true, map_mul, map_natCast, Pi.mul_apply, Pi.natCast_apply] using
        Q_blockRev F K (b.val * Z) (b.val * Z)
  have back : Q F K (fun n => blockBack b r prev (Z n)) = blockBack b r prev (Q F K Z) := by
    cases prev
    · exact Q_blockF F K Z Z r
    · simpa only [blockBack, ite_true, Q_div, map_natCast] using! Q_blockRev F K (Z / b.val) Z
  change Q F K ((fun n => blockFront b r next (Z n)) - (fun n => blockBack b r prev (Z n))) = _
  rw [map_sub, front, back, blockJump]

variable {ι : Base → Type}

theorem jump_eq (M : ℕ → ℕ) (σ : (b : Base) → ι b → Mask) (a : Label ι) (s : ℕ) :
    jump F K M σ a s = ((fun n => (blockJ σ a (M n) s : K)) : SeqField F K) := by
  let z : ℕ → ℚ := fun n => blockZ a.fst (M n)
  have he := Q_jump F K a.fst (blockDegree a) (bit F M σ a s) (bit F M σ a (s+1))
    ((a.fst.val : ℕ → ℚ)^s * z)
  rw [map_mul, map_pow, map_natCast, Q_def, Q_def] at he
  unfold jump
  refine he.symm.trans ?_
  apply Germ.coe_eq.mpr
  filter_upwards [bit_eq F M σ a s, bit_eq F M σ a (s+1)] with n h₁ h₂
  rw [blockJ, h₁, add_assoc, h₂]
  rfl

theorem term_eq (M : ℕ → ℕ) (σ : (b : Base) → ι b → Mask) (a : Label ι) (t : ℕ) :
    toComplexSeq F K (U F K M a.fst t * jump F K M σ a t) =
      ((fun n => (blockU a.fst (M n) t : ℂ) * (blockJ σ a (M n) t : ℂ)) : SeqField F ℂ) := by
  rw [jump_eq, U, ← Germ.coe_mul, toComplexSeq_coe]
  apply Germ.coe_eq.mpr
  filter_upwards with n
  simp

variable {F} {M : ℕ → ℕ}

theorem series_rate (hM : Tendsto M (F : Filter ℕ) atTop)
    (σ : (b : Base) → ι b → Mask) (a : Label ι) (t : ℕ) :
    Rate M (wt hM a.fst t)
      ((Germ.const (family σ a) - toComplexSeq F K (prefixGerm F K M σ a)) -
        ∑ s ∈ Finset.range t, toComplexSeq F K (U F K M a.fst s * jump F K M σ a s)) := by
  let x (n : ℕ) := family σ a - ((blockPrefix σ a (M n) : ℂ) +
      ∑ s ∈ Finset.range t, (blockU a.fst (M n) s : ℂ) * (blockJ σ a (M n) s : ℂ))
  have he : (Germ.const (family σ a) - toComplexSeq F K (prefixGerm F K M σ a)) -
      (∑ s ∈ Finset.range t, toComplexSeq F K (U F K M a.fst s * jump F K M σ a s)) =
      (x : SeqField F ℂ) := by
    let y (s n : ℕ) := (blockU a.fst (M n) s : ℂ) * (blockJ σ a (M n) s : ℂ)
    have hy (s) := show toComplexSeq F K (U F K M a.fst s * jump F K M σ a s) =
      Germ.coeRingHom (F : Filter ℕ) (y s) from term_eq F K M σ a s
    simp_rw [hy]
    rw [← map_sum, prefixGerm, toComplexSeq_coe]
    change ((fun _ : ℕ => family σ a) : SeqField F ℂ) - _ -
      ((∑ s ∈ Finset.range t, y s : ℕ → ℂ) : SeqField F ℂ) = _
    rw [← Germ.coe_sub, ← Germ.coe_sub, Germ.coe_eq]
    filter_upwards with n
    simp [x, y, Finset.sum_apply, sub_add_eq_sub_sub]
  rw [he]
  intro c hc
  let ε := (wt hM a.fst t - c) / 2
  have hε : 0 < ε := by unfold ε; linarith
  have hε' : c+ε < wt hM a.fst t := by unfold ε; linarith
  filter_upwards [seqOut_coe (F := F) x, hM.eventually (block_remainder σ a t ε hε),
    (wt_limit hM a.fst t).eventually (lt_mem_nhds hε'), hM.eventually_gt_atTop 0]
    with n hn hr hl hm
  rw [hn]
  apply hr.trans
  by_cases h₀ : ‖(blockU a.fst (M n) t : ℂ)‖ = 0
  · rw [h₀, zero_mul]; exact (Real.exp_pos _).le
  rw [lt_div_iff₀ (by positivity)] at hl
  rw [← Real.log_le_iff_le_exp (mul_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h₀))
    (Real.exp_pos _)), Real.log_mul h₀ (Real.exp_pos _).ne', Real.log_exp]
  linarith

end Champernowne.Blocks
