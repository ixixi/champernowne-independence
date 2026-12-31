module

public import Champernowne.Blocks.Collision

/-!
# Coincident weights in bases two and four

Along the increasing sequence `2j 4^j`, the two powers used for scaling
agree exactly.  The two possible denominator shifts still place the first
matching base-two term strictly after the coincident weight.
-/

@[expose] public noncomputable section

namespace Champernowne.Transfer.TwoFour

open Filter Blocks

def two : Base := ⟨2, le_rfl⟩
def four : Base := ⟨4, by decide⟩

def scale (j : ℕ) : ℕ := 2 * j * 4 ^ j

theorem scale_strict : StrictMono scale := by
  intro i j hij
  exact (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hij (by decide : 0 < 2))
    (by positivity : 0 < 4^i)).trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 4) hij.le))

theorem at_scale (b : Base) (n k : ℕ) (hl : k * b.val^k ≤ n)
    (hr : n < (k+1) * b.val^(k+1)) : kBlock b n = k := by
  have hb : 0 < b.val := by have := b.property; omega
  apply le_antisymm
  · by_contra! h
    have he := Nat.mul_le_mul h (Nat.pow_le_pow_right hb h)
    exact hr.not_ge (he.trans (kBlock_le b n))
  · exact Nat.le_findGreatest (P := fun a => a * b.val ^ a ≤ n)
      ((Nat.le_mul_of_pos_right _ (pow_pos hb _)).trans hl) hl

theorem k_two (j : ℕ) : kBlock two (scale j) = 2*j := by
  have he : 2 * j * two.val ^ (2*j) = scale j := by
    rw [pow_mul]
    rfl
  apply at_scale _ _ _ he.le
  rw [← he, pow_succ]
  have hb : two.val = 2 := rfl
  rw [hb]
  nlinarith [show 0 < 2^(2*j) by positivity]

theorem k_four (j : ℕ) : kBlock four (scale j) = j := by
  apply at_scale
  · exact Nat.mul_le_mul_right _ (show j ≤ 2*j by omega)
  · change 2*j*4^j < (j+1)*4^(j+1)
    rw [pow_succ]
    nlinarith [show 0 < 4^j by positivity]

theorem blockZ_eq (j : ℕ) : blockZ two (scale j) = blockZ four (scale j) := by
  rw [blockZ, blockZ, k_two, k_four, pow_mul]
  norm_num [two, four]

variable (F : Ultrafilter ℕ) (K : NumField)

theorem Z_eq : Z F K scale two = Z F K scale four := by
  unfold Z
  simp_rw [blockZ_eq]

theorem matched (t : ℕ) :
    (two.val : SeqField F K)^(2*t) * Z F K scale two =
      (four.val : SeqField F K)^t * Z F K scale four := by
  have he : (two.val : SeqField F K)^2 = (four.val : SeqField F K) := by
    rw [← Nat.cast_pow]
    rfl
  rw [Z_eq, pow_mul, he]

/-- The only possible denominator indices are `2t+1` and `2t+2`. -/
theorem match_iff (s t δ : ℕ) :
    (two.val : SeqField F K)^(s+δ) * Z F K scale two =
      (four.val : SeqField F K)^(t+1) * Z F K scale four ↔
      s + δ = 2 * (t+1) := by
  rw [← matched]
  exact (Z_at_injective K F scale two).eq_iff

theorem first_index (s t : ℕ) :
    (∃ δ : ℕ, δ ≤ 1 ∧
      (two.val : SeqField F K)^(s+δ) * Z F K scale two =
        (four.val : SeqField F K)^(t+1) * Z F K scale four) ↔
      s = 2*t+1 ∨ s = 2*t+2 := by
  simp_rw [match_iff]
  constructor
  · rintro ⟨δ, hδ, he⟩
    omega
  · rintro (rfl | rfl)
    · exact ⟨1, le_rfl, by omega⟩
    · exact ⟨0, by decide, by omega⟩

variable {F} (hF : (F : Filter ℕ) ≤ atTop)

include hF in
theorem scale_tendsto : Tendsto scale (F : Filter ℕ) atTop :=
  scale_strict.tendsto_atTop.mono_left hF

theorem same_weight (t : ℕ) :
    wt (scale_tendsto hF) two (2*t) = wt (scale_tendsto hF) four t :=
  collision_weight _ (matched F ⊥ t)

theorem first_weight (t : ℕ) :
    wt (scale_tendsto hF) two (2*t+1) = 2 * wt (scale_tendsto hF) four t ∧
      wt (scale_tendsto hF) four t < wt (scale_tendsto hF) two (2*t+1) := by
  rw [wt_succ, same_weight hF, show two.val = 2 from rfl, Nat.cast_ofNat]
  exact ⟨rfl, by linarith [wt_pos (scale_tendsto hF) four t]⟩

end Champernowne.Transfer.TwoFour
