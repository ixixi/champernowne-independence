module

public import Champernowne.Blocks.Heights
public import Champernowne.Blocks.Prefix
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int

/-!
# The prefix has linear logarithmic height

All completed blocks have the common denominator b^n at scale n.
The continuation of the first incomplete block has one exponential
factor and a factor of sublinear height.
-/

@[expose] public noncomputable section

namespace Champernowne

open Finset Filter OrbitProof NumberField OAI.NumberTheory.Transcendence.Arith

namespace Blocks

theorem nat_height_le {p b e : ℕ} (hb : 1 ≤ b) (hp : p ≤ b^e) :
    height (p : ℚ) ≤ e * Real.log b := by
  have he : 1 ≤ b^e := Nat.one_le_pow e _ hb
  have h := height_intCast ℚ (p : ℤ)
  simp only [Int.cast_natCast, Int.norm_natCast] at h
  rw [h, ← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast max_le he hp)

theorem exponent_le (b : Base) (n k : ℕ) (hk : k * b.val^k ≤ n)
    {j h : ℕ} (hj : j < k) (hh : h < b.val^(j+1) - b.val^j) :
    N b.val j + (h+1)*(j+1) ≤ n := by
  have hb : 1 ≤ b.val := by have := b.property; omega
  calc
    _ ≤ N b.val (j+1) := by
      rw [N_succ]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hh) _
    _ ≤ (j+1)*b.val^(j+1) := digits_le _ _ hb
    _ ≤ k*b.val^k := Nat.mul_le_mul hj (Nat.pow_le_pow_right hb hj)
    _ ≤ n := hk

theorem entry_le (b : Base) (n r : ℕ) (rev : Bool) {j h : ℕ}
    (hj : j < n) (hh : h < b.val^(j+1) - b.val^j) :
    blockEntry b r rev j h ≤ b.val^(n*(r+1)) := by
  have hb : 1 ≤ b.val := by have := b.property; omega
  have hp : b.val^(j+1) ≤ b.val^n := Nat.pow_le_pow_right hb hj
  rw [pow_mul, blockEntry]
  split
  · exact (show b.val^(j+1)-1-h ≤ b.val^n by omega).trans
      (Nat.le_self_pow (by omega) _)
  · exact (Nat.pow_le_pow_left (show b.val^j+h ≤ b.val^n by omega) r).trans
      (Nat.pow_le_pow_right (Nat.one_le_pow _ _ hb) (by omega))

/-- Common numerator for the completed blocks, without reducing the fraction. -/
def numerator (b : Base) (n r : ℕ) (mask : Mask) (k : ℕ) : ℕ :=
  ∑ j ∈ range k, ∑ h ∈ range (b.val^(j+1) - b.val^j),
    blockEntry b r (mask (j+1)) j h * b.val^(n - (N b.val j + (h+1)*(j+1)))

theorem numerator_le (b : Base) (n r : ℕ) (mask : Mask) (k : ℕ)
    (hk : k * b.val^k ≤ n) : numerator b n r mask k ≤ b.val^(n*(r+3)) := by
  have hb : 1 ≤ b.val := by have := b.property; omega
  have hkn : k ≤ n := (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hb)).trans hk
  let c := b.val^(n*(r+1)) * b.val^n
  calc
    _ ≤ ∑ _j ∈ range k, b.val^k * c := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      calc
        _ ≤ ∑ _h ∈ range (b.val^(j+1) - b.val^j), c := by
          apply sum_le_sum
          intro h hh
          exact Nat.mul_le_mul (entry_le b n r _ (hj'.trans_le hkn) (mem_range.mp hh))
            (Nat.pow_le_pow_right hb (Nat.sub_le _ _))
        _ ≤ _ := by
          rw [sum_const, card_range, smul_eq_mul]
          exact Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right hb hj'))
    _ = (k * b.val^k) * c := by rw [sum_const, card_range, smul_eq_mul, mul_assoc]
    _ ≤ b.val^n * c := Nat.mul_le_mul_right _ (hk.trans (Nat.lt_pow_self b.property).le)
    _ = _ := by
      unfold c
      rw [← pow_add, ← pow_add]
      congr 1
      ring

theorem numerator_eq (b : Base) (n r : ℕ) (mask : Mask) (k : ℕ)
    (hk : k * b.val^k ≤ n) :
    (∑ j ∈ range k, rationalBlock b r (mask (j+1)) j) =
      (numerator b n r mask k : ℚ) / (b.val : ℚ)^n := by
  have hb : (b.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := b.property; omega)
  simp only [numerator, rationalBlock, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro h hh
  have hd := exponent_le b n k hk (mem_range.mp hj) (mem_range.mp hh)
  rw [div_eq_div_iff (pow_ne_zero _ hb) (pow_ne_zero _ hb), mul_assoc, ← pow_add,
    Nat.sub_add_cancel hd]

theorem prefix_height (b : Base) (r : ℕ) (mask : Mask) :
    HeightO id (fun n => (prefixAt b r mask (kBlock b n) : ℂ)) := by
  have hb : 1 ≤ b.val := by have := b.property; omega
  let j (n : ℕ) := kBlock b n - 1
  have hj (n : ℕ) : j n * b.val^(j n) ≤ n :=
    (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.pow_le_pow_right hb (Nat.sub_le _ _))).trans
      (kBlock_le b n)
  have hz := small_power b.property (j := j) (Eventually.of_forall hj)
  have hf := blockFront_slow b r (fun n => mask (kBlock b n)) hz
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  refine ⟨2 + ((r : ℝ)+5) * Real.log b.val, ?_⟩
  filter_upwards [hf 1 one_pos, ht.eventually_ge_atTop (Real.log 2)] with n hn hn'
  have hd := (digits_le _ (j n) hb).trans (hj n)
  have he : height ((b.val : ℚ) ^ N b.val (j n)) ≤ n * Real.log b.val := by
    simpa only [Nat.cast_pow] using nat_height_le hb (Nat.pow_le_pow_right hb hd)
  have he' : height ((b.val : ℚ) ^ n) ≤ n * Real.log b.val := by
    simpa only [Nat.cast_pow] using nat_height_le hb (le_refl (b.val^n))
  rw [height_rat]
  unfold prefixAt
  rw [numerator_eq b n r mask (j n) (hj n)]
  refine (height_add_le _ _).trans ?_
  refine (add_le_add le_rfl (add_le_add (height_div_le _ _) (height_mul_le _ _))).trans ?_
  rw [height_inv]
  have hn'':= nat_height_le hb (numerator_le b n r mask (j n) (hj n))
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at hn''
  change Real.log 2 ≤ (n : ℝ) at hn'
  change height (blockFront b r (mask (kBlock b n)) ((b.val : ℚ) ^ j n)) ≤ 1 * n at hn
  simp only [id_eq]
  linarith

end Blocks

theorem blockPrefix_height {ι : Base → Type} (σ : (b : Base) → ι b → Mask) (a : Label ι) :
    HeightO id (fun n => (blockPrefix σ a n : ℂ)) :=
  Blocks.prefix_height _ _ _

end Champernowne
