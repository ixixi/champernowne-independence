module

public import Champernowne.Blocks.Prefix

/-!
# Finite block identities

Taking a forward difference lowers the degree of a power. This allows the
finite weighted sum to be identified by the same triangular recurrence
as the rational functions, without any infinite-series manipulation.
-/

@[expose] public noncomputable section

namespace Champernowne.Blocks

open Finset

def ascending (A Z : ℚ) (L r : ℕ) : ℚ :=
  ∑ h ∈ range L, (A + h)^r / Z^(h+1)

theorem forward (x : ℚ) (r : ℕ) :
    (x+1)^r = x^r + ∑ i ∈ range r, (r.choose i : ℚ) * x^i := by
  rw [add_pow, sum_range_succ]
  simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem recurrence (A Z : ℚ) (hZ : Z ≠ 1) (r : ℕ) :
    (Z-1) * blockF A Z r =
      A^r + ∑ i ∈ range r, (r.choose i : ℚ) * blockF A Z i := by
  have hn := sub_ne_zero.mpr hZ
  cases r with
  | zero => simp [blockF, hn]
  | succ r =>
    rw [blockF, mul_div_cancel₀ _ hn]
    exact congrArg (_ + ·) (Fin.sum_univ_eq_sum_range
      (fun i => ((r+1).choose i : ℚ) * blockF A Z i) (r+1))

theorem ascending_step (A Z : ℚ) (h0 : Z ≠ 0) (L r : ℕ) :
    (Z-1) * ascending A Z L r =
      A^r - (A + L)^r / Z^L +
        ∑ i ∈ range r, (r.choose i : ℚ) * ascending A Z L i := by
  have ht := sum_range_sub' (fun h : ℕ => (A + h)^r / Z^h) L
  simp only [Nat.cast_zero, add_zero, pow_zero, div_one] at ht
  rw [← ht]
  unfold ascending
  simp only [mul_sum]
  rw [sum_comm (s := range r), ← sum_add_distrib]
  apply sum_congr rfl
  intro h _
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc, forward, add_div, sum_div]
  simp only [← mul_div_assoc]
  rw [pow_succ]
  field_simp
  ring

theorem ascending_eq (A Z : ℚ) (h0 : Z ≠ 0) (hZ : Z ≠ 1) (L r : ℕ) :
    ascending A Z L r = blockF A Z r - blockF (A+L) Z r / Z^L := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    apply mul_left_cancel₀ (sub_ne_zero.mpr hZ)
    rw [ascending_step _ _ h0, mul_sub, ← mul_div_assoc, recurrence _ _ hZ,
      recurrence _ _ hZ, add_div, sum_div]
    rw [sum_congr (s₁ := range r) (s₂ := range r)
      (f := fun i => (r.choose i : ℚ) * ascending A Z L i)
      (g := fun i => (r.choose i : ℚ) * (blockF A Z i - blockF (A+L) Z i / Z^L))
      rfl (fun i hi => by rw [ih i (mem_range.mp hi)])]
    simp only [mul_sub, sum_sub_distrib, ← mul_div_assoc]
    ring

theorem descending_eq (A Z : ℚ) (h0 : Z ≠ 0) (hZ : Z ≠ 1) (L : ℕ) :
    (∑ h ∈ range L, (A-1-h) / Z^(h+1)) =
      blockRev A Z - blockRev (A-L) Z / Z^L := by
  have ht := sum_range_sub' (fun h : ℕ => blockRev (A-h) Z / Z^h) L
  simp only [Nat.cast_zero, sub_zero, pow_zero, div_one] at ht
  rw [← ht]
  apply sum_congr rfl
  intro h _
  have hn := sub_ne_zero.mpr hZ
  simp only [Nat.cast_add, Nat.cast_one, pow_succ, blockRev]
  field_simp
  ring

theorem rationalBlock_eq (b : Base) (r : ℕ) (rev : Bool) (j : ℕ) :
    rationalBlock b r rev j =
      ((b.val : ℚ)^N b.val j)⁻¹ * blockFront b r rev ((b.val : ℚ)^j) -
      ((b.val : ℚ)^N b.val (j+1))⁻¹ * blockBack b r rev ((b.val : ℚ)^(j+1)) := by
  let L := b.val^(j+1) - b.val^j
  let Z := (b.val : ℚ)^(j+1)
  have hb : 1 < (b.val : ℚ) := by exact_mod_cast (show 1 < b.val from b.property)
  have hb0 : (b.val : ℚ) ≠ 0 := by linarith
  have hZ : 1 < Z := one_lt_pow₀ hb (by omega)
  have h0 : Z ≠ 0 := by linarith
  have hL : (L : ℚ) = Z - (b.val : ℚ)^j := by
    unfold L Z
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by have := b.property; omega) (by omega)),
      Nat.cast_pow, Nat.cast_pow]
  have hF : (∑ h ∈ range L, (blockEntry b r rev j h : ℚ) / Z^(h+1)) =
      blockFront b r rev ((b.val : ℚ)^j) - blockBack b r rev Z / Z^L := by
    have hz : (b.val : ℚ) * (b.val : ℚ)^j = Z := (pow_succ' _ _).symm
    rw [blockFront, blockBack, hz]
    cases rev with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, blockEntry, Nat.cast_add, Nat.cast_pow]
      have he : (b.val : ℚ)^j + L = Z := by rw [hL]; ring
      simpa only [he, ascending] using ascending_eq ((b.val : ℚ)^j) Z h0 hZ.ne' L r
    | true =>
      simp only [↓reduceIte]
      have he : Z - L = Z / (b.val : ℚ) := by
        rw [hL, sub_sub_cancel, ← hz, mul_div_cancel_left₀ _ hb0]
      rw [← he, ← descending_eq Z Z h0 hZ.ne' L]
      apply sum_congr rfl
      intro h hh
      have hh' : h < b.val^(j+1) - b.val^j := mem_range.mp hh
      simp only [blockEntry, ↓reduceIte, Nat.cast_sub (show h ≤ b.val^(j+1)-1 by omega),
        Nat.cast_sub (show 1 ≤ b.val^(j+1) by omega), Nat.cast_one, Nat.cast_pow, Z]
  have hd : (b.val : ℚ)^N b.val (j+1) = (b.val : ℚ)^N b.val j * Z^L := by
    rw [N_succ, pow_add, mul_comm L, pow_mul]
  rw [hd, mul_inv, mul_assoc, ← mul_sub, ← div_eq_inv_mul _ (Z^L), ← hF, rationalBlock, mul_sum]
  apply sum_congr rfl
  intro h _
  rw [pow_add, mul_comm (h+1), pow_mul, ← div_eq_inv_mul, div_div, mul_comm _ ((b.val : ℚ)^N b.val j)]

end Champernowne.Blocks
