module

public import Champernowne.Blocks.Formula

/-!
# Principal terms of the rational block formula
-/

@[expose] public noncomputable section
namespace Champernowne.Poles

open Finset

variable {L : Type} [Field L] {V : Subring L} {p x y z a : L}

/-- Equality modulo the parameter times the ring of regular values. -/
def Congr (V : Subring L) (p x y : L) : Prop := ∃ r ∈ V, x = y + p * r

theorem Congr.add {a' : L} (hx : Congr V p x y) (hz : Congr V p z a') :
    Congr V p (x+z) (y+a') := by
  obtain ⟨r, hr, rfl⟩ := hx
  obtain ⟨s, hs, rfl⟩ := hz
  exact ⟨r+s, V.add_mem hr hs, by ring⟩

theorem Congr.mul (hx : Congr V p x y) (ha : a ∈ V) :
    Congr V p (a*x) (a*y) := by
  obtain ⟨r, hr, rfl⟩ := hx
  exact ⟨a*r, V.mul_mem ha hr, by ring⟩

theorem Congr.sum {I : Type} {u v : I → L} (s : Finset I)
    (h : ∀ i, Congr V p (u i) (v i)) :
    Congr V p (∑ i ∈ s, u i) (∑ i ∈ s, v i) := by
  unfold Congr at h
  choose r hr he using h
  exact ⟨∑ i ∈ s, r i, V.sum_mem (fun i _ => hr i), by
    simp_rw [he, Finset.sum_add_distrib, Finset.mul_sum]⟩

theorem Congr.high {n m : ℕ} (hx : Congr V p (p^(n+1) * x) y)
    (hp : p ∈ V) (hy : y ∈ V) (h : n < m) :
    Congr V p (p^(m+1) * x) 0 := by
  obtain ⟨r, hr, he⟩ := hx
  refine ⟨p^(m-(n+1)) * (y+p*r), V.mul_mem (V.pow_mem hp _)
    (V.add_mem hy (V.mul_mem hp hr)), ?_⟩
  rw [← he, zero_add, ← mul_assoc, ← mul_assoc, ← pow_succ', ← pow_add]
  congr 2
  omega

theorem F_mem {A Z : L} (hA : A ∈ V) (hZ : (Z-1)⁻¹ ∈ V) (r : ℕ) :
    blockF A Z r ∈ V := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero => simpa only [blockF] using hZ
    | succ r =>
      rw [blockF, div_eq_mul_inv]
      exact V.mul_mem (V.add_mem (V.pow_mem hA _) <| V.sum_mem
        (fun i _ => V.mul_mem (natCast_mem V _) (ih i i.isLt))) hZ

theorem rev_mem {A Z : L} (hA : A ∈ V) (hZ : (Z-1)⁻¹ ∈ V) :
    blockRev A Z ∈ V := by
  rw [blockRev, div_eq_mul_inv, one_div, ← inv_pow]
  exact V.sub_mem (V.mul_mem (V.sub_mem hA V.one_mem) hZ) (V.pow_mem hZ _)

theorem back_mem (b : Base) (r : ℕ) (rev : Bool) {Z : L}
    (hb : (b.val : L)⁻¹ ∈ V) (hZ : Z ∈ V) (hi : (Z-1)⁻¹ ∈ V) :
    blockBack b r rev Z ∈ V := by
  unfold blockBack
  split
  · exact rev_mem (by rw [div_eq_mul_inv]; exact V.mul_mem hZ hb) hi
  · exact F_mem hZ hi r

theorem jump_mem (b : Base) (r : ℕ) (prev next : Bool) {Z : L}
    (hb : (b.val : L)⁻¹ ∈ V) (hZ : Z ∈ V) (hi : (Z-1)⁻¹ ∈ V)
    (hj : (b.val * Z - 1)⁻¹ ∈ V) : blockJump b r prev next Z ∈ V := by
  apply V.sub_mem _ (back_mem b r prev hb hZ hi)
  unfold blockFront
  split
  · exact rev_mem (V.mul_mem (natCast_mem V _) hZ) hj
  · exact F_mem hZ hj r

/-- Clearing the denominator exposes a factorial, independently of `A`. -/
theorem F_principal {A Z : L} (hA : A ∈ V) (hp : Z-1 ∈ V) (hn : Z-1 ≠ 0)
    (r : ℕ) :
    Congr V (Z-1) ((Z-1)^(r+1) * blockF A Z r) r.factorial := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero => exact ⟨0, V.zero_mem, by simp [blockF, mul_inv_cancel₀ hn]⟩
    | succ r =>
      let c (i : Fin (r+1)) : L := (r+1).choose i
      let u (i : Fin (r+1)) := c i * ((Z-1)^(r+1) * blockF A Z i)
      let v (i : Fin (r+1)) := if i = Fin.last r then c i * (r.factorial : L) else 0
      have huv (i) : Congr V (Z-1) (u i) (v i) := by
        by_cases hi : i = Fin.last r
        · subst i
          unfold u v
          rw [ite_eq_left rfl]
          exact (ih r (Nat.lt_succ_self r)).mul (natCast_mem V _)
        · have hil : i.val < r := by
            have h' : i.val ≠ r := fun h => hi (Fin.ext h)
            omega
          have hu := ((ih i i.isLt).high hp (natCast_mem V _) hil).mul (natCast_mem V
            ((r+1).choose i))
          simpa only [u, v, c, ite_eq_right hi, mul_zero] using hu
      have hz : Congr V (Z-1) ((Z-1)^(r+1) * A^(r+1)) 0 :=
        ⟨(Z-1)^r * A^(r+1), V.mul_mem (V.pow_mem hp _) (V.pow_mem hA _), by
          rw [pow_succ', zero_add, mul_assoc]⟩
      have h := hz.add (Congr.sum univ huv)
      have hsum : (∑ i, v i) = ((r+1).factorial : L) := by
        simp [v, c, Nat.choose_succ_self_right, Nat.factorial_succ]
      rw [hsum, zero_add] at h
      rw [blockF, pow_succ (Z-1) (r+1), mul_assoc, mul_div_cancel₀ _ hn, mul_add, Finset.mul_sum]
      convert h using 2
      congr 1
      funext i
      exact mul_left_comm _ _ _

theorem jump_principal (b : Base) (r : ℕ) (prev next : Bool) {Z : L}
    (hb : (b.val : L)⁻¹ ∈ V) (hZ : Z ∈ V) (hi : (Z-1)⁻¹ ∈ V)
    (hn : b.val * Z - 1 ≠ 0) (hr : next = true → r = 1) :
    Congr V (b.val * Z - 1) ((b.val * Z - 1)^(r+1) * blockJump b r prev next Z)
      (if next then -1 else (r.factorial : L)) := by
  let q := b.val * Z - 1
  have hq : q ∈ V := V.sub_mem (V.mul_mem (natCast_mem V _) hZ) V.one_mem
  have hback : Congr V q (-(q^(r+1) * blockBack b r prev Z)) 0 :=
    ⟨-(q^r * blockBack b r prev Z), V.neg_mem (V.mul_mem (V.pow_mem hq _)
      (back_mem b r prev hb hZ hi)), by rw [pow_succ', zero_add, mul_assoc, mul_neg]⟩
  have hfront : Congr V q (q^(r+1) * blockFront b r next Z)
      (if next then -1 else (r.factorial : L)) := by
    cases next with
    | false => exact F_principal hZ hq hn _
    | true =>
      rw [hr rfl]
      refine ⟨q, hq, ?_⟩
      change q^(1+1) * (q/q - 1/q^2) = -1 + q*q
      have hq' : q ≠ 0 := hn
      rw [div_self hq', mul_sub, mul_one, mul_div_cancel₀ _ (pow_ne_zero _ hq')]
      ring
  rw [blockJump, mul_sub, sub_eq_add_neg (a := _ * blockFront b r next Z)]
  simpa only [add_zero, q] using hfront.add hback

end Champernowne.Poles
