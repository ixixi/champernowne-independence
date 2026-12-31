module

public import Champernowne.Digits.Consequences

/-! # From repeated windows to separated powers -/

@[expose] public noncomputable section
namespace Champernowne.Digits
open Finset Filter

variable {α : Type}

theorem repeat_window {w : ℕ → α} (hfin : (Set.range w).Finite)
    {N T : ℕ} (h : factorCount w N ≤ T) :
    ∃ i j : ℕ, i < j ∧ j ≤ T ∧ window w N i = window w N j := by
  classical
  have hcard : ((range (T+1)).image (window w N)).card ≤ T := by
    apply le_trans _ h
    rw [← Set.ncard_coe_finset, coe_image]
    exact Set.ncard_le_ncard (Set.image_subset_range _ _) (finite_windows hfin _)
  by_contra! he
  have hinj : Set.InjOn (window w N) ↑(range (T+1)) := by
    intro i hi j hj hij
    simp only [mem_coe,mem_range] at hi hj
    rcases lt_trichotomy i j with h|h|h
    · exact (he _ _ h (by omega) hij).elim
    · exact h
    · exact (he _ _ h (by omega) hij.symm).elim
  rw [card_image_iff.mpr hinj,card_range] at hcard
  omega

/-- Iterating a short period is legitimate as long as the *penultimate*
start stays in the original repeated window. -/
theorem separate_window {w : ℕ → α} {N i d : ℕ}
    (h : window w N i = window w N (i+d)) (hd : 0 < d) :
    ∃ t, N/2 ≤ t ∧ t ≤ N/2+d ∧ window w (N/2) i = window w (N/2) (i+t) := by
  have hex : ∃ r : ℕ, N/2 ≤ r*d := ⟨N/2, Nat.le_mul_of_pos_right _ hd⟩
  let r := Nat.find hex
  have hr : N/2 ≤ r*d := Nat.find_spec hex
  have hmin (q : ℕ) (hq : q < r) : q*d < N/2 :=
    Nat.lt_of_not_ge (Nat.find_min hex hq)
  have aux (q : ℕ) (hq : q ≤ r) :
      q*d ≤ N/2+d ∧ window w (N/2) i = window w (N/2) (i+q*d) := by
    induction q with
    | zero => simp
    | succ q ih =>
      have hq' := hmin q hq
      rw [Nat.succ_mul]
      refine ⟨by omega, (ih (by omega)).2.trans ?_⟩
      apply window_eq_iff.mpr
      intro j hj
      have he := window_eq_iff.mp h (q*d+j) (by omega)
      rwa [← Nat.add_assoc i (q*d), show i + d + (q*d+j) = i+(q*d+d)+j by omega] at he
  exact ⟨_,hr,aux r le_rfl⟩

theorem separated_repeat {w : ℕ → α} (hfin : (Set.range w).Finite)
    {N C : ℕ} (hn : 2 ≤ N) (h : factorCount w N ≤ C*N) :
    ∃ i j : ℕ, i + N/2 ≤ j ∧ j ≤ (3*C+1)*(N/2) ∧
      window w (N/2) i = window w (N/2) j := by
  obtain ⟨i,j,hij,hj,he⟩ := repeat_window hfin h
  rw [show j=i+(j-i) by omega] at he
  obtain ⟨t,ht,ht',hrep⟩ := separate_window he (by omega)
  refine ⟨i,i+t,by omega,?_,hrep⟩
  have hb : C*N ≤ 3*C*(N/2) := by
    rw [mul_comm 3 C, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [Nat.add_mul, one_mul]
  omega

def delta (b : Base) (w : ℕ → Fin b.val) (i j : ℕ) : ℤ :=
  (prefixNat b w j : ℤ) - prefixNat b w i

theorem delta_small (b : Base) (w : ℕ → Fin b.val) {i j n : ℕ}
    (h : window w n i = window w n j) :
    |digitsValue b w * (b.val : ℝ)^j - digitsValue b w * (b.val : ℝ)^i -
      (delta b w i j : ℝ)| ≤ ((b.val : ℝ)^n)⁻¹ := by
  have hs : ∀ r < n, w (r+j) = w (r+i) := by
    intro r hr
    rw [Nat.add_comm r, Nat.add_comm r]
    exact (window_eq_iff.mp h r hr).symm
  have hh := Real.abs_ofDigits_sub_ofDigits_le (x := fun r => w (r+j)) (y := fun r => w (r+i)) hs
  rw [scaled_digitsValue, scaled_digitsValue, delta]
  push_cast
  rw [show ((prefixNat b w j : ℝ) + digitsValue b (fun r => w (r+j))) -
      ((prefixNat b w i : ℝ) + digitsValue b (fun r => w (r+i))) -
      ((prefixNat b w j : ℝ) - prefixNat b w i) =
      digitsValue b (fun r => w (r+j)) - digitsValue b (fun r => w (r+i)) by ring]
  exact hh

theorem delta_le (b : Base) (w : ℕ → Fin b.val) {i j : ℕ} (h : i ≤ j) :
    |(delta b w i j : ℝ)| ≤ (b.val : ℝ)^j := by
  have hb : 1 ≤ (b.val : ℝ) := by exact_mod_cast (show 1 ≤ b.val by have := b.property; omega)
  have hp (n) : (prefixNat b w n : ℝ) ≤ (b.val : ℝ)^n := by
    have h0 : 0 ≤ digitsValue b (fun r => w (r+n)) := Real.ofDigits_nonneg _
    have h1 : digitsValue b w ≤ 1 := Real.ofDigits_le_one _
    exact (le_add_of_nonneg_right h0).trans ((scaled_digitsValue b w n).ge.trans
      (mul_le_of_le_one_left (by positivity) h1))
  have hi := (hp i).trans (pow_le_pow_right₀ hb h)
  have hj := hp j
  rw [delta, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (prefixNat b w i),
    Nat.cast_nonneg (α := ℝ) (prefixNat b w j)]

end Champernowne.Digits
