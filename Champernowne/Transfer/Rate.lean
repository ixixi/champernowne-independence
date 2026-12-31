module

public import Champernowne.Support.Germ
public import Champernowne.Core.Moving

/-! # Exponential rates on a fixed free ultrafilter -/

@[expose] public noncomputable section

namespace Champernowne

open Filter

variable {F : Ultrafilter ℕ} {N : ℕ → ℕ} {r s : ℝ} {x y : SeqField F ℂ}

namespace Rate

theorem coe_iff {f : ℕ → ℂ} : Rate (F := F) N r (f : SeqField F ℂ) ↔
    ∀ t < r, ∀ᶠ n in (F : Filter ℕ), ‖f n‖ ≤ Real.exp (-t * N n) := by
  constructor
  · intro h t ht
    filter_upwards [h t ht, seqOut_coe (F := F) f] with n hn he
    rwa [← he]
  · intro h t ht
    filter_upwards [h t ht, seqOut_coe (F := F) f] with n hn he
    rwa [he]

theorem of_bound {f : ℕ → ℂ}
    (h : ∀ᶠ n in (F : Filter ℕ), ‖f n‖ ≤ Real.exp (-r * N n)) :
    Rate N r (f : SeqField F ℂ) := by
  apply coe_iff.mpr
  intro t ht
  filter_upwards [h] with n hn
  exact hn.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ht.le)
    (Nat.cast_nonneg _)))

theorem mono (h : Rate N r x) (hrs : s ≤ r) : Rate N s x := fun t ht => h t (ht.trans_le hrs)

theorem zero : Rate N r (0 : SeqField F ℂ) := by
  intro t _
  filter_upwards [seqOut_zero (F := F) (K := ℂ)] with n hn
  rw [hn, Pi.zero_apply, norm_zero]
  exact (Real.exp_pos _).le

theorem mul (h : Rate N r x) (k : Rate N s y) : Rate N (r+s) (x*y) := by
  intro t ht
  let a := (r+t-s)/2
  filter_upwards [h a (by dsimp [a]; linarith), k (t-a) (by dsimp [a]; linarith),
    seqOut_mul x y] with n hx hy hxy
  rw [hxy, Pi.mul_apply, norm_mul]
  apply (mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le).trans_eq
  rw [← Real.exp_add, ← add_mul, show -a + -(t-a) = -t by ring]

theorem neg (h : Rate N r x) : Rate N r (-x) := by
  intro t ht
  have he : seqOut (-x) =ᶠ[(F : Filter ℕ)] -seqOut x := by
    apply Germ.coe_eq.mp
    rw [Germ.coe_neg, seqOut_eq, seqOut_eq]
  filter_upwards [h t ht, he] with n hn hen
  rwa [hen, Pi.neg_apply, norm_neg]

theorem inv_of_upper {x : SeqField F ℂ} (h : ∀ t, Rate N t x → t ≤ r) :
    Rate N (-r) x⁻¹ := by
  intro t ht
  by_contra ha
  have hb := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp ha)
  have he : Rate N (-t) x := by
    intro b hbt
    filter_upwards [hb, seqOut_inv x] with n hn hnx
    rw [hnx, Pi.inv_apply, norm_inv, not_le] at hn
    have hw : ‖seqOut x n‖ < (Real.exp (-t * N n))⁻¹ :=
      (lt_inv_comm₀ (norm_pos_iff.mpr (by
        intro hz
        rw [hz, norm_zero, inv_zero] at hn
        exact (Real.exp_pos _).not_ge hn.le)) (Real.exp_pos _)).mpr hn
    rw [← Real.exp_neg, ← neg_mul] at hw
    exact hw.le.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hbt.le) (Nat.cast_nonneg _)))
  exact (h _ he).not_gt (by linarith)

variable (hN : Tendsto N (F : Filter ℕ) atTop)

include hN

theorem eventually_exp (c : ℝ) (hr : 0 < r) :
    ∀ᶠ n in (F : Filter ℕ), c ≤ Real.exp (r * N n) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (c / r)
  filter_upwards [hN.eventually (eventually_ge_atTop k)] with n hn
  have hc : c < r * N n := (div_lt_iff₀' hr).mp (hk.trans_le (Nat.cast_le.mpr hn))
  linarith [Real.add_one_le_exp (r * N n)]

theorem const (c : ℂ) : Rate N 0 (Germ.const c : SeqField F ℂ) := by
  intro t ht
  filter_upwards [seqOut_const (F := F) c, eventually_exp hN ‖c‖ (neg_pos.mpr ht)]
    with n hn hc
  rwa [hn]

theorem one : Rate N 0 (1 : SeqField F ℂ) := const hN 1

theorem add (h : Rate N r x) (k : Rate N r y) : Rate N r (x+y) := by
  intro t ht
  obtain ⟨a, hta, har⟩ := exists_between ht
  filter_upwards [h a har, k a har, seqOut_add x y, eventually_exp hN 2 (sub_pos.mpr hta)]
    with n hx hy hxy h2
  rw [hxy, Pi.add_apply]
  refine (norm_add_le _ _).trans ((add_le_add hx hy).trans ?_)
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq
  rw [← Real.exp_add, ← add_mul, show a - t + -a = -t by ring]

theorem sub (h : Rate N r x) (k : Rate N r y) : Rate N r (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add hN k.neg

theorem sum {I : Type} {u : Finset I} {f : I → SeqField F ℂ}
    (h : ∀ i ∈ u, Rate N r (f i)) : Rate N r (∑ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert a u ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add hN
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Rate

namespace Transfer

/-- A germ negligible at every exponential scale. -/
def Negligible (N : ℕ → ℕ) (x : SeqField F ℂ) : Prop := ∀ r : ℝ, Rate N r x

theorem Negligible.of_rapid (hF : (F : Filter ℕ) ≤ atTop) {f : ℕ → ℂ} (h : Rapid N f) :
    Negligible N (f : SeqField F ℂ) := by
  intro r
  obtain ⟨a, ha⟩ := exists_nat_gt r
  exact (Rate.of_bound ((h a).filter_mono hF)).mono ha.le

theorem Negligible.mul (h : Negligible N x) (k : Rate N r y) : Negligible N (x * y) := by
  intro s
  simpa using (h (s - r)).mul k

theorem Negligible.mul_left (h : Negligible N x) (k : Rate N r y) :
    Negligible N (y * x) := by rw [mul_comm]; exact h.mul k

end Transfer
end Champernowne
