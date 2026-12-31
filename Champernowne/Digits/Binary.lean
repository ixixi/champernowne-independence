module

public import Champernowne.Digits.Consequences

/-! # Binary digit sums and the Thue–Morse word -/

@[expose] public noncomputable section
namespace Champernowne.Digits
open Finset Filter

def binaryWeight (n : ℕ) : ℕ := (Nat.digits 2 n).sum

def thue (n : ℕ) : ℕ := binaryWeight n % 2

def thueWord (n : ℕ) : Fin 2 := ⟨thue n, Nat.mod_lt _ (by decide)⟩

theorem binaryWeight_div (n : ℕ) : binaryWeight n = n % 2 + binaryWeight (n/2) := by
  by_cases h : n = 0
  · subst n
    simp
  unfold binaryWeight
  rw [Nat.digits_def' (by decide : 1 < 2) (Nat.pos_of_ne_zero h),List.sum_cons]

theorem thue_even (n : ℕ) : thue (2*n) = thue n := by
  unfold thue
  rw [binaryWeight_div (2*n), show 2*n/2=n by omega]
  omega

theorem thue_odd (n : ℕ) : thue (2*n+1) = 1 - thue n := by
  unfold thue
  rw [binaryWeight_div (2*n+1),show (2*n+1)/2=n by omega]
  omega

theorem binaryWeight_block (k i r : ℕ) (hr : r < 2^k) :
    binaryWeight (2^k*i+r) = binaryWeight i + binaryWeight r := by
  induction k generalizing r with
  | zero =>
    have : r = 0 := by simpa using hr
    simp [this,binaryWeight]
  | succ k ih =>
    rw [pow_succ'] at hr ⊢
    rw [mul_assoc, binaryWeight_div (2 * (2^k*i)+r), binaryWeight_div r,
      show (2 * (2^k*i)+r)/2=2^k*i+r/2 by omega, ih _ (by omega)]
    omega

theorem thue_block (k i r : ℕ) (hr : r < 2^k) :
    thueWord (2^k*i+r) =
      (⟨((thueWord i).val + binaryWeight r) % 2,Nat.mod_lt _ (by decide)⟩ : Fin 2) := by
  apply Fin.ext
  simp only [thueWord,thue, binaryWeight_block k i r hr]
  omega

theorem thue_factorCount_block {n k : ℕ} (hn : n ≤ 2^k) :
    factorCount thueWord n ≤ 4 * 2^k := by
  let D := 2^k
  let code : (Fin D × Fin 2 × Fin 2) → Fin n → Fin 2 := fun x j =>
    let r := x.1.val + j.val
    if r < D then ⟨(x.2.1.val + binaryWeight r) % 2, Nat.mod_lt _ (by decide)⟩
    else ⟨(x.2.2.val + binaryWeight (r-D)) % 2, Nat.mod_lt _ (by decide)⟩
  have hsub : Set.range (window thueWord n) ⊆ code '' Set.univ := by
    rintro _ ⟨i,rfl⟩
    let q := i/D
    let r : Fin D := ⟨i%D, Nat.mod_lt _ (by unfold D; positivity)⟩
    have he : r.val+D*q=i := Nat.mod_add_div i D
    have hnd : n ≤ D := hn
    refine ⟨(r, thueWord q, thueWord (q+1)), Set.mem_univ _, ?_⟩
    funext j
    change _ = thueWord (i+j.val)
    by_cases h : r.val+j.val < D
    · rw [show i+j.val=2^k*q+(r.val+j.val) by change _ = D*q+_; omega,
        thue_block k q _ h]
      simp only [code,ite_eq_left h]
    · have hr : r.val+j.val-D < D := by omega
      rw [show i+j.val=2^k*(q+1)+(r.val+j.val-D) by
        change _ = D*(q+1)+_
        rw [Nat.mul_succ]; omega, thue_block k (q+1) _ hr]
      simp only [code, ite_eq_right h]
  rw [factorCount]
  apply (Set.ncard_le_ncard hsub).trans
  refine (Set.ncard_image_le (Set.finite_univ)).trans ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  simp [D]
  omega

theorem thue_factorCount (n : ℕ) (hn : 0 < n) : factorCount thueWord n ≤ 8*n := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  apply (thue_factorCount_block h.le).trans
  rw [pow_succ]
  have := Nat.pow_log_le_self 2 hn.ne'
  omega

theorem binaryWeight_complement (m r : ℕ) (hr : r < 2^m) :
    binaryWeight (2^m-1-r) + binaryWeight r = m := by
  induction m generalizing r with
  | zero =>
    have : r = 0 := by simpa using hr
    simp [this,binaryWeight]
  | succ m ih =>
    rw [pow_succ'] at hr ⊢
    have := ih (r/2) (by omega)
    rw [binaryWeight_div (2*2^m-1-r), binaryWeight_div r,
      show (2*2^m-1-r)/2=2^m-1-r/2 by omega]
    omega

theorem thue_power (m : ℕ) : thue (2^m) = 1 := by
  induction m with
  | zero => norm_num [thue,binaryWeight]
  | succ m ih => rw [pow_succ',thue_even,ih]

theorem thue_aperiodic (p : ℕ) (hp : 0 < p) :
    ¬ ∀ᶠ j in atTop, thueWord (j+p) = thueWord j := by
  rw [eventually_atTop]
  rintro ⟨a,ha⟩
  have hb (m : ℕ) (hm : a+p ≤ m) :
      binaryWeight (2^m-p) + binaryWeight (p-1) = m ∧ thue (2^m-p) = 1 := by
    have hh : m < 2^m := Nat.lt_two_pow_self
    constructor
    · have h := binaryWeight_complement m (p-1) (by omega)
      rwa [show 2^m-1-(p-1)=2^m-p by omega] at h
    · have h := congrArg Fin.val (ha (2^m-p) (by omega))
      rw [Nat.sub_add_cancel (by omega)] at h
      exact h.symm.trans (thue_power m)
  obtain ⟨h1,h2⟩ := hb (a+p) le_rfl
  obtain ⟨h3,h4⟩ := hb (a+p+1) (by omega)
  unfold thue at h2 h4
  omega

theorem thue_nonterminal : ∃ᶠ i in atTop, (thueWord i).val + 1 < 2 := by
  by_contra hh
  have h := not_frequently.mp hh
  apply thue_aperiodic 1 one_pos
  filter_upwards [h, (tendsto_add_atTop_nat 1).eventually h] with j hj hj'
  apply Fin.ext
  change ¬ (thueWord (j+1)).val + 1 < 2 at hj'
  omega

end Champernowne.Digits
