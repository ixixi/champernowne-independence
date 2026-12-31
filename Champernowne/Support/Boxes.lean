module

public import Champernowne.Support.Frame

/-! # Small enlargement of a finite set

Use sums with coefficients in [0,t]. The number of distinct sums is
polynomially bounded, hence the ratio between two consecutive sizes is
arbitrarily close to one. No independence of the generators is needed.
-/

@[expose] public noncomputable section
namespace Champernowne.Support

open Filter Finset
open scoped Classical Topology

variable {Γ : Type} [AddCommGroup Γ]

def box (s : Finset Γ) (t : ℕ) : Finset Γ :=
  univ.image (fun a : s → Fin (t+1) => ∑ g : s, (a g).val • g.val)

theorem box_size (s : Finset Γ) (t : ℕ) : (box s t).card ≤ (t+1)^s.card := by
  apply card_image_le.trans
  simp

theorem box_ne (s : Finset Γ) (t : ℕ) : (box s t).Nonempty :=
  univ_nonempty.image _

theorem box_step (s : Finset Γ) (t : ℕ) {h g : Γ} (hh : h ∈ box s t) (hg : g ∈ s) :
    h+g ∈ box s (t+1) := by
  obtain ⟨a, _, rfl⟩ := mem_image.mp hh
  let j : s := ⟨g,hg⟩
  let b (k : s) : Fin (t+1+1) := ⟨(a k).val + if k = j then 1 else 0, by
    have := (a k).isLt
    split <;> omega⟩
  refine mem_image.mpr ⟨b, mem_univ _, ?_⟩
  simp only [b, add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul]
  simp [j]

theorem size_step (b : ℕ → ℕ) (d : ℕ) (hp : ∀ t, 0 < b t)
    (hb : ∀ t, b t ≤ (t+1)^d) {r : ℝ} (hr : 1 < r) :
    ∃ t, (b (t+1) : ℝ) ≤ r * b t := by
  by_contra! h
  have hr' : 0 < r := zero_lt_one.trans hr
  have hh (n : ℕ) : r^n ≤ (b n : ℝ) := by
    induction n with
    | zero => simpa using (show (1:ℝ) ≤ b 0 by exact_mod_cast hp 0)
    | succ n ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih hr'.le).trans (h n).le
  have ht := tendsto_pow_const_div_const_pow_of_one_lt d hr
  obtain ⟨n,hn,h1⟩ := ((ht.eventually (gt_mem_nhds (inv_pos.mpr hr'))).and (eventually_gt_atTop 0)).exists
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h1.ne'
  rw [div_lt_iff₀ (by positivity), pow_succ', inv_mul_cancel_left₀ hr'.ne'] at hn
  exact hn.not_ge ((hh m).trans (by exact_mod_cast hb m))

theorem small_box (s : Finset Γ) {r : ℝ} (hr : 1 < r) :
    ∃ A B : Finset Γ, A.Nonempty ∧ (B.card : ℝ) ≤ r * A.card ∧
      ∀ h ∈ A, ∀ g ∈ s, h + g ∈ B := by
  obtain ⟨t, ht⟩ := size_step (fun n => (box s n).card) s.card
    (fun n => card_pos.mpr (box_ne s n)) (box_size s) hr
  exact ⟨_, _, box_ne s t, ht, fun _ hh _ hg => box_step s t hh hg⟩

end Champernowne.Support
