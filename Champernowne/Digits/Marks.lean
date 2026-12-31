module

public import Champernowne.Digits.Defs

/-! # Sparse branching and marked positions for a single prefix -/

@[expose] public noncomputable section
namespace Champernowne.Digits
open Finset
open scoped Classical

variable {α : Type}

theorem window_eq_iff {w v : ℕ → α} {n i j : ℕ} :
    window w n i = window v n j ↔ ∀ r < n, w (i+r) = v (j+r) := by
  exact ⟨fun h r hr => congrFun h ⟨r, hr⟩, fun h => funext fun r => h r.val r.isLt⟩

theorem finite_windows {w : ℕ → α} (hf : (Set.range w).Finite) (n : ℕ) :
    (Set.range (window w n)).Finite := by
  let inst := hf.fintype
  let t : ℕ → Fin n → Set.range w := fun i r => ⟨w (i + r.val), _, rfl⟩
  exact (Set.finite_range (fun u : Fin n → Set.range w => fun r => (u r).val)).subset
    (by rintro _ ⟨i, rfl⟩; exact ⟨t i, rfl⟩)

theorem complexity_le_factorCount {w : ℕ → α} (hf : (Set.range w).Finite) (M n : ℕ) :
    complexity w M n ≤ factorCount w n := by
  rw [complexity, ← Set.ncard_coe_finset, factorCount]
  refine Set.ncard_le_ncard ?_ (finite_windows hf n)
  simp only [coe_image]
  exact Set.image_subset_range _ _

def pad [Zero α] (w : ℕ → α) (M i : ℕ) : α := if i < M then w i else 0

theorem padded_complexity [Zero α] (w : ℕ → α) (M n : ℕ) :
    ((range (M+1)).image (window (pad w M) n)).card ≤ complexity w M n + n := by
  let s := (range (M+1-n)).image (window w n)
  let t := (Ico (M+1-n) (M+1)).image (window (pad w M) n)
  have hs : (range (M+1)).image (window (pad w M) n) ⊆ s ∪ t := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    by_cases h : i < M+1-n
    · refine mem_union_left _ (mem_image.mpr ⟨i, mem_range.mpr h, window_eq_iff.mpr ?_⟩)
      intro j hj
      rw [pad, ite_eq_left (by omega)]
    · exact mem_union_right _ (mem_image.mpr ⟨i, mem_Ico.mpr ⟨le_of_not_gt h, mem_range.mp hi⟩, rfl⟩)
  have ht : t.card ≤ n := by
    apply card_image_le.trans
    rw [Nat.card_Ico]
    omega
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left ht _))

theorem small_increment (p : ℕ → ℕ) {n C : ℕ} (hn : 0 < n) (hp : p n ≤ C*n) :
    ∃ l, n/2 ≤ l ∧ l < n ∧ p (l+1) ≤ p l + 2*C := by
  by_contra! h
  have bound (i : ℕ) (hi : i ≤ n - n/2) : (2*C+1)*i ≤ p (n/2+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc (n/2) i 1]
      have := h (n/2+i) (by omega) (by omega)
      specialize ih (by omega)
      omega
  have := bound (n-n/2) le_rfl
  rw [show n/2+(n-n/2) = n by omega] at this
  have := Nat.mul_le_mul_left C (show n ≤ 2 * (n-n/2) by omega)
  nlinarith [show 0 < n-n/2 by omega]

def truncateWord {l : ℕ} (u : Fin (l+1) → α) : Fin l → α := fun r => u r.castSucc

/-- A marked word can branch. The initial and terminal words are marked as well. -/
structure Marks (w : ℕ → α) (n C : ℕ) where
  l : ℕ
  low : n/2 ≤ l
  high : l < n
  types : Finset (Fin l → α)
  few : types.card ≤ 2*C + 2
  first : window w l 0 ∈ types
  recurrent : ∀ i : ℕ, ∃ j, i < j ∧ window w l j ∈ types
  deterministic : ∀ i j, window w l i ∉ types → window w l i = window w l j →
    window w (l+1) i = window w (l+1) j
  count : ∃ s : Finset (Fin l → α), s.card ≤ C*n ∧ ∀ i, window w l i ∈ s

theorem exists_marks [Zero α] {n M c : ℕ} {w : ℕ → α} (hn : 0 < n)
    (h : complexity w M n ≤ c*n) : Nonempty (Marks (pad w M) n (c+1)) := by
  let F (l : ℕ) := (range (M+1)).image (window (pad w M) l)
  have hF (l i : ℕ) : window (pad w M) l i ∈ F l := by
    by_cases hi : i < M
    · exact mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩
    · refine mem_image.mpr ⟨M, mem_range.mpr (by omega), window_eq_iff.mpr ?_⟩
      intro j hj
      rw [pad, pad, ite_eq_right (by omega), ite_eq_right (by omega)]
  have hp : (F n).card ≤ (c+1)*n := by
    rw [Nat.add_mul, one_mul]
    exact (padded_complexity w M n).trans (Nat.add_le_add_right h n)
  obtain ⟨l, hlo, hhi, hstep⟩ := small_increment (fun r => (F r).card) hn hp
  have hsur : Set.SurjOn (truncateWord (α := α) (l := l)) ↑(F (l+1)) ↑(F l) := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    exact ⟨_, hF (l+1) i, rfl⟩
  obtain ⟨s, hs, hinj, him⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ hsur
  have hcard := card_image_iff.mpr hinj
  rw [him] at hcard
  let t := (F (l+1) \ s).image truncateWord
  let T := insert (window (pad w M) l 0) (insert (window (pad w M) l M) t)
  refine ⟨⟨l, hlo, hhi, T, ?_, mem_insert_self .., ?_, ?_, F l, ?_, hF l⟩⟩
  · have ht : t.card ≤ 2*(c+1) := by
      apply card_image_le.trans
      rw [card_sdiff_of_subset (show s ⊆ F (l+1) from hs)]
      omega
    exact (card_insert_le _ _).trans ((Nat.add_le_add_right (card_insert_le _ _) _).trans
      (by omega))
  · intro i
    refine ⟨i+M+1, by omega, mem_insert_of_mem (mem_insert.mpr (Or.inl ?_))⟩
    rw [window_eq_iff]
    intro r hr
    rw [pad, pad, ite_eq_right (by omega), ite_eq_right (by omega)]
  · have hmem (i) (hi : window (pad w M) l i ∉ T) : window (pad w M) (l+1) i ∈ s := by
      by_contra hh
      apply hi
      exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr
        ⟨_, mem_sdiff.mpr ⟨hF (l+1) i, hh⟩, rfl⟩))
    intro i j hi hij
    exact hinj (hmem i hi) (hmem j (hij ▸ hi)) hij
  · refine le_trans (card_le_card_of_surjOn (fun v r => v (Fin.castLE hhi.le r)) ?_) hp
    intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    exact ⟨_, hF n i, rfl⟩

end Champernowne.Digits
