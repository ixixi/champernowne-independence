module

public import Champernowne.Digits.Marks

/-! # Short overlapping steps and long deterministic steps -/

@[expose] public noncomputable section
namespace Champernowne.Digits
open Finset
open scoped Classical

variable {α : Type} {w : ℕ → α} {n C : ℕ}

theorem shift_window {l i j : ℕ} (h : window w (l+1) i = window w (l+1) j) :
    window w l (i+1) = window w l (j+1) := by
  apply window_eq_iff.mpr
  intro r hr
  rw [Nat.add_assoc, Nat.add_assoc]
  exact window_eq_iff.mp h _ (by omega)

namespace Marks

variable (m : Marks w n C)

def marked (i : ℕ) : Prop := window w m.l i ∈ m.types

theorem exists_gap (i : ℕ) : ∃ r : ℕ, 0 < r ∧ m.marked (i+r) := by
  obtain ⟨j, hij, hj⟩ := m.recurrent i
  exact ⟨j-i, by omega, by rw [show i+(j-i)=j by omega]; exact hj⟩

def gap (i : ℕ) : ℕ := Nat.find (m.exists_gap i)

theorem gap_pos (i : ℕ) : 0 < m.gap i := (Nat.find_spec (m.exists_gap i)).1

theorem gap_marked (i : ℕ) : m.marked (i+m.gap i) := (Nat.find_spec (m.exists_gap i)).2

theorem gap_min {i r : ℕ} (hr : 0 < r) (h : m.marked (i+r)) : m.gap i ≤ r :=
  Nat.find_min' (m.exists_gap i) ⟨hr, h⟩

theorem gap_unmarked {i r : ℕ} (hr : 0 < r) (h : r < m.gap i) : ¬ m.marked (i+r) :=
  fun h' => (m.gap_min hr h').not_gt h

theorem propagate {i j d : ℕ} (he : window w m.l i = window w m.l j)
    (hu : ∀ r < d, ¬ m.marked (i+r)) : window w m.l (i+d) = window w m.l (j+d) := by
  induction d with
  | zero => simpa
  | succ d ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    exact shift_window (m.deterministic _ _ (hu d (by omega)) (ih fun r hr => hu r (by omega)))

theorem gap_le (i : ℕ) : m.gap i ≤ C*n + 1 := by
  obtain ⟨s, hs, hw⟩ := m.count
  have hcard : (Ico 1 (m.gap i)).card ≤ s.card := by
    refine card_le_card_of_injOn (fun r => window w m.l (i+r)) (fun r _ => hw _) ?_
    have haux (r t : ℕ) (hr : r ∈ Ico 1 (m.gap i)) (ht : t ∈ Ico 1 (m.gap i))
        (h : window w m.l (i+r) = window w m.l (i+t)) (hrt : r < t) : False := by
      rw [mem_Ico] at hr ht
      have hp := m.propagate (d := m.gap i - t) h (by
        intro j hj
        rw [Nat.add_assoc]
        exact m.gap_unmarked (by omega) (by omega))
      rw [Nat.add_assoc, Nat.add_assoc, show t+(m.gap i-t)=m.gap i by omega] at hp
      apply m.gap_unmarked (i := i) (r := r+(m.gap i-t)) (by omega) (by omega)
      rw [marked, hp]
      exact m.gap_marked i
    intro r hr t ht hrt
    exact le_antisymm (le_of_not_gt (haux t r ht hr hrt.symm)) (le_of_not_gt (haux r t hr ht hrt))
  rw [Nat.card_Ico] at hcard
  omega

theorem eq_until_gap {i j r : ℕ} (h : window w (m.l+1) i = window w (m.l+1) j)
    (hr : 0 < r) (hle : r ≤ m.gap i) :
    window w m.l (i+r) = window w m.l (j+r) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [Nat.succ_eq_add_one, Nat.add_comm d, ← Nat.add_assoc, ← Nat.add_assoc]
  apply m.propagate (shift_window h)
  intro t ht
  rw [Nat.add_assoc]
  exact m.gap_unmarked (by omega) (by omega)

theorem gap_eq {i j : ℕ} (h : window w (m.l+1) i = window w (m.l+1) j) :
    m.gap i = m.gap j := by
  have aux {i j : ℕ} (h : window w (m.l+1) i = window w (m.l+1) j) :
      m.gap j ≤ m.gap i := by
    apply m.gap_min (m.gap_pos i)
    rw [marked, ← m.eq_until_gap h (m.gap_pos i) le_rfl]
    exact m.gap_marked i
  exact le_antisymm (aux h.symm) (aux h)

theorem gap_word_eq {i j : ℕ} (h : window w (m.l+1) i = window w (m.l+1) j) :
    window w (m.gap i) i = window w (m.gap i) j := by
  apply window_eq_iff.mpr
  intro r hr
  by_cases hr0 : r = 0
  · subst r
    exact window_eq_iff.mp h 0 (by omega)
  have hu := m.gap_unmarked (Nat.pos_of_ne_zero hr0) hr
  have he := m.deterministic _ _ hu (m.eq_until_gap h (Nat.pos_of_ne_zero hr0) hr.le)
  simpa using window_eq_iff.mp he 0 (by omega)

def nearby (i : ℕ) : Finset ℕ :=
  (Icc 1 (n/4)).filter (fun r => m.marked (i+r))

def step (i : ℕ) : ℕ :=
  if h : (m.nearby i).Nonempty then (m.nearby i).max' h else m.gap i

theorem step_cases (i : ℕ) :
    (m.step i ∈ m.nearby i ∧ ∀ t ∈ m.nearby i, t ≤ m.step i) ∨
    (m.step i = m.gap i ∧ n/4 < m.step i) := by
  unfold step
  split
  next h => exact Or.inl ⟨max'_mem _ h, fun t ht => le_max' _ _ ht⟩
  next h =>
    refine Or.inr ⟨rfl, lt_of_not_ge fun hh => h ⟨m.gap i, mem_filter.mpr ?_⟩⟩
    exact ⟨mem_Icc.mpr ⟨m.gap_pos i, hh⟩, m.gap_marked i⟩

theorem step_spec (i : ℕ) :
    0 < m.step i ∧ m.step i ≤ (C+1)*n + 1 ∧ m.marked (i+m.step i) := by
  rw [Nat.add_mul, one_mul]
  rcases m.step_cases i with ⟨hm, -⟩ | ⟨h, -⟩
  · obtain ⟨ha, hb⟩ := mem_filter.mp hm
    rw [mem_Icc] at ha
    exact ⟨ha.1, by omega, hb⟩
  · rw [h]
    exact ⟨m.gap_pos i, by have := m.gap_le i; omega, m.gap_marked i⟩

theorem two_steps (i : ℕ) : n/4 < m.step i + m.step (i+m.step i) := by
  rcases m.step_cases i with ⟨-, hm⟩ | ⟨-, h⟩
  · have hs := m.step_spec (i+m.step i)
    by_contra! h
    have ht := hm (m.step i + m.step (i+m.step i)) (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by omega, h⟩, by rw [← Nat.add_assoc]; exact hs.2.2⟩)
    omega
  · omega

def point : ℕ → ℕ
  | 0 => 0
  | r+1 => point r + m.step (point r)

theorem point_marked (r : ℕ) : m.marked (m.point r) := by
  cases r with
  | zero => exact m.first
  | succ r => exact (m.step_spec (m.point r)).2.2

theorem point_upper (r : ℕ) : m.point r ≤ r * ((C+2)*n) := by
  have hn := m.high
  induction r with
  | zero => simp [point]
  | succ r ih =>
    rw [point, Nat.succ_mul]
    apply Nat.add_le_add ih
    have := (m.step_spec (m.point r)).2.1
    rw [Nat.add_mul, one_mul] at this
    rw [Nat.add_mul, Nat.two_mul]
    omega

theorem point_lower (r : ℕ) : r*n ≤ m.point (8*r) := by
  have aux (s : ℕ) : m.point s + n/4 + 1 ≤ m.point (s+2) := by
    rw [point, point]
    have := m.two_steps (m.point s)
    omega
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul, Nat.mul_succ]
    have a := aux (8*r)
    have b := aux (8*r+2)
    have c := aux (8*r+4)
    have d := aux (8*r+6)
    norm_num [Nat.add_assoc] at b c d
    omega

end Marks
end Champernowne.Digits
