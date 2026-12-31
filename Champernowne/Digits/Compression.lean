module

public import Champernowne.Digits.Overlap

/-! # Compression at one scale, simultaneously for every precision -/

@[expose] public noncomputable section
namespace Champernowne.Digits
open Finset
open scoped Classical

variable {K : NumField} [NumberField K] {H : ℝ} {a : ℂ} {w : ℕ → ℂ} {n C : ℕ}

def slots (C d : ℕ) : ℕ := (2*C+2)*(2*C+2+d)

def cost (C : ℕ) (H : ℝ) : ℝ := (C + 10)*(Real.log 2 + 2*H)

theorem cost_nonneg (C : ℕ) (hH : 0 ≤ H) : 0 ≤ cost C H := by
  have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  unfold cost
  positivity

/-- A finite list of weight pairs. Both the list and the cut positions are
chosen before the number of summands is specified. -/
structure Sheet (K : NumField) (H : ℝ) (a : ℂ) (w : ℕ → ℂ) (n C D : ℕ) where
  y : Fin D → ℂ × ℂ
  bound : ∀ j, Budget K (cost C H * n) (y j).1 ∧ Budget K (cost C H * n) (y j).2
  point : ℕ → ℕ
  upper : ∀ r, point r ≤ r * ((C+2)*n)
  lower : ∀ r, r*n ≤ point (8*r)
  select : ℕ → Fin D
  value : ∀ r, segment a w 0 (point r) =
    ∑ j ∈ range r, ((y (select j)).1 * a^(point j) +
      (y (select j)).2 * a^(point (j+1)))

namespace Marks
variable (m : Marks w n C)

abbrev Key := (Fin m.l → ℂ) × ((Fin m.l → ℂ) ⊕ ℂ)

def key (i : ℕ) : m.Key :=
  (window w m.l i, if m.step i ≤ n/4
    then Sum.inl (window w m.l (i+m.step i)) else Sum.inr (w (i+m.l)))

theorem key_mem {s : Finset ℂ} (hs : ∀ j, w j ∈ s) (r : ℕ) :
    m.key (m.point r) ∈ m.types ×ˢ (m.types.disjSum s) := by
  refine mem_product.mpr ⟨m.point_marked r, ?_⟩
  let i := m.point r
  simp only [key]
  split
  · exact inl_mem_disjSum.mpr (m.step_spec i).2.2
  · exact inr_mem_disjSum.mpr (hs (i+m.l))

theorem weights_key (hH : 0 ≤ H) (ha : Budget K H a) (habs : ‖a‖ < 1)
    (hw : ∀ i, Budget K H (w i)) (key : m.Key) :
    ∃ y : ℂ × ℂ, (Budget K (cost C H * n) y.1 ∧ Budget K (cost C H * n) y.2) ∧
      ∀ i, m.key i = key → segment a w i (m.step i) = y.1 + a^(m.step i) * y.2 := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hz : Budget K (cost C H * n) 0 := Budget.zero
    (mul_nonneg (cost_nonneg C hH) (by positivity))
  by_cases hj : ∃ j, m.key j = key
  · obtain ⟨j, rfl⟩ := hj
    by_cases hs : m.step j ≤ n/4
    · let u : ℕ → ℂ := fun r => w (j+r)
      let v : ℕ → ℂ := fun r => w (j + m.step j + r)
      obtain ⟨A, B, hA, hB, hval⟩ := overlap_weights hH ha habs
        (show ∀ i, Budget K H (u i) from fun i => hw _) (show ∀ i, Budget K H (v i) from fun i => hw _) m.high
      have hle : 10*(Real.log 2 + 2*H)*n ≤ cost C H * n := by
        unfold cost
        gcongr
        simp
      refine ⟨(A, B), ⟨hA.mono hle, hB.mono hle⟩, ?_⟩
      intro i hi
      have his : m.step i ≤ n/4 := by
        by_contra hh
        simp [Marks.key, hh, hs] at hi
      simp only [Marks.key, ite_eq_left hs, ite_eq_left his, Prod.mk.injEq, Sum.inl.injEq] at hi
      obtain ⟨hl, hr⟩ := hi
      have hlen : 2*m.step i ≤ m.l := by have := m.low; omega
      have hov : Overlap u v m.l (m.step i) := by
        refine ⟨(m.step_spec i).1, hlen, ?_⟩
        intro r hr'
        unfold u v
        rw [← window_eq_iff.mp hl _ hr', ← window_eq_iff.mp hr _ (by omega), Nat.add_assoc]
      rw [← hval _ hov]
      apply segment_congr
      intro r hr'
      rw [Nat.zero_add]
      exact window_eq_iff.mp hl _ (by omega)
    · have hgj : m.step j = m.gap j := by
        rcases m.step_cases j with ⟨h,-⟩ | ⟨h,-⟩
        · exact (hs (mem_Icc.mp (mem_filter.mp h).1).2).elim
        · exact h
      have hle : (m.step j : ℝ) ≤ (C + 2 : ℝ)*n := by
        exact_mod_cast (show m.step j ≤ (C+2)*n by
          have := (m.step_spec j).2.1
          have := m.high
          rw [Nat.add_mul, Nat.two_mul]
          have := (m.step_spec j).2.1
          rw [Nat.add_mul, one_mul] at this
          omega)
      have hbd : Budget K (cost C H*n) (segment a w j (m.step j)) := by
        refine (segment_budget ha hw _ _).mono ?_
        unfold cost
        rw [mul_right_comm]
        nlinarith [mul_le_mul_of_nonneg_left hle (show 0 ≤ Real.log 2 + 2*H by positivity),
          mul_nonneg (show 0 ≤ Real.log 2 + 2*H by positivity) (Nat.cast_nonneg (α := ℝ) n)]
      refine ⟨(_, 0), ⟨hbd, hz⟩, ?_⟩
      intro i hi
      have his : ¬ m.step i ≤ n/4 := by
        intro hh
        simp [Marks.key, hh, hs] at hi
      have hgi : m.step i = m.gap i := by
        rcases m.step_cases i with ⟨h,-⟩ | ⟨h,-⟩
        · exact (his (mem_Icc.mp (mem_filter.mp h).1).2).elim
        · exact h
      simp only [Marks.key, ite_eq_right hs, ite_eq_right his, Prod.mk.injEq, Sum.inr.injEq] at hi
      have he : window w (m.l+1) i = window w (m.l+1) j := by
        apply window_eq_iff.mpr
        intro r hr
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hr|rfl
        · exact window_eq_iff.mp hi.1 _ hr
        · exact hi.2
      simp only [mul_zero, add_zero, hgj, hgi, ← m.gap_eq he]
      exact segment_congr (window_eq_iff.mp (m.gap_word_eq he))
  · exact ⟨(0,0), ⟨hz, hz⟩, fun i hi => (hj ⟨i, hi⟩).elim⟩

include m in
theorem sheet (hH : 0 ≤ H) (ha : Budget K H a) (habs : ‖a‖ < 1)
    (hw : ∀ i, Budget K H (w i)) {s : Finset ℂ} (hs : ∀ j, w j ∈ s) :
    Nonempty (Sheet K H a w n C (slots C s.card)) := by
  let t := m.types ×ˢ (m.types.disjSum s)
  have ht : t.card ≤ slots C s.card := by
    rw [show t.card = _ from card_product _ _, card_disjSum, slots]
    exact Nat.mul_le_mul m.few (Nat.add_le_add_right m.few _)
  obtain ⟨e⟩ : Nonempty (t ↪ Fin (slots C s.card)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using ht)
  choose Y hY hval using m.weights_key hH ha habs hw
  let y : Fin (slots C s.card) → ℂ × ℂ :=
    Function.extend e (fun x : t => Y x.val) (fun _ => (0,0))
  let k (r : ℕ) : t := ⟨_, m.key_mem hs r⟩
  let select (r : ℕ) := e (k r)
  refine ⟨⟨y, ?_, m.point, m.point_upper, m.point_lower, select, ?_⟩⟩
  · intro j
    unfold y
    by_cases hj : ∃ x, e x = j
    · obtain ⟨x, rfl⟩ := hj
      rw [e.injective.extend_apply]
      exact hY _
    · rw [Function.extend_apply' _ _ j hj]
      have hz : Budget K (cost C H*n) 0 :=
        Budget.zero (mul_nonneg (cost_nonneg C hH) (Nat.cast_nonneg _))
      exact ⟨hz, hz⟩
  · intro r
    induction r with
    | zero => simp [point, segment]
    | succ r ih =>
      have hy : y (select r) = Y (m.key (m.point r)) := e.injective.extend_apply _ _ (k r)
      rw [sum_range_succ, point, segment_add, ih, Nat.zero_add, hy,
        hval (m.key (m.point r)) _ rfl, pow_add]
      ring

end Marks
end Champernowne.Digits
