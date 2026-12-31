module

public import Champernowne.Blocks.Formula

/-!
# Formal series at strictly increasing weights
-/

@[expose] public noncomputable section

namespace Champernowne

open Filter HahnSeries

variable {L : Type} [Field L] (w : ℕ → ℝ) (u : ℕ → L) (hw : StrictMono w)

/-- The series whose coefficient at weight `w i` is `u i`. -/
def formalSeries : HahnSeries ℝ L := by
  classical
  refine ⟨fun r => if h : r ∈ Set.range w then u h.choose else 0, ?_⟩
  have h := (Set.isPWO_of_wellQuasiOrderedLE (Set.univ : Set ℕ)).image_of_monotone hw.monotone
  rw [Set.image_univ] at h
  apply h.mono
  intro r hr
  by_contra h
  exact hr (dite_eq_right h)

theorem formalSeries_coeff (t : ℕ) : (formalSeries w u hw).coeff (w t) = u t := by
  classical
  have h := Set.mem_range_self (f := w) t
  simp only [formalSeries, dite_eq_left h, hw.injective h.choose_spec]

theorem formalSeries_zero {r : ℝ} (hr : r ∉ Set.range w) :
    (formalSeries w u hw).coeff r = 0 := by
  classical
  simp only [formalSeries, dite_eq_right hr]

theorem formalSeries_mem {r : ℝ} (hr : (formalSeries w u hw).coeff r ≠ 0) :
    ∃ t, w t = r := by
  by_contra h
  exact hr (formalSeries_zero w u hw h)

theorem formalSeries_finite (h : Tendsto w atTop atTop) (m : ℝ) :
    {r | (formalSeries w u hw).coeff r ≠ 0 ∧ r < m}.Finite := by
  obtain ⟨k, hk⟩ := (h.eventually (eventually_ge_atTop m)).exists
  apply ((Set.finite_Iio k).image w).subset
  rintro r ⟨hr, hr'⟩
  obtain ⟨t, rfl⟩ := formalSeries_mem w u hw hr
  exact ⟨t, hw.lt_iff_lt.mp (lt_of_lt_of_le hr' hk), rfl⟩

end Champernowne
