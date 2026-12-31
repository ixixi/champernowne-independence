module

public import Champernowne.Values.Basic

/-! # A criterion for sign series -/

@[expose] public noncomputable section

namespace Champernowne

open OrbitProof Polynomial Filter Topology FormalMultilinearSeries

theorem isMahlerValue_of_sign_series (t : ℕ → ℕ) {α : ℂ} (hα : α ∈ k) (ha : ‖α‖ < 1)
    (he : ∀ z : ℂ, ‖z‖ < 1 →
      (∑' j, (-1 : ℂ) ^ t j * z ^ j) = (1 - z) * (∑' j, (-1 : ℂ) ^ t j * (z^2) ^ j)) :
    IsMahlerValue (∑' j, (-1 : ℂ) ^ t j * α ^ j) := by
  let c (j : ℕ) := (-1 : ℂ) ^ t j
  let p := ofScalars ℂ c
  have hr : 1 ≤ p.radius := by
    simpa using p.le_radius_of_bound 1 (r := 1) (fun n => by simp [p, c])
  have hs := p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hr)
  have h0 := hs.analyticAt
  have hf (z : ℂ) : p.sum z = ∑' j, (-1 : ℂ) ^ t j * z ^ j :=
    ofScalars_sum_eq c z
  refine ⟨α, hα, ha, p.sum, ?_, hf α, h0, ?_, 2, le_rfl, 1, 1, one_ne_zero,
    (fun _ => 1 - X), ?_⟩
  · apply hs.analyticOnNhd
    apply lt_of_lt_of_le _ hr
    simpa [edist_dist] using ENNReal.ofReal_lt_one.mpr ha
  · intro n
    have h := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ => q.coeff n)
      (hs.hasFPowerSeriesAt.eq_formalMultilinearSeries h0.hasFPowerSeriesAt)
    simp only [p, coeff_ofScalars] at h
    rw [eq_div_iff (by exact_mod_cast n.factorial_ne_zero)] at h
    rw [← h]
    exact k.mul_mem (k.pow_mem (k.neg_mem (k.one_mem)) (t n)) (k.natCast_mem _)
  · intro a ha'
    filter_upwards [((isOpen_lt continuous_norm continuous_const).eventually_mem ha').filter_mono
      nhdsWithin_le_nhds] with z hz
    simpa [hf] using he z hz

end Champernowne
