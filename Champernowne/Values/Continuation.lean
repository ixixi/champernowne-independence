module

public import Champernowne.Values.Mahler

/-! # From a continued scalar Mahler germ to the punctured identities

A meromorphic continuation may take arbitrary assigned values at poles. We
propagate the equation by the identity principle for meromorphic functions.
-/

@[expose] public noncomputable section

namespace Champernowne

open OrbitProof Polynomial Filter Topology FormalMultilinearSeries

variable {q s : ℕ} {D : k[X]} {P : Fin s → k[X]} {f : ℂ → ℂ} {a : ℂ}

/-- The scalar equation near the origin propagates across all intermediate
poles as an identity on a punctured neighborhood of each point of the disc. -/
theorem MahlerEquation.of_meromorphic (hq : 2 ≤ q)
    (hf : MeromorphicOn f (Metric.ball 0 1))
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), aeval z D * f z =
      ∑ j, aeval z (P j) * f (z ^ (q ^ (j.val + 1)))) :
    MahlerEquation q Fin.val D P f := by
  let p (j : Fin s) := q ^ (j.val + 1)
  let h (z : ℂ) := aeval z D * f z - ∑ j, aeval z (P j) * f (z ^ p j)
  have hm : MeromorphicOn h (Metric.ball 0 1) := by
    intro z hz
    have hp (j : Fin s) : z ^ p j ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_pow]
      rw [Metric.mem_ball, dist_zero_right] at hz
      exact pow_lt_one₀ (norm_nonneg _) hz (pow_ne_zero _ (by omega : q ≠ 0))
    have hj (j : Fin s) : MeromorphicAt (fun w => aeval w (P j) * f (w ^ p j)) z :=
      (Mahler.analytic_poly _ _).meromorphicAt.mul
        ((hf _ (hp j)).comp_analyticAt (g := fun w : ℂ => w ^ p j)
          (analyticAt_id.fun_pow _))
    exact ((Mahler.analytic_poly _ _).meromorphicAt.mul (hf z hz)).sub
      (MeromorphicAt.fun_sum (G := fun j w => aeval w (P j) * f (w ^ p j)) (fun j _ => hj j))
  have h0 : meromorphicOrderAt h 0 = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr ((he.filter_mono nhdsWithin_le_nhds).mono
      fun _ hz => sub_eq_zero.mpr hz)
  intro a ha
  have h' := hm.meromorphicOrderAt_eq_top_of_isPreconnected
    (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self one_pos)
    (show a ∈ Metric.ball (0 : ℂ) 1 by simpa using ha) h0
  exact (meromorphicOrderAt_eq_top_iff.mp h').mono fun _ hz => sub_eq_zero.mp hz

/-- The analytic inputs at the origin may be supplied by a convergent
scalar series with individually algebraic coefficients. -/
theorem IsMahlerValue.of_meromorphic {c : ℕ → ℂ} (hc : ∀ n, c n ∈ k)
    (hs : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n => c n * z ^ n) (f z))
    (hq : 2 ≤ q) (hD : D ≠ 0) (hf : MeromorphicOn f (Metric.ball 0 1))
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), aeval z D * f z =
      ∑ j, aeval z (P j) * f (z ^ (q ^ (j.val + 1))))
    (ha : a ∈ k) (ha' : ‖a‖ < 1) (hfa : AnalyticAt ℂ f a) :
    IsMahlerValue (f a) := by
  have hs' : HasFPowerSeriesAt f (ofScalars ℂ c) 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    simpa only [coeff_ofScalars, smul_eq_mul, mul_comm, zero_add] using hs
  refine ⟨a, ha, ha', f, hfa, rfl, hs'.analyticAt, ?_, q, hq, s, D, hD, P,
    MahlerEquation.of_meromorphic hq hf he⟩
  intro n
  have h := congrArg (fun t : FormalMultilinearSeries ℂ ℂ ℂ => t.coeff n)
    (hs'.eq_formalMultilinearSeries hs'.analyticAt.hasFPowerSeriesAt)
  simp only [coeff_ofScalars] at h
  rw [eq_div_iff (by exact_mod_cast n.factorial_ne_zero)] at h
  rw [← h]
  exact k.mul_mem (hc _) (k.natCast_mem _)

end Champernowne
