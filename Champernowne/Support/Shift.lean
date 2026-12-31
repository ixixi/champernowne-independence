module

public import Champernowne.Support.Realize
public import Champernowne.Transfer.Rate

/-! # Rate of the quotient of a substituted row by its original coordinate -/

@[expose] public noncomputable section
namespace Champernowne.Support

open Filter NumberField OrbitProof Real Finset
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Topology

variable {F : Ultrafilter ℕ} {N : ℕ → ℕ} {K : NumField} [NumberField K]

theorem height_rate {z : SeqField F K} {H : ℝ} (h : SeqHeight N H z) :
    Rate N (-(H / mainWeight K)) (toComplexSeq F K z) := by
  have hu : ∀ᶠ n in (F : Filter ℕ), ‖seqOut (toComplexSeq F K z) n‖ ≤
      Real.exp (-(-(H / mainWeight K)) * N n) := by
    filter_upwards [seqHeight_iff.mp h, seqOut_toComplexSeq z] with n hn he
    rw [he, neg_neg, div_mul_eq_mul_div]
    by_cases hh : K.val (seqOut z n) = 0
    · rw [hh, norm_zero]
      exact (exp_pos _).le
    rw [← log_le_iff_le_exp (norm_pos_iff.mpr hh)]
    apply (le_abs_self _).trans
    exact (main_log_le_height _).trans (div_le_div_of_nonneg_right hn mainWeight_pos.le)
  simpa only [seqOut_eq] using (Rate.of_bound (F := F) hu)

theorem inv_height {z : SeqField F K} {H : ℝ} (h : SeqHeight N H z) :
    SeqHeight N H z⁻¹ := by
  rw [seqHeight_iff] at *
  filter_upwards [h, seqOut_inv z] with n hn he
  rwa [he, Pi.inv_apply, height_inv]

theorem shifted_rate {Γ : Type} [AddCommGroup Γ]
    (P : UnitFrame K (SeqField F K) Γ) (hN : Tendsto N (F : Filter ℕ) atTop)
    (hu : ∀ g, Rate N (P.w g) (toComplexSeq F K (P.u g)))
    {z : SeqField F K} {H : ℝ} (hz : SeqHeight N H z)
    {f : SeqField F ℂ} {r : ℝ} (hf : Rate N r f) (h g : Γ) :
    Rate N (r - P.w g - H / mainWeight K)
      ((toComplexSeq F K (P.u h) * f) / toComplexSeq F K (z * P.u (h+g))) := by
  obtain ⟨c, hc, he⟩ := P.mul (h+g) (-g)
  rw [add_neg_cancel_right, Algebra.smul_def] at he
  have hu' : P.u h / P.u (h+g) = algebraMap K (SeqField F K) c⁻¹ * P.u (-g) := by
    rw [div_eq_iff (P.u_ne _), mul_assoc, mul_comm (P.u (-g)), he, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hc, map_one, one_mul]
  have hconst : Rate N 0 (toComplexSeq F K (algebraMap K (SeqField F K) c⁻¹)) :=
    Rate.const hN (K.val c⁻¹)
  have hrate := ((hconst.mul (hu (-g))).mul hf).mul (height_rate (inv_height hz))
  rw [← map_mul, ← hu', map_div₀, map_inv₀, map_neg, zero_add, add_comm (-P.w g) r,
    ← sub_eq_add_neg, ← sub_eq_add_neg] at hrate
  rw [map_mul]
  convert hrate using 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end Champernowne.Support
