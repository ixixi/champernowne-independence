module

public import Champernowne.Values.Basic

/-! # Extracting derivatives from a cleared functional equation -/

@[expose] public noncomputable section

namespace Champernowne.Mahler

open OrbitProof Polynomial Filter Topology Finset

variable {f g : ℂ → ℂ} {a : ℂ} {D : k[X]}

theorem analytic_poly (D : k[X]) (a : ℂ) : AnalyticAt ℂ (fun z => aeval z D) a :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (Eventually.of_forall fun z => (D.hasDerivAt_aeval z).differentiableAt)

theorem analytic_jet (hf : AnalyticAt ℂ f a) (n : ℕ) : AnalyticAt ℂ (iteratedDeriv n f) a := by
  induction n with
  | zero => simpa
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem analytic_pow (p : ℕ) (hf : AnalyticAt ℂ f (a ^ p)) :
    AnalyticAt ℂ (fun z => f (z ^ p)) a :=
  hf.comp (f := fun z : ℂ => z ^ p) (analyticAt_id.fun_pow p)

theorem analytic_sum {ι : Type} [Fintype ι] {u : ι → ℂ → ℂ} (hu : ∀ i, AnalyticAt ℂ (u i) a) :
    AnalyticAt ℂ (fun z => ∑ i, u i z) a := by
  simpa only [← Finset.sum_apply] using univ.analyticAt_sum (f := u) (fun i _ => hu i)

theorem germ_of_punctured (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (he : f =ᶠ[𝓝[≠] a] g) : f =ᶠ[𝓝 a] g := by
  have h := tendsto_nhds_unique_of_eventuallyEq
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) he
  filter_upwards [eventually_nhdsWithin_iff.mp he] with z hz
  rcases eq_or_ne z a with rfl | hn
  · exact h
  · exact hz hn

theorem jet_poly (D : k[X]) (n : ℕ) (a : ℂ) :
    iteratedDeriv n (fun z => aeval z D) a = aeval a (derivative^[n] D) := by
  induction n generalizing D with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply,
      show deriv (fun z : ℂ => aeval z D) = fun z => aeval z (derivative D) from
        funext fun _ => D.deriv_aeval]
    exact ih _

theorem poly_order (hD : D ≠ 0) (a : ℂ) :
    ∃ r : ℕ, aeval a (derivative^[r] D) ≠ 0 ∧
      ∀ i < r, aeval a (derivative^[i] D) = 0 := by
  classical
  have he : ∃ r : ℕ, aeval a (derivative^[r] D) ≠ 0 := by
    refine ⟨D.natDegree, ?_⟩
    have h := natDegree_iterate_derivative D D.natDegree
    rw [Nat.sub_self] at h
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h), aeval_C,
      coeff_iterate_derivative, zero_add, coeff_natDegree, Nat.descFactorial_self, nsmul_eq_mul,
      map_mul, map_natCast]
    exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) ((_root_.map_ne_zero _).mpr (leadingCoeff_ne_zero.mpr hD))
  exact ⟨Nat.find he, Nat.find_spec he, fun i hi => not_not.mp (Nat.find_min he hi)⟩

theorem recover (S : Subring ℂ) (hf : AnalyticAt ℂ f a) (r n : ℕ)
    (hD : ∀ i < r, aeval a (derivative^[i] D) = 0)
    (hd : ∀ i : ℕ, aeval a (derivative^[i] D) ∈ S)
    (hc : let c := ((r + n).choose r : ℂ) * aeval a (derivative^[r] D)
          c ≠ 0 ∧ c⁻¹ ∈ S)
    (hl : ∀ i < n, iteratedDeriv i f a ∈ S)
    (he : iteratedDeriv (r+n) ((fun z => aeval z D) * f) a ∈ S) :
    iteratedDeriv n f a ∈ S := by
  let u (i : ℕ) := ((r+n).choose i : ℂ) * aeval a (derivative^[i] D) *
    iteratedDeriv (r + n - i) f a
  let t := range (r+n+1)
  have hr : r ∈ t := mem_range.mpr (by omega)
  rw [iteratedDeriv_mul (analytic_poly D a).contDiffAt hf.contDiffAt] at he
  simp only [jet_poly] at he
  change ∑ i ∈ t, u i ∈ S at he
  rw [← sum_erase_add t u hr] at he
  have ht : ∑ i ∈ t.erase r, u i ∈ S := by
    apply S.sum_mem
    intro i hi
    have hne := (mem_erase.mp hi).1
    unfold u
    rcases lt_or_gt_of_ne hne with h | h
    · simp [hD i h]
    · have := mem_range.mp (mem_erase.mp hi).2
      exact S.mul_mem (S.mul_mem (natCast_mem S _) (hd i)) (hl _ (by omega))
  have hu : u r ∈ S := by simpa using S.sub_mem he ht
  have hx := S.mul_mem hc.2 hu
  simpa only [u, Nat.add_sub_cancel_left, inv_mul_cancel_left₀ hc.1] using hx

theorem jet_comp_pow (S : Subring ℂ) (ha : a ∈ S) {p : ℕ} (hp : 0 < p)
    (hf : AnalyticAt ℂ f (a ^ p)) (n : ℕ)
    (hl : ∀ i : ℕ, i ≤ n → (a = 0 → p * i ≤ n) → iteratedDeriv i f (a ^ p) ∈ S) :
    iteratedDeriv n (fun z => f (z ^ p)) a ∈ S := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    cases n with
    | zero => simpa using hl 0 le_rfl (by simp)
    | succ n =>
      have he : deriv (fun z => f (z ^ p)) =ᶠ[𝓝 a]
          (fun z => (p : ℂ) * z ^ (p-1)) * (fun z => deriv f (z ^ p)) := by
        have ht : Tendsto (fun z : ℂ => z ^ p) (𝓝 a) (𝓝 (a ^ p)) := (continuousAt_id.pow _)
        filter_upwards [ht.eventually hf.eventually_analyticAt] with z hz
        rw [Pi.mul_apply, mul_comm]
        exact (hz.differentiableAt.hasDerivAt.comp z (hasDerivAt_pow p z)).deriv
      rw [iteratedDeriv_succ', he.iteratedDeriv_eq,
        iteratedDeriv_mul (show AnalyticAt ℂ (fun z : ℂ => p * z ^ (p-1)) a from
          analyticAt_const.mul (analyticAt_id.fun_pow (p-1))).contDiffAt
          (analytic_pow p hf.deriv).contDiffAt]
      apply S.sum_mem
      intro i hi
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
      by_cases hz : a = 0 ∧ i < p - 1
      · simp only [hz.1, zero_pow (Nat.sub_ne_zero_of_lt hz.2), mul_zero, zero_mul]
        exact S.zero_mem
      refine S.mul_mem (S.mul_mem (natCast_mem S _) (S.mul_mem (natCast_mem S _)
        (S.mul_mem (natCast_mem S _) (S.pow_mem ha _)))) (ih (n - i) (by omega) hf.deriv ?_)
      intro j hj hj'
      rw [← iteratedDeriv_succ']
      refine hl _ (by omega) (fun h0 => ?_)
      have := hj' h0
      have := not_lt.mp fun h => hz ⟨h0, h⟩
      have := mem_range.mp hi
      rw [Nat.mul_succ]
      omega

end Champernowne.Mahler
