module

public import Champernowne.Values.Row

/-! # Taylor approximation on a regular Mahler orbit -/

@[expose] public noncomputable section

namespace Champernowne.Mahler

open OrbitProof Polynomial Filter Topology Finset NumberField FormalMultilinearSeries

variable {q : ℕ} {a : ℂ} {K : NumField} [NumberField K] {m : ℕ}
  {f : ℂ → ℂ}

def scale (q n : ℕ) := q ^ Nat.log q n

theorem scale_large (hq : 2 ≤ q) (n : ℕ) : n < q * scale q n := by
  simpa only [scale, pow_succ'] using Nat.lt_pow_succ_log_self (b := q) hq n

theorem scale_atTop (hq : 2 ≤ q) : Tendsto (scale q) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (q*k)] with n hn
  exact le_of_lt (lt_of_mul_lt_mul_left' (hn.trans_lt (scale_large hq n)))

theorem taylor_term (hf : AnalyticAt ℂ f 0) (ha : ‖a‖ < 1) (hq : 2 ≤ q)
    (A : ℕ) : ∃ r, ∀ᶠ n in atTop,
    ‖f (a ^ scale q n) - ∑ j ∈ range r, (iteratedDeriv j f 0 / j.factorial) *
      a ^ (scale q n * j)‖ ≤ Real.exp (-(A : ℝ) * n) := by
  obtain ⟨r, hr⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ha).eventually_le_const
      (Real.exp_pos (-((A : ℝ)+1) * q))).exists
  obtain ⟨C, hC, h⟩ := (hf.hasFPowerSeriesAt.isBigO_sub_partialSum_pow r).exists_pos
  have ht := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha).comp (scale_atTop hq)
  refine ⟨r, ?_⟩
  filter_upwards [ht.eventually h.bound, exp_reserve A C] with n hn hh
  have hq' : (n : ℝ) ≤ q * (scale q n : ℝ) := by exact_mod_cast (scale_large hq n).le
  have hsmall : (‖a‖ ^ scale q n)^r ≤ Real.exp (-((A : ℝ)+1) * n) := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    apply (pow_le_pow_left₀ (by positivity) hr _).trans
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    convert mul_le_mul_of_nonpos_left hq' (neg_nonpos.mpr (by positivity :
      (0 : ℝ) ≤ (A : ℝ) + 1)) using 1
    ring
  simp only [Function.comp_apply, zero_add, partialSum, apply_eq_pow_smul_coeff,
    coeff_ofScalars, smul_eq_mul, Real.norm_eq_abs, abs_norm, norm_pow] at hn
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hsmall hC.le).trans hh)
  convert hn using 4
  rw [pow_mul, mul_comm]

theorem taylor_mem (hf : AnalyticAt ℂ f 0) (hcoeff : ∀ i, iteratedDeriv i f 0 ∈ K)
    (hKa : a ∈ K) (hm : IsAuxUnit m a) (ha : ‖a‖ < 1) (hq : 2 ≤ q) :
    (fun n => f (a ^ scale q n)) ∈ repRing id strictMono_id K m := by
  have ht := hf.continuousAt.tendsto.comp
    ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha).comp (scale_atTop hq))
  constructor
  · refine ⟨Unit, inferInstance, fun _ _ => 1, fun _ =>
      ⟨fun _ => one_mem _, HeightO.const strictMono_id _⟩, ?_⟩
    intro A
    obtain ⟨r, hr⟩ := taylor_term hf ha hq A
    let c (j : ℕ) := iteratedDeriv j f 0 / j.factorial
    refine ⟨Fin r, inferInstance, fun _ => (), fun j _ => c j,
      fun j n => a^(scale q n * j.val),
      fun j => ⟨fun _ => K.div_mem (hcoeff _) (K.natCast_mem _), Set.finite_range_const⟩, ?_, ?_⟩
    · intro j
      refine unitSeq_pow hKa hm _ ⟨j.val, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self q hn.ne')
    filter_upwards [hr] with n hn
    simpa only [one_mul, id_eq, c, Fin.sum_univ_eq_sum_range
      (fun j => iteratedDeriv j f 0 / j.factorial * a ^ (scale q n * j))] using hn
  · obtain ⟨C, hC⟩ := ExpO.const strictMono_id ((‖f 0‖ + 1 : ℝ) : ℂ)
    refine ⟨C, ?_⟩
    filter_upwards [ht.norm.eventually_le_const (lt_add_one _), hC] with n hn h
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
    exact hn.trans h

namespace System

variable {I : Type} [Fintype I] (A : System I) (U : I → ℂ → ℂ) (b : k)

theorem represented_regular (hq : 2 ≤ q) (hb : ‖(b : ℂ)‖ < 1) (hb0 : (b : ℂ) ≠ 0)
    (h0 : ∀ i, AnalyticAt ℂ (U i) 0)
    (hc : ∀ᶠ s : Finset k in atTop, ∀ i n, iteratedDeriv n (U i) 0 ∈ fieldOf s)
    (h : ∀ t : ℕ, A.Law U q ((b : ℂ) ^ (q ^ t)))
    (hd : ∀ t : ℕ, aeval ((b : ℂ) ^ (q ^ t)) A.den ≠ 0)
    (i : I) : Represented id (U i b) := by
  obtain ⟨m, hm, hmu⟩ := exists_auxUnit b.property hb0
  obtain ⟨s, ⟨hs, hrow⟩, hbs⟩ := ((hc.and (A.row_mem b q)).and (eventually_mem b.property)).exists
  let K := fieldOf s
  let R := repRing id strictMono_id K m
  let y (j : I) (n : ℕ) : ℂ := A.row b q i (Nat.log q n) j
  let v (j : I) (n : ℕ) := U j ((b : ℂ) ^ scale q n)
  have hy (j : I) : y j ∈ R := by
    have hH := A.scaled_height b q hq i j
    exact ⟨VarRep.exact strictMono_id hH (fun _ => hrow _ _ _),
      hH.expO (K := K) (fun _ => hrow _ _ _)⟩
  have hv (j : I) : v j ∈ R := taylor_mem (h0 j) (hs j) hbs hmu hb hq
  have hsum : (∑ j, y j * v j) ∈ R := R.sum_mem fun j _ => R.mul_mem (hy j) (hv j)
  have heq : (fun _ : ℕ => U i b) = ∑ j, y j * v j := by
    funext n
    rw [Finset.sum_apply]
    exact A.row_eq b q U h hd i _
  rw [← heq] at hsum
  exact represented_iff.mpr ⟨K, inferInstance, m, hm, hsum.1⟩

end System
end Champernowne.Mahler
