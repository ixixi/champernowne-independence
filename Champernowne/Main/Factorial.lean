module

public import Champernowne.Core.Scale
public import OrbitProof.Orbit.Factorial.Cut
public import OrbitProof.Input.Periods

/-! # The factorial value on every scale -/

@[expose] public noncomputable section

namespace Champernowne

open OrbitProof NumberField Filter

theorem factorial_represented : Represented id (factorialSeries : ℂ) := by
  let K : NumField := ⊥
  let j (n : ℕ) := factCut n
  let d (n : ℕ) := (j n + 1).factorial
  let y (i : Bool) (n : ℕ) : ℂ := if i then 1 else (factSum (j n) : ℂ)
  have hy : ∀ i, (∀ n, y i n ∈ K) ∧ HeightO id (y i) := by
    intro i
    cases i
    · constructor
      · intro n
        simp only [y, Bool.false_eq_true, ↓reduceIte, factSum, Complex.ofReal_div,
          Complex.ofReal_natCast]
        exact div_mem (natCast_mem _ _) (natCast_mem _ _)
      · refine ⟨Real.log 10, ?_⟩
        filter_upwards [eventually_ge_atTop 1] with n hn
        exact factCut_height (by exact_mod_cast hn : (1:ℝ) ≤ n)
    · exact ⟨fun n => one_mem _, HeightO.const strictMono_id 1⟩
  refine ⟨K, {}, 10, by decide, Bool, inferInstance, y, hy, fun A => ?_⟩
  let inc (n : ℕ) := (d n : ℝ) ≤ (A+2 : ℝ) * n
  let u (n : ℕ) := if inc n then d n else 0
  let c (i : Bool) (n : ℕ) : ℂ := if i then (if inc n then 1 else 0) else 1
  let z (i : Bool) (n : ℕ) : ℂ := if i then ((10 : ℂ)^u n)⁻¹ else 1
  refine ⟨Bool, inferInstance, id, c, z, ?_, ?_, ?_⟩
  · intro i
    constructor
    · intro n
      unfold c
      split_ifs <;> first | exact one_mem _ | exact zero_mem _
    · apply (Set.toFinite ({0,1} : Set ℂ)).subset
      rintro _ ⟨n, rfl⟩
      unfold c
      split_ifs <;> simp
  · intro i
    cases i
    · exact UnitSeq.one _ _ strictMono_id
    · refine ⟨fun n => inv_mem (pow_mem ?_ _), ⟨(A+2 : ℝ)*Real.log 10, ?_⟩,
        Eventually.of_forall fun n => (fact_term_aux (u n)).1⟩
      · simp
      · filter_upwards with n
        apply (fact_term_aux (u n)).2.trans
        rw [mul_right_comm]
        apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
        unfold u
        split
        · assumption
        · simp only [Nat.cast_zero, id_eq]
          positivity
  · filter_upwards [factCut_skip (σ := 1) one_pos A, factSum_accurate A] with n hs ha
    rw [one_mul] at hs
    rw [norm_sub_rev]
    by_cases h : inc n
    · have hh := ha (j n+1) hs
      rw [factSum_succ] at hh
      simpa [y, c, z, u, h, d, j, Fintype.sum_bool, add_comm] using hh
    · simpa [y, c, z, u, h, Fintype.sum_bool] using (ha (j n) (lt_of_not_ge h))

theorem factorial_mem_B : (factorialSeries : ℂ) ∈ B := factorial_represented.mem

theorem factorial_liouville : Liouville factorialSeries := by
  have hl := liouville_liouvilleNumber (m := 10) (by decide)
  have h := forall_liouvilleWith_iff.mp fun p =>
    (hl.liouvilleWith p).sub_rat (1/10)
  norm_num at h
  rw [← factorialSeries_add] at h
  norm_num at h
  exact h

theorem trans_of_real {x : ℝ} (ht : Transcendental ℚ x) : Transcendental k (x : ℂ) := by
  have h : Transcendental ℚ (algebraMap ℝ ℂ x) :=
    (transcendental_algebraMap_iff (algebraMap ℝ ℂ).injective).mpr ht
  exact h.algebraicClosure

theorem pi_trans : Transcendental k (Real.pi : ℂ) := trans_of_real piBridge.2

theorem factorial_trans : Transcendental k (factorialSeries : ℂ) :=
  trans_of_real factorialSeries_transcendental

end Champernowne
