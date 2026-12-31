module

public import Champernowne.Support.Projective

/-! # The gain at the distinguished place -/

@[expose] public noncomputable section
namespace Champernowne.Support

open Filter NumberField OrbitProof Real Finset
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.CurvePeriods
open scoped Classical Topology

variable {F : Ultrafilter ℕ} {N : ℕ → ℕ} {K : NumField} [NumberField K]
variable {J I : Type} [Fintype J] [Fintype I] [DecidableEq J]

theorem raw_gain (S : Marks K) (A : Matrix J J ℂ) (x : J → K) (b : J → ℝ)
    (h : ∀ j, ‖A.mulVec (fun i => (x i : ℂ)) j‖ ≤ ‖(x j : ℂ)‖ * exp (b j)) :
    rawProduct (systemValues S A) x ≤
      (∏ j, marked S (x j)) * exp (mainWeight K * ∑ j, b j) := by
  let v₀ := S.inf (mainPlace K)
  have hl (j : J) (v : S) : systemValues S A v x j ^ v.val.weight ≤
      v.val.abv (x j) ^ v.val.weight *
        exp (if v = v₀ then mainWeight K * b j else 0) := by
    by_cases hv : v = v₀
    · subst v
      rw [ite_eq_left rfl, mul_comm (mainWeight K), exp_mul, show mainWeight K = v₀.val.weight from rfl, ← Real.mul_rpow
        (AbsoluteValue.nonneg _ _) (exp_pos _).le]
      refine Real.rpow_le_rpow (localValues_nonneg _ _ _ _ _ _) ?_ (Place.weight_pos _).le
      change ‖(mainSystem K A (mainPlace K)).mulVec (fun i => mainEmbedding K (mainPlace K) (x i)) j‖ ≤
        ‖(x j : ℂ)‖ * exp (b j)
      simp only [mainSystem, mainEmbedding_main]
      exact h j
    · rw [ite_eq_right hv, exp_zero, mul_one]
      rcases v with ⟨v|v,hv'⟩
      · have hvn : v ≠ mainPlace K := fun e => hv (by subst v; rfl)
        change ‖(mainSystem K A v).mulVec (fun i => mainEmbedding K v (x i)) j‖ ^ _ ≤
          v.val (x j) ^ _
        rw [mainSystem, ite_eq_right hvn, Matrix.one_mulVec, mainEmbedding_norm]
      · exact le_rfl
  rw [rawProduct, Finset.prod_comm, mul_sum, exp_sum, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun j _ => prod_nonneg fun v _ =>
    Real.rpow_nonneg (localValues_nonneg _ _ _ _ _ _) _) ?_
  intro j _
  apply (prod_le_prod₀ (fun v _ =>
    Real.rpow_nonneg (localValues_nonneg _ _ _ _ _ _) _) (fun v _ => hl j v)).trans_eq
  rw [prod_mul_distrib, ← exp_sum]
  simp [marked]

theorem fixed_gain {Ω : CoeffField} (hΩ : ST₀ Ω) (hN : Tendsto N (F : Filter ℕ) atTop)
    [Nonempty J] (S : Marks K) {A : Matrix J J ℂ} (ha : LinearIndependent ℂ A.row)
    (hA : ∀ i j, A i j ∈ Ω) {x : ℕ → J → K} (hi : Escapes K x (F : Filter ℕ))
    {C : ℝ} (hh : ∀ᶠ n in (F : Filter ℕ), projHt (x n) ≤ C * N n)
    {a b : ℝ}
    (hc : ∀ᶠ n in (F : Filter ℕ), projHt (x n) ≤
      (∑ v : S, v.val.weight * log (supNormAt v.val (x n))) + a * N n)
    (hr : ∀ᶠ n in (F : Filter ℕ), rawProduct (systemValues S A) (x n) ≤ exp (b * N n)) :
    0 ≤ b + (Fintype.card J:ℝ)*a := by
  by_contra! he
  let δ := -(b + (Fintype.card J:ℝ)*a)/2
  have hd : 0 < δ := by unfold δ; linarith
  have hh' : ∀ᶠ n in (F : Filter ℕ), projHt (x n) ≤ |C| * N n :=
    hh.mono fun n hn => hn.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _))
  have hl := projective_lower hΩ hN S ha hA hi (abs_nonneg _) hh' hd
  obtain ⟨n,h₁,h₂,h₃,h₄,h₅⟩ :=
    (hl.and (hi.eventually_ne.and (hc.and (hr.and (hN.eventually (eventually_gt_atTop 0)))))).exists
  rw [normalizedProduct_eq (m := systemValues S A) h₂ (localValues_nonneg _ _ _ _), le_div_iff₀ (exp_pos _), ← exp_add] at h₁
  have hp := exp_le_exp.mp (h₁.trans h₄)
  have hbad : 0 < δ * N n := mul_pos hd (Nat.cast_pos.mpr h₅)
  have h' := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (Fintype.card J) : (0:ℝ) ≤ _)
  unfold δ at *
  linarith

end Champernowne.Support
