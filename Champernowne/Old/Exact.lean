module

public import Champernowne.Old.BaseChange
public import Champernowne.Old.Degree
public import Champernowne.Digits.Representation
public import Champernowne.Values.Mahler
public import OrbitProof.Examples.Explicit

/-! # Exact exponents and remainder matrices under the full subspace hypothesis -/

@[expose] public noncomputable section

namespace Champernowne

open OrbitProof OrbitProof.Wr OrbitProof.Approx IntermediateField
open OAI.NumberTheory.Transcendence

variable {Ω : CoeffField} {x : ℝ}

theorem old_intersection (hΩ : ST Ω) :
    (Ω ⊔ (B ⊔ CField)) ⊓ orbitField = B ⊔ CField :=
  Old.intersection (separation hΩ) coded_inclusion

theorem old_composite (hx : (x : ℂ) ∈ Ω ⊔ (B ⊔ CField)) :
    (x : ℂ) ∈ composite Ω := by
  have h : (x : ℂ) ∈ Ω ⊔ orbitField :=
    (sup_le_sup_left coded_inclusion Ω) hx
  rw [← Old.sup_cast] at h
  exact h

theorem old_outside (hΩ : ST Ω) (hx : (x : ℂ) ∈ Ω ⊔ (B ⊔ CField))
    (ho : (x : ℂ) ∉ B ⊔ CField) : (x : ℂ) ∉ orbitField := by
  intro h
  exact ho (by rw [← old_intersection hΩ]; exact ⟨hx, h⟩)

/-- The supremum is finite and equals the degree. -/
theorem old_exact (hΩ : ST Ω) (hx : (x : ℂ) ∈ Ω ⊔ (B ⊔ CField))
    (ho : (x : ℂ) ∉ B ⊔ CField) {d : ℕ} (hd : 0 < d) :
    BddAbove (Exponents x d) ∧ powerExponent x d = d := by
  have h := old_composite hx
  have h' := old_outside hΩ hx ho
  refine ⟨⟨d, ?_⟩, power_approximation hΩ h h' hd⟩
  have hl := power_lower h d (OrbitProof.shift (remainders hΩ h h' 1 d))
  intro w hw
  by_contra! he
  obtain ⟨T, hT, ht⟩ := polynomial_lower hd hl (show 0 < (w - d)/2 by linarith)
  obtain ⟨P, hP, hH, _, hp⟩ := hw T
  exact (Real.rpow_lt_rpow_of_exponent_lt (hT.trans_le hH)
    (show -w < -((d : ℝ) + (w - d)/2) by linarith)).not_ge ((ht _ hP hH).trans hp)

theorem old_remainders (hΩ : ST Ω) (hx : (x : ℂ) ∈ Ω ⊔ (B ⊔ CField))
    (ho : (x : ℂ) ∉ B ⊔ CField) (n m : ℕ) :
    ParameterBound (algebraMap (composite Ω) ℂ)
      (remainderMatrix n m (inComposite (old_composite hx))) :=
  remainders hΩ (old_composite hx) (old_outside hΩ hx ho) n m

theorem old_shifted_remainders (hΩ : ST Ω) (hx : (x : ℂ) ∈ Ω ⊔ (B ⊔ CField))
    (ho : (x : ℂ) ∉ B ⊔ CField) {n m : ℕ} (U : Matrix (Fin n) (Fin m) orbitField)
    (hU : ∀ i j, (U i j : ℂ).im = 0) :
    ParameterBound (algebraMap (composite Ω) ℂ)
      (shiftedRemainder (inComposite (old_composite hx)) U) :=
  shifted_remainders hΩ (old_composite hx) (old_outside hΩ hx ho) U hU

theorem pi_add_mem (hx : (x : ℂ) ∈ B ⊔ CField) :
    ((Real.pi + x : ℝ) : ℂ) ∈ Curves.periodField ⊔ (B ⊔ CField) := by
  rw [Complex.ofReal_add]
  exact add_mem ((le_sup_left : Curves.periodField ≤ Curves.periodField ⊔
    (B ⊔ CField)) piBridge.1)
    ((le_sup_right : B ⊔ CField ≤ Curves.periodField ⊔ (B ⊔ CField)) hx)

theorem pi_add_outside (hx : (x : ℂ) ∈ B ⊔ CField) :
    ((Real.pi + x : ℝ) : ℂ) ∉ B ⊔ CField := by
  intro h
  rw [Complex.ofReal_add] at h
  exact pi_outside (coded_inclusion (by simpa using sub_mem h hx))

theorem pi_add_exact (hx : (x : ℂ) ∈ B ⊔ CField) {d : ℕ} (hd : 0 < d) :
    BddAbove (Exponents (Real.pi + x) d) ∧ powerExponent (Real.pi + x) d = d :=
  old_exact periodST (pi_add_mem hx) (pi_add_outside hx) hd

theorem pi_add_remainders (hx : (x : ℂ) ∈ B ⊔ CField) (n m : ℕ) :
    ParameterBound (algebraMap (composite Curves.periodField) ℂ)
      (remainderMatrix n m (inComposite (old_composite (pi_add_mem hx)))) :=
  old_remainders periodST (pi_add_mem hx) (pi_add_outside hx) n m

theorem pi_add_expression_exact (hx : (x : ℂ) ∈ (DField ⊔ mahlerField) ⊔ CField)
    {d : ℕ} (hd : 0 < d) :
    BddAbove (Exponents (Real.pi + x) d) ∧ powerExponent (Real.pi + x) d = d :=
  pi_add_exact ((sup_le_sup_right (sup_le DField_le_B mahlerField_le_B) CField) hx) hd

theorem pi_add_moment_exact (b : Base) (r : ℕ) {d : ℕ} (hd : 0 < d) :
    BddAbove (Exponents (Real.pi + (moment b r).re) d) ∧
      powerExponent (Real.pi + (moment b r).re) d = d := by
  apply pi_add_exact _ hd
  exact (le_sup_right : CField ≤ B ⊔ CField) (by simpa [moment] using moment_mem b r)

end Champernowne
