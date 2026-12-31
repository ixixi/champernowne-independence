module

public import Champernowne.Main.Period
public import Champernowne.Order.Normal
public import Champernowne.Order.TheoremE

/-! Proofs of the selected statements from the c04 development. -/

@[expose] public noncomputable section

namespace PalomarCH

open OrbitProof Champernowne

/-- The binary Thue–Morse constant, starting with the parity at zero. -/
noncomputable def theta : ℝ :=
  ∑' j : ℕ, (((Nat.digits 2 j).sum % 2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)⁻¹ ^ (j+1)

/-- Theorem A, classical part. No algebraic relation over the digit and Mahler
fields occurs among any finite selection from this family. -/
theorem classical_independence : AlgebraicIndependent DM codedFamily :=
  Champernowne.theoremA_classical

/-- Section 6.4. Joint independence persists on including π. -/
theorem with_pi : AlgebraicIndependent DM piFamily :=
  Champernowne.pi_independent

/-- This includes the dependent bases two and four together with base ten and π. -/
theorem pi_two_four_ten :
    AlgebraicIndependent DM ![(Real.pi : ℂ), C 2, C 4, C 10] :=
  Champernowne.pi_two_four_ten

/-- Adjoin the decimal factorial series to this tuple over the algebraic numbers. -/
theorem factorial_example :
    AlgebraicIndependent k ![(Real.pi : ℂ), factorialSeries, C 2, C 4, C 10] :=
  Champernowne.factorial_example

/-- The binary Thue–Morse constant, π, and the two indicated concatenations
are jointly algebraically independent over the algebraic numbers. -/
theorem thue_morse_example :
    AlgebraicIndependent k ![(theta : ℂ), Real.pi, C 2, C 4] :=
  by
    rw [show theta = Champernowne.Digits.theta from Champernowne.Digits.theta_series.symm]
    exact Champernowne.thue_morse_example

/-- Every choice of orders gives a number normal in its own base. -/
theorem normal_orderings (b : Base) (σ : Mask) : Ordering.Normal b (ordered b σ).re :=
  Champernowne.Ordering.ordered_normal b σ

/-- Theorem E, conditions 1, 3 and 4. With all moments present, full rank in
late windows, the fixed-degree polynomial lower bound and the rational linear
test are equivalent. No rank test relates two different bases. -/
theorem order_criterion {I : Base → Type} (σ : (b : Base) → I b → Mask) :
    (FullRank σ ↔ IntegerBound (family σ)) ∧
      (IntegerBound (family σ) ↔ LinearTest (family σ)) :=
  ⟨(Champernowne.theoremE σ).out 1 3, (Champernowne.theoremE σ).out 3 4⟩

end PalomarCH
