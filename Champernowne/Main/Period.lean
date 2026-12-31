module

public import Champernowne.Main.Independence
public import Champernowne.Main.Factorial
public import Champernowne.Digits.ThueMorse
public import Champernowne.Old.Degree

/-! # Curve periods and explicit tuples -/

@[expose] public noncomputable section

namespace Champernowne

open OrbitProof OAI.NumberTheory.Transcendence Cardinal

theorem degree : Algebra.trdeg B orbitOverB = 𝔠 :=
  degree_of_moving (theoremD_classical id strictMono_id)

theorem period_independent :
    AlgebraicIndependent (Curves.periodField ⊔ DM : CoeffField) codedFamily ∧
      Curves.periodField.LinearDisjoint (DM ⊔ CField : CoeffField) :=
  theoremA _ st₀_period

def piFamily : Unit ⊕ CLabel → ℂ := Sum.elim (fun _ => (Real.pi : ℂ)) codedFamily

theorem pi_independent_B : AlgebraicIndependent B piFamily :=
  (theoremD id strictMono_id _ st₀_period).paired strictMono_id
    (z := fun _ : Unit => (Real.pi : ℂ))
    (algebraicIndependent_unique_type_iff.mpr pi_trans) fun _ => piBridge.1

theorem pi_independent : AlgebraicIndependent DM piFamily :=
  independent_mono DM_le_B pi_independent_B

theorem pi_with_right {u : ℂ} (hu : u ∈ B) (ht : Transcendental k u) :
    AlgebraicIndependent k (Sum.elim piFamily (fun _ : Unit => u)) := by
  have hi : AlgebraicIndependent k (fun _ : Unit => u) :=
    algebraicIndependent_unique_type_iff.mpr ht
  apply hi.sumElim_of_tower _ pi_independent_B
  rintro _ ⟨_, rfl⟩
  exact ⟨⟨_, hu⟩, rfl⟩

private def label (b : ℕ) (hb : 2 ≤ b := by decide) : Unit ⊕ CLabel :=
  .inr ⟨⟨b, hb⟩, .inl 1⟩

private def radix : Unit ⊕ CLabel → ℕ := Sum.elim (fun _ => 0) (fun a => a.1.val)

private def extended : (Unit ⊕ CLabel) ⊕ Unit → ℕ := Sum.elim radix (fun _ => 1)

theorem pi_two_four_ten :
    AlgebraicIndependent DM ![(Real.pi : ℂ), C 2, C 4, C 10] := by
  let i : Fin 4 → Unit ⊕ CLabel := ![.inl (), label 2, label 4, label 10]
  have hi : Function.Injective i := by
    intro x y h
    have he := congrArg radix h
    fin_cases x <;> fin_cases y <;> first | rfl | simp [i, radix, label] at he
  convert pi_independent.comp i hi using 1
  funext x
  fin_cases x <;> rfl

theorem factorial_example :
    AlgebraicIndependent k ![(Real.pi : ℂ), factorialSeries, C 2, C 4, C 10] := by
  let i : Fin 5 → (Unit ⊕ CLabel) ⊕ Unit :=
    ![.inl (.inl ()), .inr (), .inl (label 2), .inl (label 4), .inl (label 10)]
  have hi : Function.Injective i := by
    intro x y h
    have he := congrArg extended h
    fin_cases x <;> fin_cases y <;> first | rfl | simp [i, extended, radix, label] at he
  convert (pi_with_right factorial_mem_B factorial_trans).comp i hi using 1
  funext x
  fin_cases x <;> rfl

theorem thue_morse_example :
    AlgebraicIndependent k ![(Digits.theta : ℂ), Real.pi, C 2, C 4] := by
  let i : Fin 4 → (Unit ⊕ CLabel) ⊕ Unit :=
    ![.inr (), .inl (.inl ()), .inl (label 2), .inl (label 4)]
  have hi : Function.Injective i := by
    intro x y h
    have he := congrArg extended h
    fin_cases x <;> fin_cases y <;> first | rfl | simp [i, extended, radix, label] at he
  have hm := DField_le_B Digits.theta_mem_DField
  convert (pi_with_right hm Digits.theta_transcendental).comp i hi using 1
  funext x
  fin_cases x <;> rfl

end Champernowne
