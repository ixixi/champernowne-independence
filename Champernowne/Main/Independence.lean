module

public import Champernowne.Main.Moving
public import Champernowne.Main.Intersection
public import Champernowne.Digits.Representation
public import Champernowne.Values.Mahler

/-! # Independence and linear disjointness on common scales -/

@[expose] public noncomputable section

namespace Champernowne

open OrbitProof Cardinal

/-- The compositum of the digit and Mahler fields. -/
def DM : CoeffField := DField ⊔ mahlerField

theorem DM_le_B : DM ≤ B := sup_le DField_le_B mahlerField_le_B

theorem independent_on (N : ℕ → ℕ) (hN : StrictMono N) (Ω : CoeffField) (hΩ : ST₀ Ω) :
    AlgebraicIndependent (Ω ⊔ BOn N : CoeffField) codedFamily :=
  (theoremD N hN Ω hΩ).independent_over hN

theorem disjoint_on (N : ℕ → ℕ) (hN : StrictMono N) (Ω : CoeffField) (hΩ : ST₀ Ω) :
    Ω.LinearDisjoint (BOn N ⊔ CField : CoeffField) :=
  (theoremD N hN Ω hΩ).disjoint hN

theorem independent_B : AlgebraicIndependent B codedFamily :=
  (theoremD_classical id strictMono_id).independent strictMono_id

theorem theoremA_classical : AlgebraicIndependent DM codedFamily :=
  independent_mono DM_le_B independent_B

theorem theoremA (Ω : CoeffField) (hΩ : ST₀ Ω) :
    AlgebraicIndependent (Ω ⊔ DM : CoeffField) codedFamily ∧
      Ω.LinearDisjoint (DM ⊔ CField : CoeffField) :=
  ⟨independent_mono (sup_le_sup_left DM_le_B Ω) (independent_on id strictMono_id Ω hΩ),
    (disjoint_on id strictMono_id Ω hΩ).of_le_right (sup_le_sup_right DM_le_B CField)⟩

theorem card_ordered (b : Base) : #(Set.range fun x => ordered b (codeMask x)) = 𝔠 := by
  let i (x : Mask) : CLabel := ⟨b, .inr x⟩
  have hi : Function.Injective i := by
    intro x y h
    simpa [i] using h
  have h : Function.Injective (fun x => ordered b (codeMask x)) :=
    (independent_B.comp i hi).injective
  rw [mk_range_eq _ h, mk_arrow, mk_nat, mk_bool, lift_id, lift_id, two_power_aleph0]

/-- The usual concatenation in radix b. -/
def C (b : ℕ) (hb : 2 ≤ b := by decide) : ℂ := moment ⟨b, hb⟩ 1

theorem two_four : AlgebraicIndependent DM ![C 2, C 4] := by
  let i : Fin 2 → CLabel := ![⟨⟨2, by decide⟩, .inl 1⟩, ⟨⟨4, by decide⟩, .inl 1⟩]
  have hi : Function.Injective i := by
    intro x y h
    have he := congrArg (fun a : CLabel => a.1.val) h
    fin_cases x <;> fin_cases y <;> first | rfl | simp [i] at he
  convert theoremA_classical.comp i hi using 1
  funext x
  fin_cases x <;> rfl

end Champernowne
