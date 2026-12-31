module

public import Champernowne.Old.Inclusion
public import Champernowne.Main.Family
public import Champernowne.Main.Fixed

/-! # The relative transcendence degree in Proposition 8.1 -/

@[expose] public noncomputable section

namespace Champernowne

open OrbitProof IntermediateField Cardinal

theorem coded_inclusion : B ⊔ CField ≤ orbitField :=
  oldInclusion (ι := fun _ => Mask) (fun _ => codeMask)

theorem coded_mem_orbit (a : CLabel) : codedFamily a ∈ orbitField :=
  coded_inclusion ((le_sup_right : CField ≤ B ⊔ CField) (codedFamily_mem a))

/-- Use the right field as an extension of B through the inclusion just proved. -/
abbrev orbitOverB := extendScalars B_le_orbit

theorem degree_lower (b : Base) (h : AlgebraicIndependent B codedFamily) :
    𝔠 ≤ Algebra.trdeg B orbitOverB := by
  let i (x : Mask) : CLabel := ⟨b, .inr x⟩
  have hi : Function.Injective i := by
    intro x y hxy
    simpa [i] using hxy
  let f (x : Mask) : orbitOverB := ⟨codedFamily (i x), coded_mem_orbit _⟩
  have ha : AlgebraicIndependent B f :=
    AlgebraicIndependent.of_comp orbitOverB.val (h.comp i hi)
  have he : #Mask = 𝔠 := by
    rw [Mask, mk_arrow, mk_nat, mk_bool, lift_id, lift_id, two_power_aleph0]
  exact he.ge.trans ha.cardinalMk_le_trdeg

theorem degree_upper : Algebra.trdeg B orbitOverB ≤ 𝔠 := by
  rw [Algebra.trdeg]
  apply ciSup_le'
  intro s
  exact (mk_set_le _).trans ((mk_set_le (orbitOverB : Set ℂ)).trans mk_complex.le)

theorem degree_of_moving {Ω : CoeffField} (h : Moving codedFamily id Ω) :
    Algebra.trdeg B orbitOverB = 𝔠 :=
  degree_upper.antisymm (degree_lower ⟨2, le_rfl⟩ (h.independent strictMono_id))

end Champernowne
