module

public import Champernowne.Blocks.Basic
public import Champernowne.Order.Code

/-! # The indexed family in Theorem A -/

@[expose] public noncomputable section

namespace Champernowne

open OrbitProof

abbrev CLabel := Label (fun _ => Mask)

def codedFamily : CLabel → ℂ := family (ι := fun _ => Mask) (fun _ => codeMask)

def CField : CoeffField := IntermediateField.adjoin k (Set.range codedFamily)

theorem codedFamily_mem (a : CLabel) : codedFamily a ∈ CField :=
  IntermediateField.subset_adjoin k _ (Set.mem_range_self a)

theorem moment_mem (b : Base) (r : ℕ) : moment b r ∈ CField :=
  codedFamily_mem ⟨b, .inl r⟩

theorem coded_mem (b : Base) (x : Mask) : ordered b (codeMask x) ∈ CField :=
  codedFamily_mem ⟨b, .inr x⟩

end Champernowne
