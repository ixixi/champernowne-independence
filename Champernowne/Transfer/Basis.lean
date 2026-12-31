module

public import Champernowne.Transfer.Estimate

/-!
# The fixed basis and common denominator

All the rows needed at every precision belong to the regular span of one
finite set. Choose a basis over the fraction field from this set, and clear
only the denominators of the corresponding finite change of coordinates.
-/

@[expose] public noncomputable section

namespace Champernowne.Transfer

open Filter

section Algebra

variable {K L Γ I : Type} [Field K] [Field L] [Algebra K L] [AddCommGroup Γ]
    (P : UnitFrame K L Γ)

/-- A single denominator for a finite tuple in the fraction field. -/
theorem clear [Fintype I] (c : I → P.R) :
    ∃ d ∈ P.R₀, d ≠ 0 ∧ ∀ i, d * (c i : L) ∈ P.R₀ := by
  classical
  choose r hr s hs hn he using fun i => P.mem_R_iff.mp (c i).property
  refine ⟨∏ i, s i, P.R₀.prod_mem fun i _ => hs i, Finset.prod_ne_zero_iff.mpr
    (fun i _ => hn i), fun i => ?_⟩
  rw [he i, ← Finset.prod_erase_mul Finset.univ s (Finset.mem_univ i), mul_assoc,
    mul_div_cancel₀ _ (hn i)]
  exact P.R₀.mul_mem (P.R₀.prod_mem fun j _ => hs j) (hr i)

/-- Any element of the regular span of `Y` now uses the same denominator. -/
theorem basis_denominator (Y : Set L) (hY : Y.Finite) :
    ∃ (I : Type) (_ : Fintype I) (E : I → L) (d : L),
      (∀ i, E i ∈ Y) ∧ LinearIndependent P.R E ∧ d ∈ P.R₀ ∧ d ≠ 0 ∧
      ∀ z ∈ Submodule.span P.R₀ Y, ∃ u : I → L, (∀ i, u i ∈ P.R₀) ∧
        d * z = ∑ i, E i * u i := by
  classical
  obtain ⟨A, hA, hsp, hli⟩ := exists_linearIndependent P.R Y
  let : Fintype A := (hY.subset hA).fintype
  let : Fintype Y := hY.fintype
  have hrep (y : Y) : ∃ c : A → P.R, ∑ i, c i • (i : L) = (y : L) := by
    apply (Submodule.mem_span_range_iff_exists_fun P.R (v := (Subtype.val : A → L))).mp
    rw [Subtype.range_coe, hsp]
    exact Submodule.subset_span y.property
  choose c hc using hrep
  obtain ⟨d, hd, hn, he⟩ := clear P (fun p : Y × A => c p.1 p.2)
  refine ⟨A, inferInstance, Subtype.val, d, fun i => hA i.property, hli, hd, hn, ?_⟩
  intro z hz
  rw [← Subtype.range_coe (s := Y)] at hz
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun P.R₀).mp hz
  refine ⟨fun i => ∑ y, (b y : L) * (d * (c y i : L)), fun i =>
    P.R₀.sum_mem fun y _ => P.R₀.mul_mem (b y).property (he (y,i)), ?_⟩
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset A))]
  apply Finset.sum_congr rfl
  intro y _
  rw [← hc y, Finset.smul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Subalgebra.smul_def, IntermediateField.smul_def, smul_eq_mul, smul_eq_mul]
  ring

end Algebra

variable {F : Ultrafilter ℕ} {K : NumField} {Γ I : Type} [AddCommGroup Γ]
    {P : UnitFrame K (SeqField F K) Γ} {N : ℕ → ℕ}

theorem alpha_pair [Fintype I] (E u : I → SeqField F K) :
    pair (fun i => toComplexSeq F K (E i)) u = toComplexSeq F K (∑ i, E i * u i) := by
  simp [pair]

/-- The regular span of a finite list suffices for all numerical precisions. -/
def Covered (N : ℕ → ℕ) (P : UnitFrame K (SeqField F K) Γ) (Y : Set (SeqField F K))
    (x : SeqField F ℂ) : Prop :=
  ∀ a, ∃ z ∈ Submodule.span P.R₀ Y, Rate N a (x - toComplexSeq F K z)

theorem Covered.mono {Y Z : Set (SeqField F K)} {x : SeqField F ℂ}
    (h : Covered N P Y x) (hle : Y ⊆ Z) : Covered N P Z x := by
  intro a
  obtain ⟨z, hz, he⟩ := h a
  exact ⟨z, Submodule.span_mono hle hz, he⟩

end Champernowne.Transfer
