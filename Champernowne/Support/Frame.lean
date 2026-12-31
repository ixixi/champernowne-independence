module

public import Champernowne.Core.Basic

/-! # Representatives for the unit degrees

No multiplicative section is required. The scalar in `mul` accounts for the
choice of a representative of each degree.
-/

@[expose] public noncomputable section
namespace Champernowne

structure UnitFrame (K L Γ : Type) [Field K] [Field L] [Algebra K L] [AddCommGroup Γ] where
  u : Γ → L
  w : Γ →+ ℝ
  u_ne : ∀ g, u g ≠ 0
  li : LinearIndependent K u
  mul : ∀ g h, ∃ c : K, c ≠ 0 ∧ u g * u h = c • u (g+h)

namespace UnitFrame

variable {K L Γ : Type} [Field K] [Field L] [Algebra K L] [AddCommGroup Γ]
variable (P : UnitFrame K L Γ)

def R₀ : Subalgebra K L := Algebra.adjoin K (Set.range P.u)

def R : IntermediateField K L := IntermediateField.adjoin K (Set.range P.u)

theorem u_mem (g : Γ) : P.u g ∈ P.R₀ := Algebra.subset_adjoin ⟨g, rfl⟩

theorem R₀_le_R : P.R₀ ≤ P.R.toSubalgebra :=
  Algebra.adjoin_le (fun _ hx => IntermediateField.subset_adjoin _ _ hx)

theorem u_zero : ∃ c : K, c ≠ 0 ∧ P.u 0 = algebraMap K L c := by
  obtain ⟨c, hc, h⟩ := P.mul 0 0
  rw [zero_add, Algebra.smul_def] at h
  exact ⟨c, hc, mul_right_cancel₀ (P.u_ne 0) h⟩

theorem one_as_smul : ∃ c : K, (1 : L) = c • P.u 0 := by
  obtain ⟨c, hc, h⟩ := P.u_zero
  exact ⟨c⁻¹, by rw [h, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hc, map_one]⟩

theorem u_inv_mem (g : Γ) : (P.u g)⁻¹ ∈ P.R₀ := by
  obtain ⟨c, hc, he⟩ := P.mul g (-g)
  obtain ⟨d, hd, hd'⟩ := P.u_zero
  rw [add_neg_cancel, hd', Algebra.smul_def, ← map_mul] at he
  have eq : (P.u g)⁻¹ = (c*d)⁻¹ • P.u (-g) := by
    apply mul_left_cancel₀ (P.u_ne g)
    rw [mul_inv_cancel₀ (P.u_ne g), Algebra.smul_def, mul_left_comm, he, ← map_mul,
      inv_mul_cancel₀ (mul_ne_zero hc hd), map_one]
  rw [eq]
  exact P.R₀.smul_mem (P.u_mem _) _

theorem span_eq : P.R₀.toSubmodule = Submodule.span K (Set.range P.u) := by
  apply Algebra.adjoin_eq_span_of_subset
  intro x hx
  have h : ∃ (g : Γ) (c : K), x = c • P.u g := by
    change x ∈ Submonoid.closure (Set.range P.u) at hx
    induction hx using Submonoid.closure_induction with
    | mem x h =>
      obtain ⟨g, rfl⟩ := h
      exact ⟨g, 1, (one_smul _ _).symm⟩
    | one => exact ⟨0, P.one_as_smul⟩
    | mul x y _ _ hx hy =>
      obtain ⟨g, a, rfl⟩ := hx
      obtain ⟨h, b, rfl⟩ := hy
      obtain ⟨c, _, e⟩ := P.mul g h
      exact ⟨g+h, a*b*c, by rw [smul_mul_assoc, mul_smul_comm, e, smul_smul, smul_smul]⟩
  obtain ⟨g, c, rfl⟩ := h
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

theorem mem_R_iff {x : L} :
    x ∈ P.R ↔ ∃ r ∈ P.R₀, ∃ s ∈ P.R₀, s ≠ 0 ∧ x = r / s := by
  unfold R
  rw [IntermediateField.mem_adjoin_iff_div]
  constructor
  · rintro ⟨r, hr, s, hs, rfl⟩
    by_cases h : s = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [h]⟩
    · exact ⟨r, hr, s, hs, h, rfl⟩
  · rintro ⟨r, hr, s, hs, _, h⟩
    exact ⟨r, hr, s, hs, h⟩

end UnitFrame
end Champernowne
