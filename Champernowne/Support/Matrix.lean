module

public import Champernowne.Support.Gain
public import Champernowne.Support.Coefficients

/-! # The triangular minor and evaluation of the shifted rows -/

@[expose] public noncomputable section
namespace Champernowne.Support

open Filter NumberField OrbitProof Finset
open scoped Classical

variable {F : Ultrafilter ℕ} {K : NumField} [NumberField K]
variable {Γ I : Type} [AddCommGroup Γ] [Fintype I]
variable {A B s : Finset Γ}
variable (P : UnitFrame K (SeqField F K) Γ) (b : I → Γ → ℂ)
variable (hAB : ∀ h ∈ A, ∀ g ∈ s, h + g ∈ B)
variable {g₀ : Γ} (hg : g₀ ∈ s) (i₀ : I)

def shiftEmbedding (A B : Finset Γ) (i₀ : I) (g₀ : Γ)
    (hB : ∀ h ∈ A, h+g₀ ∈ B) : A ↪ (I × B) where
  toFun h := (i₀, ⟨h.val+g₀, hB _ h.prop⟩)
  inj' _ _ e := Subtype.ext (add_right_cancel (congrArg (fun j => j.2.val) e))

def factor (h g : Γ) : K := (P.mul h g).choose

omit [NumberField K] in
theorem factor_ne (h g : Γ) : factor P h g ≠ 0 := (P.mul h g).choose_spec.1

omit [NumberField K] in
theorem factor_spec (h g : Γ) :
    P.u h * P.u g = algebraMap K (SeqField F K) (factor P h g) * P.u (h+g) :=
  (P.mul h g).choose_spec.2.trans (Algebra.smul_def _ _)

def shiftMatrix (s : Finset Γ) (h : A) (j : I × B) : ℂ :=
  ∑ g ∈ s, if h.val+g = j.2.val then b j.1 g * K.val (factor P h.val g) else 0

omit [Fintype I] in
theorem shiftMatrix_mem {Ω : CoeffField} (hb : ∀ i g, b i g ∈ Ω)
    (s : Finset Γ) (h : A) (j : I × B) : shiftMatrix P b s h j ∈ Ω := by
  apply Ω.sum_mem
  intro g _
  split
  · exact Ω.mul_mem (hb _ _) (val_mem _)
  · exact zero_mem _

omit [NumberField K] [Fintype I] in
theorem shiftMatrix_diag (hg : g₀ ∈ s) (hb : b i₀ g₀ ≠ 0)
    (hB : ∀ h ∈ A, h+g₀ ∈ B) (a : A) :
    shiftMatrix P b s a (shiftEmbedding A B i₀ g₀ hB a) ≠ 0 := by
  change (∑ g ∈ s, if a.val+g = a.val+g₀ then b i₀ g * K.val (factor P a.val g) else 0) ≠ 0
  rw [sum_eq_single_of_mem g₀ hg]
  · rw [ite_eq_left rfl]
    exact mul_ne_zero hb ((map_ne_zero_iff K.val K.val.injective).mpr (factor_ne _ _ _))
  · intro g _ h
    exact ite_eq_right fun e => h (add_left_cancel e)

omit [NumberField K] [Fintype I] in
theorem shiftMatrix_tri [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (hmin : ∀ g ∈ s, b i₀ g ≠ 0 → g₀ ≤ g)
    (hB : ∀ h ∈ A, h+g₀ ∈ B) (a a' : A) (haa : a' < a) :
    shiftMatrix P b s a (shiftEmbedding A B i₀ g₀ hB a') = 0 := by
  unfold shiftMatrix
  apply sum_eq_zero
  intro g h
  have aux {p : Prop} {d : Decidable p} {x : ℂ} (h : p → x = 0) :
      @ite ℂ p d x 0 = 0 := by
    split
    · exact h ‹p›
    · rfl
  apply aux
  intro e
  have he : a.val+g = a'.val+g₀ := e
  apply mul_eq_zero.mpr
  left
  exact by_contra fun h' => ((add_lt_add_of_lt_of_le (show a'.val < a.val from haa)
    (hmin g h h')).ne he.symm)

omit [NumberField K] in
theorem shiftMatrix_sum (E : I → SeqField F K) (s : Finset Γ)
    (hAB : ∀ h ∈ A, ∀ g ∈ s, h + g ∈ B) (a : A) :
    (∑ j : I × B, (Germ.const (shiftMatrix P b s a j) : SeqField F ℂ) *
      toComplexSeq F K (E j.1 * P.u j.2.val)) =
    toComplexSeq F K (P.u a.val) * formSum P E s b := by
  let φ := toComplexSeq F K
  let ψ := algebraMap ℂ (SeqField F ℂ)
  have he (c : K) : φ (algebraMap K (SeqField F K) c) = ψ (K.val c) := rfl
  change (∑ j : I × B, ψ (shiftMatrix P b s a j) * φ (E j.1 * P.u j.2.val)) =
    φ (P.u a.val) * ∑ i, ∑ g ∈ s, ψ (b i g) * φ (E i * P.u g)
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [shiftMatrix, map_sum, sum_mul, mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun g hg => ?_
  let j : B := ⟨a.val+g, hAB _ a.prop _ hg⟩
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · rw [ite_eq_left (show a.val + g = j.val from rfl), map_mul, ← he]
    simp only [j, map_mul]
    have hu := congrArg φ (factor_spec P a.val g)
    simp only [map_mul] at hu
    linear_combination -(ψ (b i g) * φ (E i)) * hu
  · intro k _ hk
    have hn : a.val + g ≠ k.val := fun h => hk (Subtype.ext h.symm)
    rw [ite_eq_right hn, map_zero, zero_mul]

end Champernowne.Support
