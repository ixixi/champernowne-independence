module

public import Champernowne.Support.Input
public import Champernowne.Support.Frame
public import Champernowne.Support.Germ

/-! # Rate bounds for a unit frame -/

@[expose] public noncomputable section
namespace Champernowne

open Filter OrbitProof NumberField
open OAI.NumberTheory.Transcendence.Arith

variable {F : Ultrafilter ℕ} {K : NumField} [NumberField K]
variable {Γ : Type} [AddCommGroup Γ] (P : UnitFrame K (SeqField F K) Γ)

/-- Weight of the given inclusion in the product formula. -/
def mainWeight (K : NumField) [NumberField K] : ℝ := (Place.inf (mainPlace K)).weight

theorem mainWeight_pos : 0 < mainWeight K := (Place.inf (mainPlace K)).weight_pos

def supportCost (K : NumField) [NumberField K] (s : ℕ) (H : ℝ) : ℝ :=
  (1 + (s:ℝ) * (s+1)) * H / mainWeight K

def SeqHeight (N : ℕ → ℕ) (H : ℝ) (x : SeqField F K) : Prop :=
  ∀ᶠ n in (F : Filter ℕ), absLogHeight₁ (K.val (seqOut x n)) ≤ H * N n

/-- Form applied to the finite expansions, after mapping into complex sequences. -/
def UnitFrame.form {I J : Type} [Fintype I] [Fintype J]
    (E : I → SeqField F K) (κ : J → ℂ) (c : I → J → Γ →₀ K) : SeqField F ℂ :=
  ∑ i, ∑ j, toComplexSeq F K (E i * Finsupp.linearCombination K P.u (c i j)) *
    (Germ.const (κ j) : SeqField F ℂ)

/-- The upper rate estimate (3), expressed without taking logs at zero. -/
def UnitFrame.Bound (N : ℕ → ℕ) (Ω : CoeffField) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {H : ℝ} (E : I → SeqField F K)
    (κ : J → ℂ) (c : I → J → Γ →₀ K),
    0 ≤ H → LinearIndependent P.R E → (∀ i, SeqHeight N H (E i)) →
    (∀ j, κ j ∈ Ω) → LinearIndependent K κ →
    ∀ r : ℝ, Rate N r (P.form E κ c) →
      ∀ i j g, c i j g ≠ 0 → r ≤ P.w g + supportCost K (Fintype.card I) H

end Champernowne
