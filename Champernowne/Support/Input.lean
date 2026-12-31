module

public import OrbitProof.Input.Subspace

/-! # The projective input at a single distinguished place -/

@[expose] public noncomputable section
namespace Champernowne

open OrbitProof NumberField
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.CurvePeriods
open scoped Classical

variable (K : IntermediateField ℚ ℂ)

/-- The place corresponding to the given inclusion, without conjugating its coefficients. -/
def mainPlace : InfinitePlace K := InfinitePlace.mk K.val.toRingHom

def mainEmbedding (v : InfinitePlace K) : K →+* ℂ :=
  if v = mainPlace K then K.val.toRingHom else v.embedding

@[simp] theorem mainEmbedding_main (x : K) : mainEmbedding K (mainPlace K) x = (x : ℂ) := by
  simp [mainEmbedding]

theorem mainEmbedding_norm (v : InfinitePlace K) (x : K) :
    ‖mainEmbedding K v x‖ = v.val x := by
  unfold mainEmbedding
  split
  · subst v
    rfl
  · exact v.norm_embedding_eq x

def mainSystem {J : Type} [DecidableEq J] (A : Matrix J J ℂ) (v : InfinitePlace K) :
    Matrix J J ℂ := if v = mainPlace K then A else 1

/-- The hypothesis of Section 2. Only the given inclusion uses non-coordinate forms. -/
def ST₀ (Ω : IntermediateField k ℂ) : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (S : Marks F)
    (J : Type) [Fintype J] [DecidableEq J], 2 ≤ Fintype.card J →
    ∀ A : Matrix J J ℂ, LinearIndependent ℂ A.row → (∀ i j, A i j ∈ Ω) →
    ProductConclusion S (localValues S (mainEmbedding F) (mainSystem F A))

theorem st₀_of_st {Ω : IntermediateField k ℂ} (h : ST Ω) : ST₀ Ω := by
  intro F _ S J _ _ hd A ha hA
  refine h F S J hd (mainEmbedding F) (mainEmbedding_norm F) (mainSystem F A) ?_ ?_
  · intro v
    unfold mainSystem
    split
    · exact ha
    · exact Matrix.linearIndependent_rows_of_isUnit isUnit_one
  · intro v i j
    unfold mainSystem
    split
    · exact hA _ _
    · rw [Matrix.one_apply]
      split
      · exact one_mem _
      · exact zero_mem _

end Champernowne
