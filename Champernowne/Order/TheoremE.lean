module

public import Champernowne.Order.Criterion
public import Champernowne.Order.Span
public import Champernowne.Main.Moving

/-! # Theorem E for arbitrary labelled reversals -/

@[expose] public noncomputable section

namespace Champernowne

/-- The four criteria include all moments at every base. -/
theorem theoremE {I : Base → Type} (σ : (b : Base) → I b → Mask) :
    List.TFAE [FullRank σ, AllMoving (family σ), IntegerBound (family σ), LinearTest (family σ)] :=
  criterion_of_moving σ FullRank.moving

/-- With at most one extra mask per base, both orders must occur with
bounded gaps on a tail.  The family still includes both low moments. -/
theorem singleMask_rank_iff {I : Base → Type} [∀ b, Subsingleton (I b)]
    (σ : (b : Base) → I b → Mask) :
    FullRank σ ↔ ∀ b i, ∃ L : ℕ, 0 < L ∧
      ∀ᶠ n in Filter.atTop, ∀ a : Bool, ∃ j < L, σ b i (n+j) = a := by
  classical
  constructor
  · intro hr b i
    apply (windowRank_single_iff _).mp
    exact hr b Unit ⟨fun _ => i, Function.injective_of_subsingleton _⟩
  · intro hg b V _ e
    have : Subsingleton V := ⟨fun i j => e.injective (Subsingleton.elim _ _)⟩
    cases isEmpty_or_nonempty V with
    | inl h =>
      refine ⟨1, one_pos, Filter.Eventually.of_forall fun n d₀ d hd => ?_⟩
      exact ⟨by simpa [maskPair] using hd 0 one_pos, Subsingleton.elim _ _⟩
    | inr h =>
      let : Unique V := ⟨⟨h.some⟩,fun _ => Subsingleton.elim _ _⟩
      obtain ⟨L,hL,he⟩ := hg b (e default)
      refine ⟨L,hL,he.mono fun n hn d₀ d hd => ?_⟩
      obtain ⟨j,hj,h₀⟩ := hn false
      obtain ⟨k,hk,h₁⟩ := hn true
      have hz : d₀ = 0 := by
        simpa only [maskPair,Fintype.sum_unique,Function.comp_apply,h₀, Bool.false_eq_true,
          ite_false,add_zero] using hd j hj
      refine ⟨hz,funext fun i => ?_⟩
      rw [Subsingleton.elim i default]
      simpa only [maskPair,Fintype.sum_unique,Function.comp_apply,h₁,ite_true,hz,zero_add,
        Pi.zero_apply] using hd k hk

end Champernowne
