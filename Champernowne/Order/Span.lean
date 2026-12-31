module

public import Champernowne.Order.Rank

/-! # The window criterion in terms of the span of rational rows -/

@[expose] public noncomputable section

namespace Champernowne

open Filter

variable {ι : Type} [Fintype ι]

/-- The leading coordinate, indexed by `none`, is always one. -/
def maskRow (v : ι → Bool) : Option ι → ℚ
  | none => 1
  | some i => if v i then 1 else 0

lemma maskRow_dot (v : ι → Bool) (d₀ : ℚ) (d : ι → ℚ) :
    maskRow v ⬝ᵥ (fun i => i.elim d₀ d) = maskPair v d₀ d := by
  simp [dotProduct, Fintype.sum_option, maskRow, maskPair, ite_mul]

theorem separates_iff_span (v : ℕ → ι → Bool) (L : ℕ) :
    Separates ℤ v L ↔
      Submodule.span ℚ (Set.range (fun j : Fin L => maskRow (v j.val))) = ⊤ := by
  classical
  rw [separates_int_iff_rat]
  constructor
  · intro h
    by_contra hn
    obtain ⟨f,hf,hf'⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hn) inferInstance
    let d (i : Option ι) := f (Pi.single i (1 : ℚ))
    have he (x : Option ι → ℚ) : f x = x ⬝ᵥ d := by
      calc
        f x = f (∑ i, x i • Pi.single i (1 : ℚ)) := congrArg f (pi_eq_sum_univ' x)
        _ = _ := by simp [dotProduct,d,map_sum]
    have hh : ∀ j < L, maskPair (v j) (d none) (fun i => d (some i)) = 0 := by
      intro j hj
      have hd : (fun i : Option ι => i.elim (d none) (fun a => d (some a))) = d := by
        funext a
        cases a <;> rfl
      rw [← maskRow_dot,hd,← he,← Submodule.mem_bot ℚ,← hf']
      exact Submodule.mem_map.mpr ⟨maskRow (v j),Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩,rfl⟩
    obtain ⟨hd₀,hd⟩ := h _ _ hh
    have hz : d = 0 := by
      funext i
      cases i with
      | none => exact hd₀
      | some i => exact congrFun hd i
    apply hf
    ext x
    simp [he,hz]
  · intro hs d₀ d h
    let D := fun i : Option ι => i.elim d₀ d
    have he (x : Option ι → ℚ) : x ⬝ᵥ D = 0 := by
      have hx : x ∈ Submodule.span ℚ (Set.range (fun j : Fin L => maskRow (v j.val))) := by
        rw [hs]
        trivial
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j,rfl⟩ := hx
        exact (maskRow_dot (v j.val) _ _).trans (h _ j.isLt)
      | zero => simp
      | add _ _ _ _ h₁ h₂ => rw [add_dotProduct,h₁,h₂,add_zero]
      | smul _ _ _ h₁ => rw [smul_dotProduct,h₁,smul_zero]
    have hz (i : Option ι) : D i = 0 := by simpa using he (Pi.single i 1)
    exact ⟨hz none,funext fun i => hz (some i)⟩

/-- Condition (13) with the exact consecutive windows in the statement. -/
theorem windowRank_iff_span (σ : ι → Mask) :
    WindowRank σ ↔ ∃ L : ℕ, 0 < L ∧ ∀ᶠ n in atTop,
      Submodule.span ℚ (Set.range (fun j : Fin L => maskRow (fun i => σ i (n+j.val)))) = ⊤ := by
  simp_rw [WindowRank,separates_iff_span]

end Champernowne
