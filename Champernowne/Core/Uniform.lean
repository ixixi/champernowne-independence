module

public import Champernowne.Core.Sequential

/-! # The uniform moving bound from sequential non-cancellation -/

@[expose] public noncomputable section

namespace Champernowne

open Filter OrbitProof NumberField

variable {α J L V : Type} {N : ℕ → ℕ} {Ω : CoeffField} {f : α → ℂ}

private theorem size_mul {b : J → (V →₀ ℕ) → ℂ} {S : Finset (V →₀ ℕ)} {D C : ℝ}
    {n : ℕ} {t : ℂ} (ht : t ≠ 0) (h : HasSize S b D n) (hc : ‖t⁻¹‖ ≤ Real.exp (C*n)) :
    HasSize S (fun j μ => b j μ * t) (D+C) n := by
  obtain ⟨j, μ, hμ, h⟩ := h
  refine ⟨j, μ, hμ, ?_⟩
  rw [norm_mul, show -(D+C)*(n : ℝ) = -D*n + -(C*n) by ring, Real.exp_add, Real.exp_neg]
  apply mul_le_mul h _ (by positivity) (norm_nonneg _)
  rw [norm_inv] at hc
  simpa using one_div_le_one_div_of_le (inv_pos.mpr (norm_pos_iff.mpr ht)) hc

private theorem polySum_mul [Fintype J] (S : Finset (V →₀ ℕ)) (κ : J → ℂ)
    (b : J → (V →₀ ℕ) → ℂ) (x : V → ℂ) (t : ℂ) :
    PolySum S κ (fun j μ => b j μ * t) x = PolySum S κ b x * t := by
  simp only [PolySum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, Finset.sum_mul]
  exact congrArg (κ i * ·) (Finset.sum_congr rfl fun j _ => by ring)

/-- Uniformity is a consequence of ruling out a single rapidly decaying sequence.
The common denominator does not depend on the index of the sequence. -/
theorem Sequential.moving (hf : Sequential (fun a _ => f a) Ω) (hN : StrictMono N) :
    Moving f N Ω := by
  classical
  intro V J L hV hJ hL X κ hκ hli β hβ K₀ hK₀ S D hD
  obtain ⟨t, ht, _, hβt⟩ := clear_tuple hN hβ
  obtain ⟨K, hK, hle, m, hm, hr⟩ := common_data K₀ (β := fun l => β l * t) hβt
  by_contra h
  have bad (A : ℕ) : ∃ᶠ n in atTop, ∃ a : J → (V →₀ ℕ) → L → ℂ,
      (∀ j μ, μ ∈ S → ∀ l, a j μ l ∈ K₀ ∧ absLogHeight₁ (a j μ l) ≤ D * N n) ∧
      HasSize S (combine β a) D (N n) ∧
      ‖PolySum S κ (combine β a) (f ∘ X)‖ < Real.exp (-((A:ℝ)+1) * N n) := by
    have h' := not_eventually.mp (fun hn => h ⟨(A:ℝ)+1, by positivity, hn⟩)
    simpa only [not_forall, not_imp, not_le, exists_prop] using h'
  obtain ⟨φ, hφ, hφ'⟩ := extraction_forall_of_frequently bad
  choose a ha hs he using hφ'
  let M := N ∘ φ
  have hM : StrictMono M := hN.comp hφ
  let b (j : J) (μ : V →₀ ℕ) (n : ℕ) := combine β (a n) j μ * t
  have hb : ∀ j μ, μ ∈ S → VarRep M K m (b j μ) := by
    intro j μ hμ
    have hn : ∀ l, (fun n => a n j μ l) ∈ repRing M hM K m := by
      intro l
      have hy : ∀ n, a n j μ l ∈ K := fun n => hle (ha n j μ hμ l).1
      have hy' : HeightO M (fun n => a n j μ l) :=
        ⟨D, Eventually.of_forall fun n => (ha n j μ hμ l).2⟩
      exact ⟨VarRep.exact hM hy' hy, hy'.expO hy⟩
    have hv : ∀ l, (fun _ : ℕ => β l * t) ∈ repRing M hM K m :=
      fun l => ⟨(hr l).reindex hφ.tendsto_atTop, ExpO.const hM _⟩
    have hsum : ∑ l, (fun n => a n j μ l) * (fun _ : ℕ => β l * t) ∈ repRing M hM K m :=
      (repRing M hM K m).sum_mem fun l _ => mul_mem (hn l) (hv l)
    have eq : b j μ = ∑ l, (fun n => a n j μ l) * (fun _ : ℕ => β l * t) := by
      funext n
      simp [b, combine, Finset.sum_mul, Finset.sum_apply, mul_assoc]
    rw [eq]
    exact hsum.1
  have hsize : ∃ D' : ℝ, ∀ᶠ n in atTop, HasSize S (fun j μ => b j μ n) D' (M n) := by
    obtain ⟨C, hc⟩ := ExpO.const hM t⁻¹
    exact ⟨D+C, hc.mono fun n hn => size_mul ht (hs n) hn⟩
  have hv : Rapid M (fun n => PolySum S κ (combine β (a n)) (f ∘ X)) := by
    intro A
    filter_upwards [eventually_ge_atTop A] with n hn
    apply (he n).le.trans
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right
      (neg_le_neg ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one)))
      (by positivity)
  apply hf M hM V J X κ hκ hli K m hm S b hb hsize
  have hmul := hv.mul_expO (ExpO.const hM t)
  convert hmul using 1
  funext n
  exact polySum_mul S κ _ (f ∘ X) t

end Champernowne
