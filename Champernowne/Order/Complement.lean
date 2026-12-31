module

public import Champernowne.Order.Variation

/-! # The complementary block identity and the linear test -/

@[expose] public noncomputable section

namespace Champernowne

open Finset

/-- Part 4 of Theorem E, for real-valued families in the ambient complex field. -/
def LinearTest {α : Type} (f : α → ℂ) : Prop :=
  ∀ (V : Type) [Fintype V] (X : V ↪ α) (a : V → ℚ), a ≠ 0 →
    Irrational (∑ v, (a v : ℝ) * (f (X v)).re) ∧
      ¬Liouville (∑ v, (a v : ℝ) * (f (X v)).re)

theorem family_real {I : Base → Type} (σ : (b : Base) → I b → Mask) (u : Label I) :
    ((family σ u).re : ℂ) = family σ u := by
  rcases u with ⟨b,r|i⟩ <;> simp [family, ordered, change, moment]

namespace Ordering

variable (b : Base)

/-- The endpoint correction for a finite block in (14). -/
theorem complementary_block (j : ℕ) :
    changeBlock b.val j + 2 * momentBlock b.val 1 j =
      (1 + (b.val : ℝ)⁻¹) * (scale b j - scale b (j+1)) +
        (b.val : ℝ)⁻¹ * momentBlock b.val 0 j := by
  have hb := base_real_pos b
  have h₁ : momentBlock b.val 1 j = ∑ h ∈ range (count b j),
      ((b.val : ℝ)^j + h) * place b j (h+1) := by
    simp only [momentBlock, count, place, pow_one, mul_one_div]
  have h₀ : momentBlock b.val 0 j = ∑ h ∈ range (count b j), place b j (h+1) := by
    simp only [momentBlock, count, place, pow_zero]
  rw [change_eq, h₁, h₀, ← place_end, ← place_telescope]
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro h _
  rw [← place_diff, weight, eq_sub_of_add_eq (count_cast b j), pow_succ]
  field_simp
  ring

/-- Formula (14) with all shifts in place. -/
theorem complementary_order :
    ordered b (fun _ => true) + moment b 1 =
      1 + (b.val : ℂ)⁻¹ + (b.val : ℂ)⁻¹ * moment b 0 := by
  have hs : HasSum (fun i => scale b i - scale b (i+1)) 1 := by
    simpa [scale] using scale_hasSum b 0
  have ha := (change_summable b).hasSum.add ((moment_one_summable b).hasSum.mul_left 2)
  have hc := (hs.mul_left (1+(b.val : ℝ)⁻¹)).add
    ((moment_zero_summable b).hasSum.mul_left (b.val : ℝ)⁻¹)
  simp_rw [complementary_block b] at ha
  have he := congrArg Complex.ofReal (ha.unique hc)
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_one, Complex.ofReal_ofNat, mul_one] at he
  simp only [ordered, change, moment, ite_true]
  linear_combination he

variable {ι : Type} [Fintype ι]

/-- A finite linear combination of changes can be summed blockwise. -/
theorem variation_identity (σ : ι → Mask) (d₀ : ℤ) (d : ι → ℤ) :
    (variation b (maskSum σ d₀ d) : ℂ) =
      d₀ * (1 + (b.val : ℂ)⁻¹ + (b.val : ℂ)⁻¹ * moment b 0 - 2 * moment b 1) +
      ∑ i, (d i : ℂ) * (ordered b (σ i) - moment b 1) := by
  have hsum : variation b (maskSum σ d₀ d) =
      d₀ * (∑' j, changeBlock b.val j) +
        ∑ i, (d i : ℝ) * (∑' j, if σ i (j+1) then changeBlock b.val j else 0) := by
    have hs := ((change_summable b).hasSum.mul_left (d₀ : ℝ)).add
      (hasSum_sum (s := univ) fun i _ => (masked_summable b (σ i)).hasSum.mul_left (d i : ℝ))
    unfold variation
    convert hs.tsum_eq using 2
    ext j
    simp [term, maskSum, maskPair, add_mul, sum_mul, ite_mul, mul_ite]
  rw [hsum, ← complementary_order]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_sum,
    ordered, add_sub_cancel_left, change, ite_true]
  ring

/-- Labelled selection of the two necessary moments and the affected masks. -/
def witnessLabels {I : Base → Type} (e : ι ↪ I b) : Option (Option ι) ↪ Label I where
  toFun
    | none => ⟨b, .inl 0⟩
    | some none => ⟨b, .inl 1⟩
    | some (some i) => ⟨b, .inr (e i)⟩
  inj' := by
    rintro (_|(_|i)) (_|(_|j)) h <;> simp_all

def witnessCoeffs (d₀ : ℤ) (d : ι → ℤ) : Option (Option ι) → ℚ
  | none => d₀ * (b.val : ℚ)⁻¹
  | some none => -2 * (d₀ : ℚ) - ∑ i, (d i : ℚ)
  | some (some i) => (d i : ℚ)

theorem witnessCoeffs_ne {d : ι → ℤ} (d₀ : ℤ) (hd : d ≠ 0) : witnessCoeffs b d₀ d ≠ 0 := by
  intro hz
  apply hd
  funext i
  exact (Int.cast_eq_zero (α := ℚ)).mp (congrFun hz (some (some i)))

variable {I : Base → Type} (σ : (b : Base) → I b → Mask) (e : ι ↪ I b)

theorem witness_value (d₀ : ℤ) (d : ι → ℤ) :
    ∑ u, (witnessCoeffs b d₀ d u : ℝ) * (family σ (witnessLabels b e u)).re =
      variation b (maskSum (σ b ∘ e) d₀ d) - ((d₀ * (1 + (b.val : ℚ)⁻¹) : ℚ) : ℝ) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, family_real, Complex.ofReal_sub,
    Complex.ofReal_ratCast, variation_identity]
  simp only [Fintype.sum_option, witnessCoeffs, witnessLabels,
    family, Function.Embedding.coeFn_mk, Function.comp_apply, Rat.cast_mul, Rat.cast_intCast,
    Rat.cast_inv, Rat.cast_natCast, Rat.cast_sub, Rat.cast_sum, Rat.cast_neg, Rat.cast_ofNat,
    Rat.cast_add, Rat.cast_one, mul_sub, sum_sub_distrib, ← sum_mul]
  ring

/-- Failure of one window test already gives a rational or Liouville witness
among the affected masks and the moments of orders zero and one. -/
theorem failed_rank_witness (h : ¬WindowRank (σ b ∘ e)) :
    ∃ a : Option (Option ι) → ℚ, a ≠ 0 ∧
      ((∃ r : ℚ, (∑ u, (a u : ℝ) * (family σ (witnessLabels b e u)).re) = r) ∨
        Liouville (∑ u, (a u : ℝ) * (family σ (witnessLabels b e u)).re)) := by
  obtain ⟨d₀,d,hd,hg⟩ := failed_rank_gaps h
  obtain ⟨C,hC,hf⟩ := maskSum_bounded (σ b ∘ e) d₀ d
  refine ⟨witnessCoeffs b d₀ d, witnessCoeffs_ne b d₀ hd, ?_⟩
  rw [witness_value]
  rcases variation_alternatives b hC hf hg with ⟨r,hr⟩ | hl
  · exact Or.inl ⟨r - d₀ * (1 + (b.val : ℚ)⁻¹), by rw [hr,Rat.cast_sub]⟩
  · exact Or.inr (forall_liouvilleWith_iff.mp fun p => (hl.liouvilleWith p).sub_rat _)

end Ordering

/-- The implication 4 ⇒ 1 in Theorem E. -/
theorem LinearTest.fullRank {I : Base → Type} {σ : (b : Base) → I b → Mask}
    (h : LinearTest (family σ)) : FullRank σ := by
  intro b ι _ e
  by_contra hh
  obtain ⟨a,ha,hbad⟩ := Ordering.failed_rank_witness b σ e hh
  obtain ⟨hi,hl⟩ := h _ (Ordering.witnessLabels b e) a ha
  rcases hbad with ⟨r,hr⟩ | hbad
  · exact hi ⟨r,hr.symm⟩
  · exact hl hbad

end Champernowne
