module

public import Champernowne.Digits.Error
public import Champernowne.Digits.Radix

/-! # Digit consequences of exclusion from every common-scale field -/

@[expose] public noncomputable section
namespace Champernowne.Digits
open Finset Filter OrbitProof
open scoped Classical

variable {N M : ℕ → ℕ}

def reciprocal (b : Base) := (b.val : ℂ)⁻¹

def letter {b : ℕ} (x : Fin b) : ℂ := x.val

theorem reciprocal_mem (b : Base) : reciprocal b ∈ k := inv_mem (natCast_mem _ _)

theorem reciprocal_ne_zero (b : Base) : reciprocal b ≠ 0 := by
  have hb : 0 < b.val := by have := b.property; omega
  unfold reciprocal
  exact inv_ne_zero (by exact_mod_cast hb.ne')

theorem norm_reciprocal (b : Base) : ‖reciprocal b‖ < 1 := by
  rw [reciprocal, norm_inv, Complex.norm_natCast]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < b.val from b.property))

theorem letters_finite {b : ℕ} (w : ℕ → Fin b) : (Set.range (letter ∘ w)).Finite := by
  rw [Set.range_comp]
  exact (Set.toFinite (Set.range w)).image _

theorem letters_mem {b : ℕ} (w : ℕ → Fin b) (j : ℕ) : (letter ∘ w) j ∈ k :=
  natCast_mem _ _

theorem digitsValue_series (b : Base) (w : ℕ → Fin b.val) :
    (digitsValue b w : ℂ) = series (reciprocal b) (letter ∘ w) * reciprocal b := by
  rw [digitsValue_eq_tsum, Complex.ofReal_tsum, series, ← tsum_mul_right]
  apply tsum_congr
  intro i
  simp [letter, reciprocal, pow_succ, mul_assoc]

theorem digitsValue_mem (b : Base) (w : ℕ → Fin b.val)
    (h : Represented N (series (reciprocal b) (letter ∘ w))) :
    (digitsValue b w : ℂ) ∈ BOn N := by
  rw [digitsValue_series]
  exact mul_mem h.mem ((BOn N).algebraMap_mem ⟨_,reciprocal_mem b⟩)

theorem of_series_mem (b : Base) (x : ℝ)
    (h : Represented N (series (reciprocal b) (letter ∘ digit b x))) :
    (x : ℂ) ∈ BOn N := by
  have hd := digitsValue_mem b _ h
  rw [digitsValue_digit] at hd
  have he : (x : ℂ) = ((⌊x⌋ : ℤ) : ℂ) + ((Int.fract x : ℝ) : ℂ) := by
    exact_mod_cast (Int.floor_add_fract x).symm
  rw [he]
  exact add_mem (intCast_mem _ _) hd

theorem mem_of_prefixes (b : Base) (x : ℝ) (hN : StrictMono N) (hM : LongPrefixes N M)
    {C : ℕ} (h : ∀ᶠ i in atTop, complexity (digit b x) (M i) (N i) ≤ C*N i) :
    (x : ℂ) ∈ BOn N := by
  apply of_series_mem b x
  exact represented_of_prefixes hN hM (reciprocal_mem b) (reciprocal_ne_zero b)
    (norm_reciprocal b) (letters_finite _) (letters_mem _)
    (h.mono fun _ hi => (complexity_map _ _ _ _).trans hi)

theorem mem_of_factor_bounds (b : Base) (x : ℝ) (hN : StrictMono N) {C : ℕ}
    (h : ∀ᶠ i in atTop, factorCount (digit b x) (N i) ≤ C*N i) :
    (x : ℂ) ∈ BOn N := by
  apply of_series_mem b x
  exact represented_of_factors hN (reciprocal_mem b) (reciprocal_ne_zero b)
    (norm_reciprocal b) (letters_finite _) (letters_mem _)
    (h.mono fun _ hi => (factorCount_map _ (Set.toFinite _) _).trans hi)

theorem mem_of_good_lengths (b : Base) (x : ℝ) (h : GoodLengths (digit b x)) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ (x : ℂ) ∈ BOn N := by
  obtain ⟨C,hc⟩ := h
  obtain ⟨N,hN,h⟩ := extraction_of_frequently_atTop hc
  exact ⟨N,hN,mem_of_factor_bounds b x hN (Eventually.of_forall h)⟩

theorem mem_of_log_edits (b : Base) (x : ℝ) {c D : ℝ}
    (h : ∃ᶠ M in atTop, ∃ v : ℕ → Fin b.val, SimplePrefix v c M ∧
      (hamming (digit b x) v M : ℝ) ≤ D*Real.log M) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ (x : ℂ) ∈ BOn N := by
  have hm : ∃ᶠ M in atTop, ∃ v : ℕ → ℂ, SimplePrefix v c M ∧
      (hamming (letter ∘ digit b x) v M : ℝ) ≤ D*Real.log M := by
    apply h.mono
    rintro M ⟨v,hv,hd⟩
    refine ⟨letter ∘ v, fun j hj hj' => ?_, ?_⟩
    · exact (Nat.cast_le.mpr (complexity_map _ _ _ _)).trans (hv j hj hj')
    · exact (Nat.cast_le.mpr (hamming_map _ _ _ _)).trans hd
  obtain ⟨N,hN,hr⟩ := represented_of_edits (reciprocal_mem b) (reciprocal_ne_zero b)
    (norm_reciprocal b) (letters_finite _) (letters_mem _) hm
  exact ⟨N,hN,of_series_mem b x hr⟩

theorem prefixConsequences_of_not_mem (x : ℝ)
    (h : ∀ N : ℕ → ℕ, StrictMono N → (x : ℂ) ∉ BOn N) : prefixConsequences x := by
  intro b c _
  constructor
  · by_contra hbad
    have hf (i : ℕ) : ∃ᶠ n in atTop, (complexity (digit b x) ((i+1)*n) n : ℝ) ≤ c*n := by
      rw [Filter.Frequently]
      simp only [not_le]
      exact fun he => hbad ⟨i+1, by omega, he⟩
    obtain ⟨N,hN,hcomp⟩ := extraction_forall_of_frequently hf
    let M (i : ℕ) := (i+1)*N i
    have hM : LongPrefixes N M := by
      intro r
      filter_upwards [eventually_ge_atTop r] with i hi
      exact Nat.mul_le_mul_right _ (by omega)
    obtain ⟨C,hC⟩ := exists_nat_gt c
    apply h N hN
    apply mem_of_prefixes b x hN hM (C := C)
    apply Eventually.of_forall
    intro i
    exact_mod_cast (hcomp i).trans (mul_le_mul_of_nonneg_right hC.le (Nat.cast_nonneg _))
  · intro D
    by_contra hbad
    have hf : ∃ᶠ M in atTop, ∃ v : ℕ → Fin b.val, SimplePrefix v c M ∧
        (hamming (digit b x) v M : ℝ) ≤ D*Real.log M := by
      rw [Filter.Frequently]
      simpa only [not_exists, not_and, not_le] using hbad
    obtain ⟨N,hN,hm⟩ := mem_of_log_edits b x hf
    exact h N hN hm

end Champernowne.Digits
