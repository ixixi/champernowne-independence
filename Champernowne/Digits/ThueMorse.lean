module

public import Champernowne.Digits.Binary
public import Champernowne.Digits.Liminf
public import Champernowne.Values.Sign

/-! # The Thue–Morse example in the digit and Mahler fields -/

@[expose] public noncomputable section
namespace Champernowne.Digits
open Finset Filter OrbitProof
open scoped Classical

/-- A rational value gives only finitely many distinct tails. -/
theorem periodic_of_rational (b : Base) (w : ℕ → Fin b.val)
    (h : ∃ᶠ i in atTop, (w i).val + 1 < b.val) (q : ℚ) (hq : digitsValue b w = q) :
    ∃ p : ℕ, 0 < p ∧ ∀ᶠ j in atTop, w (j+p) = w j := by
  let u (i j : ℕ) := w (j+i)
  let t (i : ℕ) := digitsValue b (u i)
  let r (i : ℕ) := q.num * (b.val : ℤ)^i - (prefixNat b w i : ℤ)*q.den
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have ht (i) : (r i : ℝ) = t i * q.den := by
    have he := scaled_digitsValue b w i
    rw [hq,Rat.cast_def,div_mul_eq_mul_div,div_eq_iff hd.ne'] at he
    unfold r
    push_cast
    change _ = digitsValue b (fun j => w (j+i)) * _
    rw [he]
    ring
  have hr (i) : 0 ≤ r i ∧ r i ≤ q.den := by
    have hlo : 0 ≤ t i := Real.ofDigits_nonneg _
    have hhi : t i ≤ 1 := Real.ofDigits_le_one _
    have h₁ : (0 : ℝ) ≤ r i := (ht i).symm ▸ mul_nonneg hlo hd.le
    have h₂ : (r i : ℝ) ≤ q.den := (ht i).le.trans (mul_le_of_le_one_left hd.le hhi)
    exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩
  let R (i : Fin (q.den+2)) : Fin (q.den+1) := ⟨(r i.val).toNat, by have := hr i.val; omega⟩
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt R (by simp)
  have hval : (r i.val).toNat = (r j.val).toNat := congrArg Fin.val he
  have hr' : r i.val = r j.val := by have := hr i.val; have := hr j.val; omega
  have hte : t i.val = t j.val :=
    mul_right_cancel₀ hd.ne' ((ht _).symm.trans ((congrArg Int.cast hr').trans (ht _)))
  have hu (i : ℕ) : digit b (t i) = u i := by
    apply digit_digitsValue
    rw [frequently_atTop]
    intro a
    obtain ⟨j,hj,hj'⟩ := frequently_atTop.mp h (a+i)
    exact ⟨j-i,by omega,by simpa [u,Nat.sub_add_cancel (show i ≤ j by omega)] using hj'⟩
  have hue : u i.val = u j.val := by rw [← hu, ← hu, hte]
  have hex : ∃ k l : ℕ, k < l ∧ u k = u l := by
    rcases lt_or_gt_of_ne hij with hl|hl
    · exact ⟨_,_,hl,hue⟩
    · exact ⟨_,_,hl,hue.symm⟩
  obtain ⟨k,l,hkl,hul⟩ := hex
  refine ⟨l-k, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop k] with j hj
  have he := congrFun hul (j-k)
  unfold u at he
  rwa [show j-k+k=j by omega,show j-k+l=j+(l-k) by omega,eq_comm] at he

abbrev two : Base := ⟨2,by decide⟩

def theta : ℝ := digitsValue two thueWord

theorem theta_series : theta = ∑' j, (thue j : ℝ) * (2 : ℝ)⁻¹ ^ (j+1) := by
  simpa [theta,two,thueWord] using digitsValue_eq_tsum two thueWord

theorem theta_digits : digit two theta = thueWord :=
  digit_digitsValue two thueWord thue_nonterminal

theorem theta_irrational : Irrational theta := by
  by_contra h
  obtain ⟨q,hq⟩ := exists_rat_of_not_irrational h
  obtain ⟨p,hp,hper⟩ := periodic_of_rational two thueWord thue_nonterminal q hq
  exact thue_aperiodic p hp hper

theorem theta_transcendental : Transcendental k (theta : ℂ) := by
  apply transcendental_of_good_lengths two _ theta_irrational
  rw [theta_digits]
  exact ⟨8, ((eventually_ge_atTop 1).mono thue_factorCount).frequently⟩

theorem theta_mem_DField : (theta : ℂ) ∈ DField := by
  rw [theta, digitsValue_series]
  apply mul_mem _ (DField.algebraMap_mem ⟨_,reciprocal_mem two⟩)
  apply IntermediateField.subset_adjoin
  refine ⟨_,_,reciprocal_mem two,reciprocal_ne_zero two,norm_reciprocal two,
    letters_finite thueWord,letters_mem thueWord,⟨8,?_⟩,rfl⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (factorCount_map _ (Set.toFinite _) _).trans (thue_factorCount n hn)

def signSeries (z : ℂ) := ∑' j, (-1 : ℂ)^thue j * z^j

theorem signSeries_eq (z : ℂ) (hz : ‖z‖ < 1) :
    signSeries z = (1-z) * signSeries (z^2) := by
  have hz₂ : ‖z^2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (by decide)
  have hs : Summable (fun j => (-1 : ℂ)^thue j * (z^2)^j) := by
    refine Summable.of_norm_bounded
      (summable_geometric_of_lt_one (norm_nonneg _) hz₂) ?_
    intro j
    simp [norm_pow]
  have he : HasSum (fun j => (-1 : ℂ)^thue (2*j) * z^(2*j)) (signSeries (z^2)) := by
    simpa only [signSeries,thue_even,pow_mul] using hs.hasSum
  have ho : HasSum (fun j => (-1 : ℂ)^thue (2*j+1) * z^(2*j+1))
      ((-z)*signSeries (z^2)) := by
    apply (hs.hasSum.mul_left (-z)).congr_fun
    intro j
    have ht : thue j = 0 ∨ thue j = 1 := by unfold thue; omega
    rw [thue_odd, pow_succ, pow_mul]
    rcases ht with ht|ht <;> rw [ht] <;> norm_num <;> ring
  rw [sub_mul,one_mul,sub_eq_add_neg,← neg_mul]
  exact (HasSum.even_add_odd (f := fun j => (-1 : ℂ)^thue j * z^j) he ho).tsum_eq

theorem signSeries_half :
    (theta : ℂ) = 1/2 - signSeries ((2 : ℂ)⁻¹)/4 := by
  have hz : ‖(2 : ℂ)⁻¹‖ < 1 := by rw [norm_inv,Complex.norm_ofNat]; norm_num
  have hs := summable_geometric_of_norm_lt_one hz
  have hw : Summable (fun j => (letter (thueWord j)) * (2 : ℂ)⁻¹ ^ j) := by
    refine Summable.of_norm_bounded hs.norm ?_
    intro j
    have ht : thue j = 0 ∨ thue j = 1 := by unfold thue; omega
    rcases ht with ht|ht <;> simp [letter,thueWord,ht]
  have he : signSeries ((2 : ℂ)⁻¹) =
      2 - 2 * series ((2 : ℂ)⁻¹) (letter ∘ thueWord) := by
    have htwo : ∑' j : ℕ, (2 : ℂ)⁻¹ ^ j = 2 := by
      rw [tsum_geometric_of_norm_lt_one hz]; norm_num
    conv_rhs => lhs; rw [← htwo]
    rw [series,← tsum_mul_left]
    simp only [Function.comp_apply]
    rw [← hs.tsum_sub (hw.mul_left 2)]
    apply tsum_congr
    intro j
    have ht : thue j = 0 ∨ thue j = 1 := by unfold thue; omega
    rcases ht with ht|ht <;> simp [letter,thueWord,ht]
    ring
  have hr : reciprocal two = (2 : ℂ)⁻¹ := by norm_num [reciprocal,two]
  rw [theta, digitsValue_series, hr, he]
  ring

theorem theta_mem_mahlerField : (theta : ℂ) ∈ mahlerField := by
  have hv : signSeries ((2 : ℂ)⁻¹) ∈ mahlerField := by
    apply IsMahlerValue.mem_mahlerField
    exact isMahlerValue_of_sign_series thue (inv_mem (ofNat_mem _ _))
      (by rw [norm_inv, Complex.norm_ofNat]; norm_num) signSeries_eq
  rw [signSeries_half]
  exact sub_mem (div_mem (one_mem _) (ofNat_mem _ _)) (div_mem hv (ofNat_mem _ _))

end Champernowne.Digits
