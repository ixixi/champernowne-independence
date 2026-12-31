module

public import Champernowne.Digits.Steps
public import Champernowne.Core.Height

/-! # Two coefficients for all short overlaps of two words -/

@[expose] public noncomputable section
namespace Champernowne.Digits
open Finset NumberField OrbitProof OAI.NumberTheory.Transcendence.Arith
open scoped Classical

/-- A height bound inside the fixed number field. -/
def Budget (K : NumField) (H : ℝ) (z : ℂ) : Prop := z ∈ K ∧ absLogHeight₁ z ≤ H

namespace Budget
variable {K : NumField} {H F : ℝ} {x y : ℂ}

theorem mono (hx : Budget K H x) (h : H ≤ F) : Budget K F x := ⟨hx.1, hx.2.trans h⟩

variable [NumberField K]

theorem zero (h : 0 ≤ H) : Budget K H 0 := by
  refine ⟨zero_mem _, ?_⟩
  change absLogHeight₁ ((0 : K) : ℂ) ≤ _
  rwa [absLogHeight_coe, height_zero]

theorem one (h : 0 ≤ H) : Budget K H 1 := by
  refine ⟨one_mem _, ?_⟩
  change absLogHeight₁ ((1 : K) : ℂ) ≤ _
  rwa [absLogHeight_coe, height_one]

theorem add (hx : Budget K H x) (hy : Budget K F y) :
    Budget K (Real.log 2 + (H+F)) (x+y) := by
  refine ⟨add_mem hx.1 hy.1, le_trans ?_ (add_le_add_right (add_le_add hx.2 hy.2) _)⟩
  let X : K := ⟨x, hx.1⟩
  let Y : K := ⟨y, hy.1⟩
  change absLogHeight₁ ((X+Y : K) : ℂ) ≤ Real.log 2 + (absLogHeight₁ (X : ℂ) + absLogHeight₁ (Y : ℂ))
  simpa only [absLogHeight_coe] using (show height (X+Y) ≤ _ from height_add_le X Y)

theorem neg (hx : Budget K H x) : Budget K H (-x) := by
  refine ⟨neg_mem hx.1, le_trans ?_ hx.2⟩
  let X : K := ⟨x, hx.1⟩
  change absLogHeight₁ ((-X : K) : ℂ) ≤ absLogHeight₁ (X : ℂ)
  rw [absLogHeight_coe, absLogHeight_coe, height_neg]

theorem sub (hx : Budget K H x) (hy : Budget K F y) :
    Budget K (Real.log 2 + (H+F)) (x-y) := by rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem mul (hx : Budget K H x) (hy : Budget K F y) : Budget K (H+F) (x*y) := by
  refine ⟨mul_mem hx.1 hy.1, le_trans ?_ (add_le_add hx.2 hy.2)⟩
  let X : K := ⟨x, hx.1⟩
  let Y : K := ⟨y, hy.1⟩
  change absLogHeight₁ ((X*Y : K) : ℂ) ≤ absLogHeight₁ (X : ℂ) + absLogHeight₁ (Y : ℂ)
  simpa only [absLogHeight_coe] using (show height (X*Y) ≤ _ from height_mul_le X Y)

theorem div (hx : Budget K H x) (hy : Budget K F y) : Budget K (H+F) (x/y) := by
  refine ⟨div_mem hx.1 hy.1, le_trans ?_ (add_le_add hx.2 hy.2)⟩
  let X : K := ⟨x, hx.1⟩
  let Y : K := ⟨y, hy.1⟩
  change absLogHeight₁ ((X/Y : K) : ℂ) ≤ absLogHeight₁ (X : ℂ) + absLogHeight₁ (Y : ℂ)
  simpa only [absLogHeight_coe] using (show height (X/Y) ≤ _ from height_div_le X Y)

theorem pow (hx : Budget K H x) (d : ℕ) : Budget K (d*H) (x^d) := by
  refine ⟨pow_mem hx.1 _, le_trans ?_ (mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg d))⟩
  let X : K := ⟨x, hx.1⟩
  change absLogHeight₁ ((X^d : K) : ℂ) ≤ d * absLogHeight₁ (X : ℂ)
  rw [absLogHeight_coe, absLogHeight_coe, height_pow]

end Budget

/-- The value of the indicated segment, shifted back to the origin. -/
def segment (a : ℂ) (w : ℕ → ℂ) (i d : ℕ) : ℂ := ∑ r ∈ range d, w (i+r) * a^r

variable {K : NumField} [NumberField K] {H : ℝ} {a : ℂ} {u v w : ℕ → ℂ} {l : ℕ}

theorem segment_congr {i j d : ℕ} (h : ∀ r < d, u (i+r) = v (j+r)) :
    segment a u i d = segment a v j d :=
  sum_congr rfl fun r hr => by rw [h r (mem_range.mp hr)]

theorem segment_add (a : ℂ) (w : ℕ → ℂ) (i d e : ℕ) :
    segment a w i (d+e) = segment a w i d + a^d * segment a w (i+d) e := by
  rw [segment, segment, segment, sum_range_add, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [Nat.add_assoc, pow_add]
  ring

theorem segment_budget (ha : Budget K H a) (hw : ∀ i, Budget K H (w i)) (i d : ℕ) :
    Budget K ((Real.log 2 + 2*H)*d) (segment a w i d) := by
  induction d generalizing i with
  | zero => simp [segment]; exact Budget.zero le_rfl
  | succ d ih =>
    rw [show d+1=1+d by omega, segment_add]
    have h := (hw i).add (ha.mul (ih (i+1)))
    rw [show segment a w i 1 = w i by simp [segment], pow_one]
    exact h.mono (by push_cast; linarith)

def Overlap (u v : ℕ → ℂ) (l d : ℕ) : Prop :=
  0 < d ∧ 2*d ≤ l ∧ ∀ i, d+i < l → u (d+i) = v i

theorem overlap_segment {d e : ℕ} (h : Overlap u v l d) (he : d+e ≤ l) :
    segment a u d e = segment a v 0 e := by
  apply segment_congr
  intro r hr
  rw [Nat.zero_add]
  exact h.2.2 r (by omega)

theorem commute {d e f : ℕ} (h : Overlap u v l d) (he : Overlap u v l (d+e))
    (hf : Overlap u v l (d+f)) :
    segment a v 0 e * (1-a^f) = segment a v 0 f * (1-a^e) := by
  have he' := he.2.1
  have hf' := hf.2.1
  have hs : d + (e+f) ≤ l := by omega
  have aux {e f : ℕ} (he : Overlap u v l (d+e)) (hs : d + (e+f) ≤ l) :
      segment a v 0 (e+f) = segment a v 0 e + a^e * segment a v 0 f := by
    rw [← overlap_segment h hs, segment_add, overlap_segment h (by omega),
      overlap_segment he (by omega)]
  have h1 := aux he hs
  rw [add_comm e f, aux hf (by omega)] at h1
  linear_combination -h1

theorem segment_overlap_formula (ha : ‖a‖ < 1) {d f : ℕ} (h : Overlap u v l d)
    (hf : Overlap u v l (d+f)) (hp : 0 < f) {e : ℕ} (he : Overlap u v l (d+e)) :
    segment a u 0 (d+e) = (segment a u 0 d + a^d * (segment a v 0 f / (1-a^f))) +
      a^(d+e) * (-(segment a v 0 f / (1-a^f))) := by
  have hne : 1 - a^f ≠ 0 := sub_ne_zero.mpr fun h' => by
    have hlt : ‖a^f‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ha hp.ne'
    rw [← h', norm_one] at hlt
    exact lt_irrefl _ hlt
  have he' := he.2.1
  rw [segment_add, Nat.zero_add, overlap_segment h (by omega), pow_add]
  field_simp
  linear_combination a^d * commute (a := a) h he hf

/-- Formula (11), including empty and singleton sets of possible distances. -/
theorem overlap_weights (hH : 0 ≤ H) (ha : Budget K H a) (habs : ‖a‖ < 1)
    (hu : ∀ i, Budget K H (u i)) (hv : ∀ i, Budget K H (v i))
    {n : ℕ} (hl : l < n) :
    ∃ A B : ℂ, Budget K (10*(Real.log 2 + 2*H)*n) A ∧
      Budget K (10*(Real.log 2 + 2*H)*n) B ∧
      ∀ d, Overlap u v l d → segment a u 0 d = A + a^d * B := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hz : Budget K (10*(Real.log 2 + 2*H)*n) 0 := Budget.zero (by positivity)
  by_cases h : ∃ d, Overlap u v l d
  · let d := Nat.find h
    have hd : Overlap u v l d := Nat.find_spec h
    have hd' := hd.2.1
    have hdn : (d : ℝ) ≤ n := by exact_mod_cast (show d ≤ n by omega)
    have hdv := segment_budget ha hu 0 d
    by_cases hf : ∃ f, 0 < f ∧ Overlap u v l (d+f)
    · obtain ⟨f, hp, hf⟩ := hf
      have hf' := hf.2.1
      have hfn : (f : ℝ) ≤ n := by exact_mod_cast (show f ≤ n by omega)
      have hR := (segment_budget ha hv 0 f).div ((Budget.one (K := K) le_rfl).sub (ha.pow f))
      have hA := hdv.add ((ha.pow d).mul hR)
      refine ⟨_, _, hA.mono ?_, hR.neg.mono ?_, ?_⟩
      · nlinarith
      · nlinarith
      · intro j hj
        obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ j from Nat.find_min' h hj)
        exact segment_overlap_formula habs hd hf hp hj
    · refine ⟨_, _, hdv.mono (by nlinarith), hz, ?_⟩
      intro j hj
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ j from Nat.find_min' h hj)
      have he : e = 0 := by by_contra! hh; exact hf ⟨e, by omega, hj⟩
      simp [he]
  · exact ⟨_, _, hz, hz, fun j hj => (h ⟨j, hj⟩).elim⟩

end Champernowne.Digits
