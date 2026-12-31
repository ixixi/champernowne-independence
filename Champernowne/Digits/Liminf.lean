module

public import Champernowne.Digits.Approximation

/-! # Irrational words with bounded complexity ratios along a subsequence -/

@[expose] public noncomputable section
namespace Champernowne.Digits
open Finset Filter NumberField OrbitProof Real
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.CurvePeriods
open scoped Classical

namespace AB

theorem linear_coordinates (f : (Fin 3 → ℚ) →ₗ[ℚ] ℚ) (hf : f ≠ 0) :
    ∃ A B D : ℚ, (A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0) ∧
      ∀ z, f z = A*z 0 + B*z 1 + D*z 2 := by
  let u : Fin 3 → ℚ := ![1,0,0]
  let v : Fin 3 → ℚ := ![0,1,0]
  let w : Fin 3 → ℚ := ![0,0,1]
  have he (z : Fin 3 → ℚ) : f z = f u*z 0 + f v*z 1 + f w*z 2 := by
    have hz : z = z 0 • u + z 1 • v + z 2 • w := by
      funext i
      fin_cases i <;> simp [u,v,w]
    calc
      f z = f (z 0 • u + z 1 • v + z 2 • w) := congrArg f hz
      _ = _ := by simp only [map_add, map_smul, smul_eq_mul]; ring
  refine ⟨_,_,_,?_,he⟩
  by_contra! h
  apply hf
  apply LinearMap.ext
  intro z
  rw [he]
  simp [h.1,h.2.1,h.2.2]

theorem bounded_combination {A B D x b p : ℝ} {i j n : ℕ}
    (hb : 1 < b) (hij : i+n ≤ j)
    (he : |x*b^j - x*b^i - p| ≤ (b^n)⁻¹) (h : A*b^j + B*b^i + D*p = 0) :
    |A + D*x| * b^n ≤ |D*x-B| + |D| := by
  have he' := he.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hb.le))
  have hh : (A+D*x)*b^j = (D*x-B)*b^i + D*(x*b^j-x*b^i-p) := by
    linear_combination h
  apply le_of_mul_le_mul_right _ (show 0 < b^i by positivity)
  calc
    |A+D*x| * b^n * b^i = |A+D*x| * b^(i+n) := by rw [pow_add]; ring
    _ ≤ |A+D*x| * b^j := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hb.le hij) (abs_nonneg _)
    _ = |(A+D*x)*b^j| := by rw [abs_mul,abs_of_pos (by positivity : 0 < b^j)]
    _ ≤ |(D*x-B)*b^i| + |D*(x*b^j-x*b^i-p)| := by rw [hh]; exact abs_add_le _ _
    _ ≤ (|D*x-B|+|D|)*b^i := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < b^i), add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (he'.trans (one_le_pow₀ hb.le))
        (abs_nonneg _))

theorem impossible {b : ℕ} (hb : 1 < b) {x : ℝ} (hx : Irrational x)
    {N i j : ℕ → ℕ} {p : ℕ → ℤ} (hN : Tendsto N atTop atTop)
    (hij : ∀ r, i r + N r ≤ j r)
    (he : ∀ r, |x*(b : ℝ)^(j r)-x*(b : ℝ)^(i r)-(p r : ℝ)| ≤ ((b : ℝ)^(N r))⁻¹)
    (f : (Fin 3 → ℚ) →ₗ[ℚ] ℚ) (hf : f ≠ 0)
    (hzero : ∃ᶠ r in atTop, f (vector b (i r) (j r) (p r)) = 0) : False := by
  obtain ⟨A,B,D,hnz,hf'⟩ := linear_coordinates f hf
  have hbr : 1 < (b : ℝ) := by exact_mod_cast hb
  have hrel : ∃ᶠ r in atTop,
      (A : ℝ)*b^(j r) + (B : ℝ)*b^(i r) + (D : ℝ)*(p r : ℝ) = 0 := by
    apply hzero.mono
    intro r hr
    rw [hf',vector_eq] at hr
    change A*(b : ℚ)^(j r) + B*(b : ℚ)^(i r) + D*(p r : ℚ) = 0 at hr
    exact_mod_cast hr
  have ha : (A : ℝ) + D*x = 0 := by
    by_contra h
    have ht := ((tendsto_pow_atTop_atTop_of_one_lt hbr).comp hN).const_mul_atTop
      (abs_pos.mpr h)
    obtain ⟨r,hr,hlt⟩ := (hrel.and_eventually
      (ht.eventually (eventually_gt_atTop (|(D : ℝ)*x-B| + |(D : ℝ)|)))).exists
    exact hlt.not_ge (bounded_combination hbr (hij r) (he r) hr)
  by_cases hd : D = 0
  · subst D
    simp at ha
    subst A
    obtain ⟨r,hr⟩ := hrel.exists
    have hb' : 0 < (b : ℝ) := by positivity
    have hB : (B : ℝ) * b^(i r) = 0 := by simpa using hr
    have : B = 0 := by exact_mod_cast (mul_eq_zero.mp hB).resolve_right (by positivity)
    simp [this] at hnz
  · apply hx.ne_rat (-A/D)
    rw [Rat.cast_div,Rat.cast_neg,eq_div_iff (by exact_mod_cast hd)]
    linarith

/-- The only subspace input needed here has rational points, one archimedean
system and coordinate forms at all finite places. -/
theorem irrational_excluded {Ω : CoeffField} (hΩ : ST Ω)
    {b : ℕ} (hb : 1 < b) {x : ℝ} (hx : Irrational x)
    {N i j : ℕ → ℕ} {p : ℕ → ℤ} {C : ℕ} (hN : Tendsto N atTop atTop)
    (hij : ∀ r, i r + N r ≤ j r) (hj : ∀ r, j r ≤ C*N r)
    (he : ∀ r, |x*(b : ℝ)^(j r)-x*(b : ℝ)^(i r)-(p r : ℝ)| ≤ ((b : ℝ)^(N r))⁻¹)
    (hp : ∀ r, |(p r : ℝ)| ≤ (b : ℝ)^(j r)) :
    (x : ℂ) ∉ Ω := by
  intro h
  have hb' : 0 < b := by omega
  have hlog : 0 < log b := Real.log_pos (by exact_mod_cast hb)
  obtain ⟨S,hS⟩ := marks b hb'
  let z (r) := vector b (i r) (j r) (p r)
  have ht : Tendsto (fun r => (N r : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hne : ∀ᶠ r in atTop, z r ≠ 0 :=
    Eventually.of_forall fun _ => castVec_ne_zero (vec_ne hb' _ _ _)
  have hi : ∀ᶠ r in atTop, IntegralOutside S (z r) :=
    Eventually.of_forall fun r v hv k => Away.int S _ v hv
  have hh : ∀ᶠ r in atTop, projHt (z r) ≤ log b * C * (N r : ℝ) := by
    refine Eventually.of_forall fun r => ?_
    have hle : i r ≤ j r := by have := hij r; omega
    refine (height_estimate S hb hle (hp r)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj r) hlog.le
  have hr : ∀ᶠ r in atTop, rawProduct (localValues S InfinitePlace.embedding
      (fun _ => system x)) (z r) ≤ exp (-log b * (N r : ℝ)) :=
    Eventually.of_forall fun r => product_estimate S hS x _ _ _ _ hb (he r)
  obtain ⟨f,hf,hzero⟩ := rawCover hΩ S InfinitePlace.embedding InfinitePlace.norm_embedding_eq
    (fun _ => system x) (fun _ => system_li x) (fun _ => system_mem h) ht z
    (mul_nonneg hlog.le (Nat.cast_nonneg C)) hlog hne hi hh hr
  exact impossible hb hx hN hij he f hf hzero

end AB

theorem not_mem_of_good_lengths {Ω : CoeffField} (hΩ : ST Ω)
    (b : Base) (x : ℝ) (hi : Irrational x) (h : GoodLengths (digit b x)) : (x : ℂ) ∉ Ω := by
  obtain ⟨C,hc⟩ := h
  obtain ⟨φ,hφ,hg⟩ := extraction_of_frequently_atTop (hc.and_eventually (eventually_ge_atTop 2))
  let N (r) := φ r / 2
  have hN : Tendsto N atTop atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop (2*a)] with r hr
    unfold N
    omega
  let w := digit b x
  choose i j hij hj he using fun r => separated_repeat (w := w) (Set.toFinite _) (hg r).2 (hg r).1
  have hir : Irrational (digitsValue b w) := by
    rw [show w = digit b x from rfl, digitsValue_digit, Int.fract]
    exact hi.sub_intCast _
  have hex : (digitsValue b w : ℂ) ∉ Ω :=
    AB.irrational_excluded hΩ b.property hir (i := i) (j := j)
      (p := fun r => delta b w (i r) (j r)) hN hij hj (fun r => delta_small b w (he r))
      (fun r => delta_le b w (le_trans (Nat.le_add_right _ _) (hij r)))
  rw [show w = digit b x from rfl, digitsValue_digit, Int.fract, Complex.ofReal_sub,
    Complex.ofReal_intCast] at hex
  exact fun hx => hex (sub_mem hx (intCast_mem _ _))

theorem transcendental_of_good_lengths (b : Base) (x : ℝ) (hi : Irrational x)
    (h : GoodLengths (digit b x)) : Transcendental k (x : ℂ) := by
  have ht : Transcendental ℚ (x : ℂ) := by
    intro ha
    exact not_mem_of_good_lengths periodST b x hi h
      (OAI.NumberTheory.Transcendence.Curves.periodField.algebraMap_mem
        ⟨_,mem_algebraicClosure_iff.mpr ha⟩)
  exact ht.extendScalars _

end Champernowne.Digits
