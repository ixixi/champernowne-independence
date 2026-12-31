module

public import Champernowne.Transfer.Fraction
public import Champernowne.Transfer.Rate

/-!
# A bound for finite sums with arbitrary homogeneous denominators

The constant in the upper bound on the rate depends on the fixed rows,
and not on the coefficients or their supports.  Clearing a homogeneous
denominator shifts the numerical cutoff and the tagged weights by exactly
the same amount in the argument below.
-/

@[expose] public noncomputable section

namespace Champernowne.Transfer

open Filter HahnSeries

variable {F : Ultrafilter ℕ} {K : NumField} {Γ I : Type} [AddCommGroup Γ]
variable {N : ℕ → ℕ} {P : UnitFrame K (SeqField F K) Γ}
variable {C r : ℝ}

/-- The elementary half of the rate estimates for degree representatives. -/
def UnitRates (N : ℕ → ℕ) (P : UnitFrame K (SeqField F K) Γ) : Prop :=
  ∀ g, Rate N (P.w g) (toComplexSeq F K (P.u g))

theorem rate_scalar (hN : Tendsto N (F : Filter ℕ) atTop) (a : K) :
    Rate N 0 (toComplexSeq F K (algebraMap K (SeqField F K) a)) :=
  Rate.const hN (a : ℂ)

theorem rate_evaluate (hN : Tendsto N (F : Filter ℕ) atTop)
    (hu : UnitRates N P) {c : Γ →₀ K} (h : Agree r (tag P c) 0) :
    Rate N r (toComplexSeq F K (evaluate P c)) := by
  rw [evaluate, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  apply Rate.sum hN
  intro g hg
  have hge : r ≤ P.w g := le_of_not_gt fun hlt =>
    Finsupp.mem_support_iff.mp hg ((tag_agree_zero P c r).mp h g hlt)
  rw [Algebra.smul_def, map_mul]
  simpa using (rate_scalar hN (c g)).mul ((hu g).mono hge)

theorem Lift.rate (hN : Tendsto N (F : Filter ℕ) atTop) (hu : UnitRates N P)
    {x : SeqField F K} {t : HahnSeries ℝ (SeqField F K)}
    (h : Lift P x t) (ha : Agree r t 0) : Rate N r (toComplexSeq F K x) := by
  obtain ⟨c, rfl, rfl⟩ := h
  exact rate_evaluate hN hu ha

theorem Den.rate (hN : Tendsto N (F : Filter ℕ) atTop) (hu : UnitRates N P)
    {x : SeqField F K} (h : Den P r x) : Rate N r (toComplexSeq F K x) :=
  h.2.rate hN hu (Agree.order_iff.mpr orderTop_single_le)

variable [Fintype I] {α : I → SeqField F ℂ}

/-- A fixed list of rows times a column of regular or fractional coefficients. -/
def pair (α : I → SeqField F ℂ) (x : I → SeqField F K) : SeqField F ℂ :=
  ∑ i, α i * toComplexSeq F K (x i)

theorem pair_zero : pair α (0 : I → SeqField F K) = 0 := by simp [pair]

theorem pair_add (α : I → SeqField F ℂ) (x y : I → SeqField F K) :
    pair α (x + y) = pair α x + pair α y := by
  simp [pair, mul_add, Finset.sum_add_distrib]

theorem pair_sub (α : I → SeqField F ℂ) (x y : I → SeqField F K) :
    pair α (x - y) = pair α x - pair α y := by
  simp [pair, mul_sub, Finset.sum_sub_distrib]

theorem pair_mul (α : I → SeqField F ℂ) (x : I → SeqField F K) (d : SeqField F K) :
    pair α (fun i => x i * d) = pair α x * toComplexSeq F K d := by
  simp [pair, Finset.sum_mul, mul_assoc]

/-- Support-independent upper bound, in the form used by the transfer. -/
def Upper (N : ℕ → ℕ) (P : UnitFrame K (SeqField F K) Γ)
    (α : I → SeqField F ℂ) (C : ℝ) : Prop :=
  ∀ (c : I → Γ →₀ K) (r : ℝ),
    Rate N r (pair α (fun i => evaluate P (c i))) →
    ∀ i g, c i g ≠ 0 → r ≤ P.w g + C

theorem Upper.lift (hu : Upper N P α C)
    {x : I → SeqField F K} {t : I → HahnSeries ℝ (SeqField F K)}
    (h : ∀ i, Lift P (x i) (t i)) (hr : Rate N r (pair α x)) :
    ∀ i, Agree (r - C) (t i) 0 := by
  unfold Lift at h
  choose c hc hd using h
  have hx : (fun i => evaluate P (c i)) = x := funext hc
  intro i
  rw [← hd, tag_agree_zero]
  intro g hg
  by_contra hn
  exact (hu c r (by rwa [hx]) i g hn).not_gt (by linarith)

/-- The cutoff is not weakened by the size, degree or weight of the
common homogeneous denominator. -/
theorem Upper.fraction (hN : Tendsto N (F : Filter ℕ) atTop) (hw : UnitRates N P)
    (hu : Upper N P α C)
    {x : I → SeqField F K} {t : I → HahnSeries ℝ (SeqField F K)}
    (h : ∀ i, Fraction P (x i) (t i)) (hr : Rate N r (pair α x)) :
    ∀ i, Agree (r - C) (t i) 0 := by
  obtain ⟨ρ, d, hd, hp⟩ := Fraction.common Finset.univ (fun i _ => h i)
  have hx : Rate N (r+ρ) (pair α (fun i => x i * d)) := by
    rw [pair_mul]
    exact hr.mul (hd.rate hN hw)
  have ht := hu.lift (t := fun i => t i * single ρ d) (fun i => hp i (Finset.mem_univ _)) hx
  intro i a ha
  have he := ht i (a + ρ) (by linarith)
  rw [coeff_mul_single_add, coeff_zero] at he
  exact (mul_eq_zero.mp he).resolve_right hd.1

theorem pair_rate (hN : Tendsto N (F : Filter ℕ) atTop) (hw : UnitRates N P)
    (hα : ∀ i, Rate N C (α i)) {x : I → SeqField F K}
    {t : I → HahnSeries ℝ (SeqField F K)}
    (h : ∀ i, Lift P (x i) (t i)) (hr : ∀ i, Agree r (t i) 0) :
    Rate N (C+r) (pair α x) :=
  Rate.sum hN fun i _ => (hα i).mul ((h i).rate hN hw (hr i))

/-- The singleton-row case gives the exact rate for a homogeneous
denominator, including weight zero. -/
theorem Den.inverse_rate
    (hu : Upper N P (fun _ : Unit => (1 : SeqField F ℂ)) 0)
    {x : SeqField F K} (h : Den P r x) : Rate N (-r) (toComplexSeq F K x)⁻¹ := by
  apply Rate.inv_of_upper
  intro a ha
  by_contra! hh
  have he : Rate N a (pair (fun _ : Unit => (1 : SeqField F ℂ)) (fun _ => x)) := by
    simpa [pair] using ha
  have hz := hu.lift (t := fun _ => single r x) (fun _ => h.2) he () r (by linarith)
  exact h.1 (by simpa using hz)

theorem Fraction.rate (hN : Tendsto N (F : Filter ℕ) atTop) (hw : UnitRates N P)
    (hu : Upper N P (fun _ : Unit => (1 : SeqField F ℂ)) 0)
    {x : SeqField F K} {t : HahnSeries ℝ (SeqField F K)}
    (h : Fraction P x t) (ha : Agree r t 0) : Rate N r (toComplexSeq F K x) := by
  obtain ⟨ρ, d, hd, hp⟩ := h
  have ht := hp.rate hN hw (ha.mul_zero (Agree.order_iff.mpr orderTop_single_le))
  have hn : toComplexSeq F K d ≠ 0 := (map_ne_zero _).mpr hd.1
  simpa [map_mul, mul_assoc, hn] using ht.mul (hd.inverse_rate hu)

end Champernowne.Transfer
