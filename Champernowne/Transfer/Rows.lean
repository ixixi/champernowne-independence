module

public import Champernowne.Transfer.Basis
public import Champernowne.Transfer.Stable
public import Champernowne.Support.Shift
public import Champernowne.Transfer.Evaluate
public import Champernowne.Core.Growth

/-! # From the number-field estimate to fixed rows -/

@[expose] public noncomputable section

namespace Champernowne.Transfer

open Filter OrbitProof NumberField OAI.NumberTheory.Transcendence.Arith

variable {F : Ultrafilter ℕ} {K : NumField} [NumberField K]
    {Γ I J : Type} [AddCommGroup Γ] {P : UnitFrame K (SeqField F K) Γ}
    {N : ℕ → ℕ} {Ω : CoeffField} {H : ℝ}
    [Fintype I] [Fintype J] {E : I → SeqField F K} {κ : J → ℂ}


theorem upper_prod (h : P.Bound N Ω) (hh : 0 ≤ H)
    (he : LinearIndependent P.R E) (hs : ∀ i, SeqHeight N H (E i))
    (hk : ∀ j, κ j ∈ Ω) (hl : LinearIndependent K κ) :
    Upper N P (fun ij : I × J =>
      toComplexSeq F K (E ij.1) * Germ.const (κ ij.2)) (supportCost K (Fintype.card I) H) := by
  intro c r hr ij g hg
  have hp : Rate N r (P.form E κ (fun i j => c (i,j))) := by
    simpa only [UnitFrame.form, pair, Fintype.sum_prod_type, map_mul, evaluate,
      mul_assoc, mul_comm, mul_left_comm] using hr
  exact h E κ _ hh he hs hk hl r hp ij.1 ij.2 g hg

theorem upper_plain (h : P.Bound N Ω) (hh : 0 ≤ H)
    (he : LinearIndependent P.R E) (hs : ∀ i, SeqHeight N H (E i)) :
    Upper N P (fun i => toComplexSeq F K (E i)) (supportCost K (Fintype.card I) H) := by
  intro c r hr i g hg
  let k : Unit → ℂ := fun _ => 1
  have hp : Rate N r (P.form E k (fun i _ => c i)) := by
    have h1 : (Germ.const (1 : ℂ) : SeqField F ℂ) = 1 := rfl
    simpa [UnitFrame.form, k, h1, pair, evaluate] using hr
  exact h E k _ hh he hs (fun _ => one_mem _) (linearIndependent_unique_iff.mpr one_ne_zero)
    r hp i () g hg

theorem upper_one (h : P.Bound N Ω) :
    Upper N P (fun _ : Unit => (1 : SeqField F ℂ)) 0 := by
  have he : LinearIndependent P.R (fun _ : Unit => (1 : SeqField F K)) :=
    linearIndependent_unique_iff.mpr one_ne_zero
  have hs (i : Unit) : SeqHeight N 0 (1 : SeqField F K) := by
    filter_upwards [seqOut_one (F := F) (K := K)] with n hn
    rw [hn, Pi.one_apply, show K.val (1 : K) = ((1 : K) : ℂ) from rfl,
      absLogHeight_coe, height_one, zero_mul]
  simpa [supportCost] using upper_plain h le_rfl he hs

omit [NumberField K] in
theorem regular_rates (hN : Tendsto N (F : Filter ℕ) atTop) (hw : UnitRates N P)
    (hu : Upper N P (fun _ : Unit => (1 : SeqField F ℂ)) 0)
    {d : SeqField F K} (hd : d ∈ P.R₀) (hn : d ≠ 0) :
    (∃ a, Rate N a (toComplexSeq F K d)) ∧ (∃ b, Rate N b (toComplexSeq F K d)⁻¹) := by
  obtain ⟨t, ht⟩ := Lift.exists_iff.mpr hd
  obtain ⟨a, ha⟩ := Agree.bound t
  refine ⟨⟨a, ht.rate hN hw ha⟩, ?_⟩
  have hne : t ≠ 0 := by
    rintro rfl
    exact hn (ht.injective Lift.zero)
  obtain ⟨r, hr⟩ : ∃ r, t.coeff r ≠ 0 := by
    by_contra! h
    exact hne (by ext r; simp [h])
  refine ⟨-r, Rate.inv_of_upper ?_⟩
  intro a ha
  by_contra! hlt
  have hp : Rate N a (pair (fun _ : Unit => (1 : SeqField F ℂ)) (fun _ => d)) := by
    simpa [pair] using ha
  exact hr (hu.lift (t := fun _ => t) (fun _ => ht) hp () r (by linarith))

omit [NumberField K] in
theorem Covered.approx {Y : Set (SeqField F K)} {x : SeqField F ℂ}
    {d : SeqField F K} (h : Covered N P Y x)
    (hd : Rate N H (toComplexSeq F K d))
    (hc : ∀ z ∈ Submodule.span P.R₀ Y, ∃ u : I → SeqField F K, (∀ i, u i ∈ P.R₀) ∧
      d * z = ∑ i, E i * u i) :
    Approx N P (fun i => toComplexSeq F K (E i)) (toComplexSeq F K d * x) := by
  intro a
  obtain ⟨z, hz, he⟩ := h (a-H)
  obtain ⟨u, hu, heq⟩ := hc z hz
  refine ⟨u, hu, ?_⟩
  rw [alpha_pair, ← heq, map_mul, ← mul_sub]
  simpa using hd.mul he

/-- For one row equal to one, all numerical cutoffs are detected by the
tagged support. This includes zero and finite sums with weight collisions. -/
theorem Fraction.rate_iff (hN : Tendsto N (F : Filter ℕ) atTop) (hw : UnitRates N P)
    (h : P.Bound N Ω) {x : SeqField F K} {t : HahnSeries ℝ (SeqField F K)}
    (hx : Fraction P x t) (a : ℝ) :
    Rate N a (toComplexSeq F K x) ↔ Agree a t 0 := by
  refine ⟨fun ha => ?_, hx.rate hN hw (upper_one h)⟩
  have he : Rate N a (pair (fun _ : Unit => (1 : SeqField F ℂ)) (fun _ => x)) := by
    simpa [pair] using ha
  simpa using (upper_one h).fraction hN hw (t := fun _ => t) (fun _ => hx) he ()

/-- Both inequalities of (3) with an arbitrary finite list of homogeneous
denominators. Only the number of rows, their height bound and the weight
of the distinguished place enter the losses. -/
theorem fraction_bounds (hN : Tendsto N (F : Filter ℕ) atTop) (hw : UnitRates N P)
    (h : P.Bound N Ω) (hh : 0 ≤ H)
    (he : LinearIndependent P.R E) (hs : ∀ i, SeqHeight N H (E i))
    (hk : ∀ j, κ j ∈ Ω) (hl : LinearIndependent K κ)
    {u : I × J → SeqField F K} {t : I × J → HahnSeries ℝ (SeqField F K)}
    (hu : ∀ ij, Fraction P (u ij) (t ij)) (a : ℝ) (ha : ∀ ij, Agree a (t ij) 0)
    (hne : ∃ ij, (t ij).coeff a ≠ 0) :
    let f := pair (fun ij : I × J =>
      toComplexSeq F K (E ij.1) * Germ.const (κ ij.2)) u
    Rate N (a - H / mainWeight K) f ∧
      ∀ r, Rate N r f → r ≤ a + supportCost K (Fintype.card I) H := by
  constructor
  · apply Rate.sum hN
    intro ij _
    have h₁ := (Support.height_rate (hs ij.1)).mul (Rate.const hN (κ ij.2))
    have h₂ := (hu ij).rate hN hw (upper_one h) (ha ij)
    convert h₁.mul h₂ using 1
    ring
  · intro r hr
    obtain ⟨ij, hne⟩ := hne
    by_contra! hn
    exact hne ((upper_prod h hh he hs hk hl).fraction hN hw hu hr ij a (by linarith))

end Champernowne.Transfer
