module

public import Champernowne.Support.Theorem

/-! # Two-sided exponential bounds in the original coefficient notation

The upper bound on the rate is expressed as a strict lower bound on
the norm. In particular the finite sum is nonzero on a set in the filter.
-/

@[expose] public noncomputable section
namespace Champernowne.Support

open Filter NumberField OrbitProof Real Finset
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {F : Ultrafilter ℕ} {N : ℕ → ℕ} {K : NumField} [NumberField K]
variable {Γ I : Type} [AddCommGroup Γ] [Fintype I]
variable {Ω : CoeffField}

theorem eventually_gt_exp {f : SeqField F ℂ} {t : ℝ} (h : ¬Rate N t f) :
    ∀ᶠ n in (F : Filter ℕ), exp (-t * N n) < ‖seqOut f n‖ := by
  by_contra he
  have hu : ∀ᶠ n in (F : Filter ℕ), ‖seqOut f n‖ ≤ exp (-t * N n) := by
    simpa only [not_lt, Ultrafilter.frequently_iff_eventually] using not_eventually.mp he
  apply h
  simpa only [seqOut_eq] using (Rate.of_bound (F := F) hu)

theorem lower_rate (P : UnitFrame K (SeqField F K) Γ) (hN : Tendsto N (F : Filter ℕ) atTop)
    (hw : ∀ g, Rate N (P.w g) (toComplexSeq F K (P.u g)))
    {E : I → SeqField F K} {H : ℝ} (hE : ∀ i, SeqHeight N H (E i))
    {b : I → Γ → ℂ} {s : Finset Γ} {a : ℝ} (ha : ∀ i g, g ∈ s → b i g ≠ 0 → a ≤ P.w g) :
    Rate N (a - H / mainWeight K) (formSum P E s b) := by
  apply Rate.sum hN
  intro i _
  apply Rate.sum hN
  intro g hg
  by_cases hb : b i g = 0
  · rw [hb, show (Germ.const (0 : ℂ) : SeqField F ℂ) = 0 from rfl, zero_mul]
    exact Rate.zero
  rw [map_mul]
  exact ((Rate.const hN (b i g)).mul ((height_rate (hE i)).mul (hw g))).mono
    (by linarith [ha i g hg hb])

/-- Both sides of (3) with the least weight among all nonzero coefficients. -/
theorem two_sided (hN : Tendsto N (F : Filter ℕ) atTop) (hΩ : ST₀ Ω)
    {E : I → SeqField F K} {H : ℝ} (hi : LinearIndependent (frame K hN).R E)
    (hE : ∀ i, SeqHeight N H (E i)) {b : I → Degrees F K N → ℂ} (hb : ∀ i g, b i g ∈ Ω)
    {s : Finset (Degrees F K N)} (hne : ∃ i, ∃ g ∈ s, b i g ≠ 0) :
    ∃ g ∈ s, (∃ i, b i g ≠ 0) ∧
      (∀ i h, h ∈ s → b i h ≠ 0 → (frame K hN).w g ≤ (frame K hN).w h) ∧
      Rate N ((frame K hN).w g - H / mainWeight K) (formSum (frame K hN) E s b) ∧
      ∀ t > (frame K hN).w g + supportCost K (Fintype.card I) H,
        ∀ᶠ n in (F : Filter ℕ), exp (-t * N n) < ‖seqOut (formSum (frame K hN) E s b) n‖ := by
  let P := frame K hN
  let u := s.filter (fun g => ∃ i, b i g ≠ 0)
  have hu : u.Nonempty := by
    obtain ⟨i,g,hg,he⟩ := hne
    exact ⟨g,mem_filter.mpr ⟨hg,i,he⟩⟩
  obtain ⟨g,hg,hmin⟩ := exists_min_image u P.w hu
  obtain ⟨hs,i,he⟩ := mem_filter.mp hg
  have ha (j : I) (h : Degrees F K N) (hh : h ∈ s) (hj : b j h ≠ 0) : P.w g ≤ P.w h :=
    hmin h (mem_filter.mpr ⟨hh,j,hj⟩)
  refine ⟨g,hs,⟨i,he⟩,ha,lower_rate P hN (frame_rate hN) hE ha, ?_⟩
  have hH : 0 ≤ H := by
    obtain ⟨n,hn,hp⟩ :=
      ((seqHeight_iff.mp (hE i)).and (hN.eventually (eventually_gt_atTop 0))).exists
    exact nonneg_of_mul_nonneg_left ((height_nonneg _).trans hn) (Nat.cast_pos.mpr hp)
  intro t ht
  apply eventually_gt_exp
  intro hr
  exact ht.not_ge (rate_bound P hN hΩ (fun _ => valU_marked _) (fun _ => valU_height _)
    (frame_rate hN) hH hi hE hb hr hs he)

end Champernowne.Support
