module

public import Champernowne.Transfer.Cover
public import Champernowne.Transfer.Specialize
public import Champernowne.Core.Sequential

/-!
# Non-cancellation for a tuple with independent formal expansions

The lower bound is used only once, to contradict negligible size of all
finitely many coefficients.  The choice of a non-small coefficient is
allowed to vary at every scale.
-/

@[expose] public noncomputable section

namespace Champernowne.Transfer

open Filter Support OrbitProof

variable {F : Ultrafilter ℕ} {K : NumField} [NumberField K]
    {N : ℕ → ℕ} {m : ℕ} {Ω : CoeffField} {V J : Type} [Fintype J]
    {S : Finset (V →₀ ℕ)} {b : J → (V →₀ ℕ) → ℕ → ℂ} {κ : J → ℂ}

theorem li_numfield (K : NumField) [NumberField K] (h : LinearIndependent k κ) :
    LinearIndependent K κ := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro c hc i
  let ck : J → k := fun j => ⟨(c j : ℂ), le_algebraicClosure ℚ ℂ K (c j).property⟩
  have hi := h ck hc i
  exact Subtype.ext (congrArg (fun x : k => (x : ℂ)) hi)

omit [NumberField K] in
theorem not_small (hF : (F : Filter ℕ) ≤ atTop) (hN : Tendsto N (F : Filter ℕ) atTop)
    (h : ∃ D : ℝ, ∀ᶠ n in atTop, HasSize S (fun j μ => b j μ n) D (N n)) :
    ¬ ∀ j μ, μ ∈ S → Negligible N (b j μ : SeqField F ℂ) := by
  obtain ⟨D, hD⟩ := h
  intro hn
  have he : ∀ᶠ n in (F : Filter ℕ), ∃ p : J × S,
      Real.exp (-D * N n) ≤ ‖b p.1 p.2 n‖ := by
    filter_upwards [hD.filter_mono hF] with n hh
    obtain ⟨j, μ, hμ, hle⟩ := hh
    exact ⟨(j, ⟨μ, hμ⟩), hle⟩
  obtain ⟨⟨j, μ⟩, hh⟩ := Ultrafilter.eventually_exists_iff.mp he
  have hs := Rate.coe_iff.mp (hn j μ μ.property (D + 2)) (D+1) (by linarith)
  obtain ⟨n, hl, hu, hp⟩ := (hh.and (hs.and (hN.eventually (eventually_gt_atTop 0)))).exists
  have hlt := mul_lt_mul_of_pos_right (show -(D+1) < -D by linarith)
    (show (0 : ℝ) < N n by exact_mod_cast hp)
  exact (Real.exp_lt_exp.mpr hlt).not_ge (hl.trans hu)

omit [NumberField K] in
theorem value_germ (x : V → ℕ → ℂ) :
    value S κ (fun j μ => (b j μ : SeqField F ℂ)) (fun v => (x v : SeqField F ℂ)) =
      ((fun n => PolySum S κ (fun j μ => b j μ n) (fun v => x v n)) : SeqField F ℂ) := by
  let R : (ℕ → ℂ) →+* SeqField F ℂ := Germ.coeRingHom (F : Filter ℕ)
  let c : J → ℕ → ℂ := fun j _ => κ j
  let f : ℕ → ℂ := ∑ j, ∑ μ ∈ S, (c j * b j μ) * mon x μ
  have hf : f = fun n => PolySum S κ (fun j μ => b j μ n) (fun v => x v n) := by
    funext n
    simp [PolySum, MvPolynomial.eval_monomial, mon, Finsupp.prod, Finset.prod_apply,
      Finset.sum_apply, f, c, Finset.mul_sum, mul_assoc]
  rw [← hf]
  change _ = R f
  simp only [f, mon, Finsupp.prod, map_sum, map_mul, map_prod, map_pow]
  rfl

omit [NumberField K] in
theorem value_scale (f : J → (V →₀ ℕ) → SeqField F ℂ) (x : V → SeqField F ℂ)
    (d : SeqField F ℂ) :
    value S κ (fun j u => d * f j u) x = d * value S κ f x := by
  simp [value, Finset.mul_sum, mul_assoc, mul_left_comm]

variable (hN : Tendsto N (F : Filter ℕ) atTop)

/-- From the support estimate and formal independence to the disappearance
of all translated coefficients of a purported counterexample. -/
theorem coefficients_negligible (hF : (F : Filter ℕ) ≤ atTop) (hm : 0 < m)
    (hp : (frame K hN).Bound N Ω)
    (hk : ∀ j, κ j ∈ Ω) (hl : LinearIndependent k κ)
    (hb : ∀ j μ, μ ∈ S → VarRep N K m (b j μ))
    {s : V → HahnSeries ℝ (SeqField F K)} {x : V → SeqField F ℂ}
    (hi : AlgebraicIndependent (regular (frame K hN).R₀.toSubring) s)
    (hs : ∀ v, Realizes N (frame K hN) (x v) (s v))
    (hz : Negligible N (value S κ (fun j μ => (b j μ : SeqField F ℂ)) x)) :
    ∀ j μ, μ ∈ S → Negligible N (b j μ : SeqField F ℂ) := by
  obtain ⟨Y, hY, hh, hc⟩ := simultaneous_cover hN hF hm hb
  obtain ⟨I, _, E, d, he, hli, hd, hn, hcoord⟩ := basis_denominator (frame K hN) Y hY
  obtain ⟨H, hH, hht⟩ := simultaneous_height E fun i => hh _ (he i)
  have hw : UnitRates N (frame K hN) := frame_rate hN
  have h0 := upper_one hp
  obtain ⟨⟨a, ha⟩, ⟨q, hq⟩⟩ := regular_rates hN hw h0 hd hn
  have hα := fun i => height_rate (hht i)
  have hu := upper_plain hp hH hli hht
  have hκ := upper_prod hp hH hli hht hk (li_numfield K hl)
  let f := fun j μ => (b j μ : SeqField F ℂ)
  let D := toComplexSeq F K d
  have hz' : Negligible N (value S κ (fun j μ => D * f j μ) x) := by
    rw [value_scale]
    exact hz.mul_left ha
  have ht := specialize hN hw hα h0 hu hκ hi hs
    (fun j μ hμ => (hc j μ hμ).approx ha hcoord) hz'
  intro j μ hμ
  have hd' : toComplexSeq F K d ≠ 0 := (map_ne_zero _).mpr hn
  simpa only [← mul_assoc, inv_mul_cancel₀ hd', one_mul] using (ht j μ hμ).mul_left hq

theorem not_rapid (hF : (F : Filter ℕ) ≤ atTop) (hm : 0 < m)
    (hp : (frame K hN).Bound N Ω)
    (hk : ∀ j, κ j ∈ Ω) (hl : LinearIndependent k κ)
    (hb : ∀ j μ, μ ∈ S → VarRep N K m (b j μ))
    (hsize : ∃ D : ℝ, ∀ᶠ n in atTop, HasSize S (fun j μ => b j μ n) D (N n))
    {s : V → HahnSeries ℝ (SeqField F K)} {x : V → ℕ → ℂ}
    (hi : AlgebraicIndependent (regular (frame K hN).R₀.toSubring) s)
    (hs : ∀ v, Realizes N (frame K hN) (x v : SeqField F ℂ) (s v)) :
    ¬ Rapid N (fun n => PolySum S κ (fun j μ => b j μ n) (fun v => x v n)) := by
  intro hz
  apply not_small hF hN hsize
  apply coefficients_negligible hN hF hm hp hk hl hb hi hs
  rw [value_germ]
  exact Negligible.of_rapid hF hz

end Champernowne.Transfer
