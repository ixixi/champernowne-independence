module

public import Champernowne.Values.Taylor

/-! # Finite Mahler values with singular intermediate iterates -/

@[expose] public noncomputable section

namespace Champernowne.Mahler.System

open OrbitProof Polynomial Filter Topology Finset NumberField

variable {I : Type} [Fintype I] (A : System I) (U : I → ℂ → ℂ) {q : ℕ}

theorem regular_germ {a : ℂ} (hf : ∀ i, AnalyticAt ℂ (U i) a)
    (hg : ∀ i, AnalyticAt ℂ (U i) (a ^ q))
    (he : ∀ᶠ z in 𝓝[≠] a, A.Law U q z) :
    ∀ᶠ z in 𝓝 a, A.Law U q z := by
  apply eventually_all.mpr
  intro i
  exact germ_of_punctured ((analytic_poly A.den a).mul (hf i))
    (analytic_sum (u := fun j => (fun z => aeval z (A.num i j)) * (fun z => U j (z^q)))
      fun j => (analytic_poly _ _).mul (analytic_pow _ (hg j))) (he.mono fun _ h => h i)

theorem regular_jets (b : k) (hq : 2 ≤ q) (hb : ‖(b : ℂ)‖ < 1) (hb0 : (b : ℂ) ≠ 0)
    (h0 : ∀ i, AnalyticAt ℂ (U i) 0)
    (hc : ∀ᶠ s : Finset k in atTop, ∀ i n, iteratedDeriv n (U i) 0 ∈ fieldOf s)
    (hf : ∀ t : ℕ, ∀ i, AnalyticAt ℂ (U i) ((b : ℂ) ^ (q ^ t)))
    (h : ∀ t : ℕ, ∀ᶠ z in 𝓝 ((b : ℂ) ^ (q ^ t)), A.Law U q z)
    (hd : ∀ t : ℕ, aeval ((b : ℂ) ^ (q ^ t)) A.den ≠ 0)
    (i : I) (r : ℕ) : Represented id (iteratedDeriv r (U i) b) := by
  induction r generalizing I with
  | zero =>
    simpa using A.represented_regular U b hq hb hb0 h0 hc
      (fun t => (h t).self_of_nhds) hd i
  | succ n ih =>
    rw [iteratedDeriv_succ']
    apply ih (A.prolong q) (jet U) _ _ _ _ _ (Sum.inr i)
    · rintro (l|l)
      · exact h0 l
      · exact (h0 l).deriv
    · filter_upwards [hc] with s hs
      rintro (l|l) j
      · exact hs _ _
      · simpa only [jet, Sum.elim_inr, iteratedDeriv_succ'] using hs l (j+1)
    · intro t
      rintro (l|l)
      · exact hf t l
      · exact (hf t l).deriv
    · intro t
      apply A.prolong_germ U (hf t) _ (h t)
      rw [← pow_mul, ← pow_succ]
      exact hf _
    · intro t
      simp only [prolong, map_pow]
      exact pow_ne_zero _ (hd t)

/-- Only the component being evaluated needs to be regular at the argument.
No nonsingularity is required along the finite initial part of its orbit. -/
theorem represented (a : k) (hq : 2 ≤ q) (ha : ‖(a : ℂ)‖ < 1) (ha0 : (a : ℂ) ≠ 0)
    (h0 : ∀ i, AnalyticAt ℂ (U i) 0)
    (hc : ∀ᶠ s : Finset k in atTop, ∀ i n, iteratedDeriv n (U i) 0 ∈ fieldOf s)
    (he : ∀ z : ℂ, ‖z‖ < 1 → ∀ᶠ w in 𝓝[≠] z, A.Law U q w)
    (i : I) (hf : AnalyticAt ℂ (U i) a) : Represented id (U i a) := by
  have hp : 0 < q := by omega
  have ht : Tendsto (fun n : ℕ => (a : ℂ) ^ (q^n)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha).comp
        (tendsto_pow_atTop_atTop_of_one_lt hq), Eventually.of_forall fun _ => pow_ne_zero _ ha0⟩
  have ht' : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ j, AnalyticAt ℂ (U j) z :=
    (eventually_all.mpr fun j => (h0 j).eventually_analyticAt).filter_mono nhdsWithin_le_nhds
  obtain ⟨L, hL⟩ := eventually_atTop.mp (ht.eventually (ht'.and (A.avoid_zeros 0)))
  let b : k := a ^ (q^L)
  have eb : (b : ℂ) = (a : ℂ) ^ (q^L) := k.coe_pow a _
  have hb : ‖(b : ℂ)‖ < 1 := by
    rw [eb, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) ha (pow_ne_zero _ hp.ne')
  have hb0 : (b : ℂ) ≠ 0 := eb.symm ▸ pow_ne_zero _ ha0
  have hv (t : ℕ) : (∀ j, AnalyticAt ℂ (U j) ((b : ℂ) ^ (q ^ t))) ∧
      aeval ((b : ℂ) ^ (q ^ t)) A.den ≠ 0 := by
    rw [eb, ← pow_mul, ← pow_add]
    exact hL _ (by omega)
  have h (t : ℕ) : ∀ᶠ z in 𝓝 ((b : ℂ) ^ (q ^ t)), A.Law U q z := by
    refine A.regular_germ U (hv t).1 ?_ (he _ ?_)
    · rw [← pow_mul, ← pow_succ]
      exact (hv _).1
    · rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hb (pow_ne_zero _ hp.ne')
  have hj := A.regular_jets U b hq hb hb0 h0 hc (fun t => (hv t).1) h (fun t => (hv t).2)
  let T := A.iterate hp L
  let S := (Algebra.adjoin k {x : ℂ | Represented id x}).toSubring
  have hS {x : ℂ} (hx : x ∈ k) : x ∈ S :=
    (Algebra.adjoin k {x : ℂ | Represented id x}).algebraMap_mem (⟨x, hx⟩ : k)
  have hrep {x : ℂ} (hx : Represented id x) : x ∈ S := Algebra.subset_adjoin hx
  obtain ⟨r, hr, hr'⟩ := poly_order T.ne (a : ℂ)
  have hs : ∀ j, AnalyticAt ℂ (U j) ((a : ℂ) ^ (q^L)) := by
    simpa only [pow_zero, pow_one, eb] using (hv 0).1
  let W (j : I) := (fun z : ℂ => aeval z (T.num i j)) * (fun z => U j (z^(q^L)))
  have hw (j : I) : AnalyticAt ℂ (W j) a :=
    (analytic_poly _ _).mul (analytic_pow _ (hs j))
  have heq : (fun z : ℂ => aeval z T.den) * U i =ᶠ[𝓝 (a : ℂ)] fun z => ∑ j, W j z :=
    germ_of_punctured ((analytic_poly _ _).mul hf) (analytic_sum hw)
      ((A.iterate_germ U hp L he ha).mono fun _ hz => hz i)
  have hd (n : ℕ) : aeval (a : ℂ) (derivative^[n] T.den) ∈ k :=
    poly_jet_mem (S := k.toSubfield.toSubring) (fun j => (T.den.coeff j).property) a.property n
  apply represented_adjoin strictMono_id
  change U i a ∈ S
  suffices iteratedDeriv 0 (U i) a ∈ S by simpa only [iteratedDeriv_zero] using this
  refine recover S hf r 0 hr' (fun j => hS (hd j)) ?_ (by simp) ?_
  · simp only [add_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact ⟨hr, hS (k.inv_mem (hd _))⟩
  rw [heq.iteratedDeriv_eq, iteratedDeriv_fun_sum (f := W) (fun j _ => (hw j).contDiffAt)]
  apply S.sum_mem
  intro j _
  refine jet_term_mem (S := S) (P := T.num i j) (fun n => hS ((T.num i j).coeff n).property)
    (hS a.property) (pow_pos hp L) (hs j) _ (fun n _ _ => ?_)
  rw [← eb]
  exact hrep (hj _ _)

end Champernowne.Mahler.System
