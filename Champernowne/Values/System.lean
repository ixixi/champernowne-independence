module

public import Champernowne.Values.Coefficients

/-! # Polynomial systems, cleared iteration and passage to derivatives -/

@[expose] public noncomputable section

namespace Champernowne.Mahler

open OrbitProof Polynomial Filter Topology Finset

variable {I : Type} [Fintype I] {q : ℕ} {a : ℂ}

structure System (I : Type) where
  den : k[X]
  num : I → I → k[X]
  ne : den ≠ 0

namespace System

variable (A : System I) (U : I → ℂ → ℂ)

def Law (q : ℕ) (z : ℂ) : Prop :=
  ∀ i, aeval z A.den * U i z = ∑ j, aeval z (A.num i j) * U j (z^q)

theorem avoid_finite {s : Set ℂ} (h : s.Finite) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, w ∉ s := by
  apply eventually_nhdsWithin_iff.mpr
  have ht : z ∈ (s \ {z})ᶜ := by simp
  filter_upwards [h.sdiff.isClosed.isOpen_compl.eventually_mem ht] with w hw hn hs
  exact hw ⟨hs, hn⟩

omit [Fintype I] in
theorem avoid_zeros (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, aeval w A.den ≠ 0 := by
  have h := avoid_finite (finite_setOfPred_isRoot (Polynomial.map_ne_zero
    (f := algebraMap k ℂ) A.ne)) z
  simpa only [Set.mem_ofPred_eq, IsRoot.def, aeval_def, eval₂_eq_eval_map] using h

theorem pow_tendsto (z : ℂ) (hq : 0 < q) :
    Tendsto (fun w : ℂ => w ^ q) (𝓝[≠] z) (𝓝[≠] (z ^ q)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_id.pow q).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  have h := avoid_finite (finite_setOfPred_isRoot (X_pow_sub_C_ne_zero hq (z^q))) z
  simpa [IsRoot.def, sub_eq_zero] using h

def iterate (hq : 0 < q) : ℕ → System I
  | 0 => by
    classical
    exact ⟨1, fun i j => if i = j then 1 else 0, one_ne_zero⟩
  | n+1 =>
    let T := iterate hq n
    ⟨A.den * expand k q T.den, fun i j => ∑ l, A.num i l * expand k q (T.num l j),
      mul_ne_zero A.ne ((expand_ne_zero hq).mpr T.ne)⟩

theorem iterate_zero (hq : 0 < q) (z : ℂ) : (A.iterate hq 0).Law U (q^0) z := by
  classical
  intro i
  simp [iterate, apply_ite (aeval z), ite_mul]

theorem iterate_succ (hq : 0 < q) (n : ℕ) {z : ℂ}
    (h : A.Law U q z) (g : (A.iterate hq n).Law U (q^n) (z^q)) :
    (A.iterate hq (n+1)).Law U (q^(n+1)) z := by
  intro i
  let T := A.iterate hq n
  change aeval z (A.den * expand k q T.den) * U i z = ∑ j,
    aeval z (∑ l, A.num i l * expand k q (T.num l j)) * U j (z ^ (q ^ (n+1)))
  simp only [expand_eq_comp_X_pow, map_mul, aeval_comp, map_pow, aeval_X, map_sum,
    pow_succ' q n, pow_mul, sum_mul]
  rw [mul_right_comm, h, sum_mul, sum_comm (s := univ) (t := univ)]
  apply sum_congr rfl
  intro j _
  rw [mul_assoc, mul_comm (U j _), g j, mul_sum]
  simp [mul_assoc, T]

theorem iterate_germ (hq : 0 < q) (n : ℕ)
    (h : ∀ a : ℂ, ‖a‖ < 1 → ∀ᶠ z in 𝓝[≠] a, A.Law U q z)
    (ha : ‖a‖ < 1) : ∀ᶠ z in 𝓝[≠] a, (A.iterate hq n).Law U (q^n) z := by
  induction n generalizing a with
  | zero => exact Eventually.of_forall (A.iterate_zero U hq)
  | succ n ih =>
    have hq' : ‖a^q‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ha hq.ne'
    filter_upwards [h a ha, (pow_tendsto a hq).eventually (ih hq')] with z hz hz'
    exact A.iterate_succ U hq n hz hz'

theorem iterate_point (hq : 0 < q) (n : ℕ)
    (h : ∀ t : ℕ, A.Law U q (a ^ (q ^ t)))
    (hd : ∀ t : ℕ, aeval (a ^ (q ^ t)) A.den ≠ 0) :
    (A.iterate hq n).Law U (q^n) a ∧ aeval a (A.iterate hq n).den ≠ 0 := by
  induction n generalizing a with
  | zero => exact ⟨A.iterate_zero U hq a, by simp [iterate]⟩
  | succ n ih =>
    have hs (t : ℕ) : (a ^ q) ^ (q ^ t) = a ^ (q ^ (t+1)) := by rw [pow_succ', pow_mul]
    have H := ih (a := a^q) (by intro t; rw [hs]; exact h _) (by intro t; rw [hs]; exact hd _)
    refine ⟨A.iterate_succ U hq n (by simpa using h 0) H.1, ?_⟩
    change aeval a (A.den * expand k q (A.iterate hq n).den) ≠ 0
    rw [map_mul, expand_eq_comp_X_pow, aeval_comp, map_pow, aeval_X]
    exact mul_ne_zero (by simpa using hd 0) H.2

def jet : I ⊕ I → ℂ → ℂ := Sum.elim U (fun i => deriv (U i))

def prolong (q : ℕ) : System (I ⊕ I) :=
  ⟨A.den ^ 2, Sum.elim
    (fun i => Sum.elim (fun j => A.den * A.num i j) (fun _ => 0))
    (fun i => Sum.elim
      (fun j => A.den * derivative (A.num i j) - derivative A.den * A.num i j)
      (fun j => A.den * A.num i j * ((q : k[X]) * X ^ (q-1)))),
    pow_ne_zero _ A.ne⟩

theorem prolong_point (hf : ∀ i, AnalyticAt ℂ (U i) a)
    (hg : ∀ i, AnalyticAt ℂ (U i) (a ^ q))
    (he : ∀ᶠ z in 𝓝 a, A.Law U q z) : (A.prolong q).Law (jet U) q a := by
  rintro (i|i)
  · simpa [prolong, jet, Fintype.sum_sum_type, sq, mul_assoc, mul_sum]
      using congrArg (fun x => aeval a A.den * x) (he.self_of_nhds i)
  have hei : (fun z : ℂ => aeval z A.den * U i z) =ᶠ[𝓝 a]
      fun z => ∑ j, aeval z (A.num i j) * U j (z ^ q) := he.mono fun _ h => h i
  have hl := (A.den.hasDerivAt_aeval a).mul (hf i).differentiableAt.hasDerivAt
  have hr := HasDerivAt.fun_sum (u := univ) (fun j _ =>
    ((A.num i j).hasDerivAt_aeval a).mul
      ((hg j).differentiableAt.hasDerivAt.comp (h := fun z : ℂ => z ^ q) a (hasDerivAt_pow q a)))
  have hd := hl.unique (hr.congr_of_eventuallyEq hei)
  have H := he.self_of_nhds i
  simp only [Function.comp_apply] at hd
  simp only [prolong, jet, Fintype.sum_sum_type, Sum.elim_inr, Sum.elim_inl, map_mul,
    map_sub, map_pow, map_natCast, aeval_X]
  calc
    _ = aeval a A.den * (aeval a (derivative A.den) * U i a +
        aeval a A.den * deriv (U i) a) - aeval a (derivative A.den) * (aeval a A.den * U i a) := by ring
    _ = _ := by
      rw [hd, H, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      ring

theorem prolong_germ (hf : ∀ i, AnalyticAt ℂ (U i) a)
    (hg : ∀ i, AnalyticAt ℂ (U i) (a ^ q))
    (he : ∀ᶠ z in 𝓝 a, A.Law U q z) :
    ∀ᶠ z in 𝓝 a, (A.prolong q).Law (jet U) q z := by
  have ht : Tendsto (fun z : ℂ => z ^ q) (𝓝 a) (𝓝 (a ^ q)) := continuousAt_id.pow _
  filter_upwards [he.eventually_nhds,
    eventually_all.mpr (fun i => (hf i).eventually_analyticAt),
    ht.eventually (eventually_all.mpr (fun i => (hg i).eventually_analyticAt))] with z he' hu hv
  exact A.prolong_point U hu hv he'

end System
end Champernowne.Mahler
