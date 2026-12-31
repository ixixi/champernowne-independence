module

public import Champernowne.Values.Jets

/-! # Finiteness of the coefficient field of a scalar Mahler function -/

@[expose] public noncomputable section

namespace Champernowne.Mahler

open OrbitProof Polynomial Filter Topology Finset

def fieldOf (s : Finset k) : NumField :=
  IntermediateField.adjoin ℚ (Subtype.val '' (↑s : Set k))

instance (s : Finset k) : NumberField (fieldOf s) := by
  have := ((s.finite_toSet).image (Subtype.val : k → ℂ)).to_subtype
  have : FiniteDimensional ℚ (fieldOf s) :=
    IntermediateField.finiteDimensional_adjoin (by
      rintro _ ⟨x, _, rfl⟩
      exact (mem_algebraicClosure_iff.mp x.property).isIntegral)
  exact {}

theorem eventually_mem {a : ℂ} (ha : a ∈ k) :
    ∀ᶠ s : Finset k in atTop, a ∈ fieldOf s := by
  classical
  filter_upwards [eventually_ge_atTop ({⟨a, ha⟩} : Finset k)] with s hs
  exact IntermediateField.subset_adjoin ℚ _ ⟨⟨a, ha⟩, hs (mem_singleton_self _), rfl⟩

theorem eventually_poly (P : k[X]) :
    ∀ᶠ s : Finset k in atTop, ∀ n, (P.coeff n : ℂ) ∈ fieldOf s := by
  classical
  have h : ∀ᶠ s : Finset k in atTop, ∀ n ∈ P.support, (P.coeff n : ℂ) ∈ fieldOf s :=
    (eventually_all_finset _).mpr fun n _ => eventually_mem (P.coeff n).property
  filter_upwards [h] with s hs n
  by_cases hn : n ∈ P.support
  · exact hs _ hn
  · simp [not_not.mp (mt mem_support_iff.mpr hn)]

theorem poly_mem {S : Subring ℂ} {P : k[X]} (hP : ∀ n, (P.coeff n : ℂ) ∈ S)
    {z : ℂ} (hz : z ∈ S) : aeval z P ∈ S := by
  rw [aeval_eq_sum_range]
  exact S.sum_mem (fun i _ => S.mul_mem (hP i) (S.pow_mem hz i))

theorem poly_jet_mem {S : Subring ℂ} {P : k[X]} (hP : ∀ n, (P.coeff n : ℂ) ∈ S)
    {z : ℂ} (hz : z ∈ S) (r : ℕ) : aeval z (derivative^[r] P) ∈ S := by
  refine poly_mem (fun i => ?_) hz
  rw [coeff_iterate_derivative, nsmul_eq_mul]
  change (((i+r).descFactorial r : k) : ℂ) * (P.coeff (i+r) : ℂ) ∈ S
  rw [show (((i+r).descFactorial r : k) : ℂ) = ((i+r).descFactorial r : ℂ) from
    map_natCast (algebraMap k ℂ) _]
  exact S.mul_mem (natCast_mem _ _) (hP _)

theorem jet_term_mem {S : Subring ℂ} {P : k[X]} (hP : ∀ n, (P.coeff n : ℂ) ∈ S)
    {a : ℂ} (ha : a ∈ S) {p : ℕ} (hp : 0 < p)
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f (a ^ p)) (n : ℕ)
    (hl : ∀ i : ℕ, i ≤ n → (a = 0 → p * i ≤ n) → iteratedDeriv i f (a ^ p) ∈ S) :
    iteratedDeriv n ((fun z => aeval z P) * (fun z => f (z ^ p))) a ∈ S := by
  rw [iteratedDeriv_mul (analytic_poly P a).contDiffAt (analytic_pow p hf).contDiffAt]
  apply S.sum_mem
  intro i _
  rw [jet_poly]
  exact S.mul_mem (S.mul_mem (natCast_mem _ _) (poly_jet_mem hP ha i))
    (jet_comp_pow S ha hp hf _ fun j hj hj' =>
      hl j (by omega) (fun h => (hj' h).trans (Nat.sub_le _ _)))

variable {f : ℂ → ℂ} {q t : ℕ} {D : k[X]} {P : Fin t → k[X]}

/-- A derivative of order n on the right can involve only coefficients
of index at most n / q. After accounting for the vanishing of D at zero,
this gives a strict induction beyond a fixed initial segment. -/
theorem common_field (h0 : AnalyticAt ℂ f 0)
    (ha : ∀ i, iteratedDeriv i f 0 ∈ k) (hq : 2 ≤ q)
    (hD : D ≠ 0) (he : MahlerEquation q Fin.val D P f) :
    ∀ᶠ s : Finset k in atTop, ∀ n, iteratedDeriv n f 0 ∈ fieldOf s := by
  classical
  obtain ⟨r, hr, hr'⟩ := poly_order hD 0
  let p (i : Fin t) := q ^ (i.val + 1)
  have hp (i : Fin t) : 2 ≤ p i := hq.trans (Nat.le_self_pow (by omega) q)
  have hz (i : Fin t) : (0 : ℂ) ^ p i = 0 := zero_pow (by have := hp i; omega)
  have hf (i : Fin t) : AnalyticAt ℂ f ((0 : ℂ) ^ p i) := by rw [hz]; exact h0
  let u (i : Fin t) := (fun z : ℂ => aeval z (P i)) * (fun z => f (z ^ p i))
  have hu (i : Fin t) : AnalyticAt ℂ (u i) 0 :=
    (analytic_poly _ _).mul (analytic_pow _ (hf i))
  have heq : (fun z : ℂ => aeval z D) * f =ᶠ[𝓝 0] fun z => ∑ i, u i z :=
    germ_of_punctured ((analytic_poly _ _).mul h0) (analytic_sum hu) (he 0 (by simp))
  have ht : ∀ᶠ s : Finset k in atTop, ∀ i ∈ range (r+1), iteratedDeriv i f 0 ∈ fieldOf s :=
    (eventually_all_finset _).mpr fun i _ => eventually_mem (ha i)
  have hP : ∀ᶠ s : Finset k in atTop, ∀ i n, ((P i).coeff n : ℂ) ∈ fieldOf s :=
    eventually_all.mpr fun i => eventually_poly (P i)
  filter_upwards [ht, hP, eventually_poly D] with s hs hP' hD' n
  let K := fieldOf s
  let S := K.toSubfield.toSubring
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ r
    · exact hs _ (mem_range.mpr (by omega))
    have hd (i : ℕ) : aeval (0 : ℂ) (derivative^[i] D) ∈ K :=
      poly_jet_mem (S := S) hD' S.zero_mem i
    refine recover S h0 r n hr' hd ⟨mul_ne_zero ?_ hr,
      K.inv_mem (K.mul_mem (K.natCast_mem _) (hd _))⟩ ih ?_
    · exact_mod_cast (Nat.choose_pos (show r ≤ r+n by omega)).ne'
    rw [heq.iteratedDeriv_eq, iteratedDeriv_fun_sum (f := u) (fun i _ => (hu i).contDiffAt)]
    apply S.sum_mem
    intro i _
    refine jet_term_mem (S := S) (hP' i) S.zero_mem (by have := hp i; omega) (hf i) _
      (fun j _ hj => ?_)
    rw [hz]
    have hj' := (Nat.mul_le_mul_right j (hp i)).trans (hj rfl)
    rw [two_mul] at hj'
    exact ih _ (by omega)

end Champernowne.Mahler
