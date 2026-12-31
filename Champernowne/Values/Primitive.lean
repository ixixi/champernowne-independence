module

public import Champernowne.Main.Merge

/-! # Primitive relations for a transcendental element of an algebraic extension -/

@[expose] public noncomputable section

namespace Champernowne.Descent

open OrbitProof Polynomial Finset
open scoped IntermediateField.algebraAdjoinAdjoin

variable {I V : Type} {E : CoeffField} {x : ℂ} {z : I → ℂ}

/-- A polynomial relation in finitely many of the independent parameters.
The coefficients are polynomials in the extra element. -/
def Relation (E : CoeffField) (z : V → ℂ) (x : ℂ)
    (S : Finset (V →₀ ℕ)) (p : (V →₀ ℕ) → E[X]) : Prop :=
  (∃ μ ∈ S, p μ ≠ 0) ∧ ∑ μ ∈ S, aeval x (p μ) * powers z μ = 0

theorem relation_exists (ht : Transcendental E x)
    (hx : IsAlgebraic (IntermediateField.adjoin E (Set.range z)) x) :
    ∃ (V : Type) (_ : Fintype V) (e : V ↪ I)
      (S : Finset (V →₀ ℕ)) (p : (V →₀ ℕ) → E[X]), Relation E (z ∘ e) x S p := by
  classical
  let u (_ : Unit) := x
  have hn : ¬ AlgebraicIndependent (Algebra.adjoin E {x}) z := by
    intro h
    have hu : AlgebraicIndependent E u := algebraicIndependent_unique_type_iff.mpr ht
    have hs : Set.range u = {x} := Set.range_const
    have h : AlgebraicIndependent (Algebra.adjoin E (Set.range u)) z := by rw [hs]; exact h
    have hf := independent_flip (AlgebraicIndependent.sumElim_iff.mpr ⟨hu, h⟩)
    have hi := (AlgebraicIndependent.sumElim_iff.mp hf).2
    have hi' : AlgebraicIndependent (IntermediateField.adjoin E (Set.range z)) u :=
      IntermediateField.algebraicIndependent_adjoin_iff.mpr hi
    exact (algebraicIndependent_unique_type_iff.mp hi') hx
  rw [algebraicIndependent_iff] at hn
  push Not at hn
  obtain ⟨P, hp, hP⟩ := hn
  let e : P.vars ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨Q, hQ⟩ := P.exists_rename_eq_of_vars_subset_range e e.injective
    (fun i hi => ⟨⟨i, hi⟩, rfl⟩)
  have hq : MvPolynomial.aeval (z ∘ e) Q = 0 := by
    rw [← MvPolynomial.aeval_rename, hQ, hp]
  have hq' : Q ≠ 0 := fun h => hP (by rw [← hQ, h, map_zero])
  have coeff (μ) : ∃ f : E[X], aeval x f = (Q.coeff μ : ℂ) := by
    have h (y : ℂ) (hy : y ∈ Algebra.adjoin E {x}) : ∃ f : E[X], aeval x f = y := by
      rwa [Algebra.adjoin_singleton_eq_range_aeval] at hy
    exact h _ (Q.coeff μ).property
  choose p h using coeff
  refine ⟨P.vars, inferInstance, e, Q.support, p, ?_, ?_⟩
  · obtain ⟨μ,hμ⟩ := MvPolynomial.support_nonempty.mpr hq'
    refine ⟨μ,hμ,fun he => MvPolynomial.mem_support_iff.mp hμ ?_⟩
    exact Subtype.ext (by rw [← h, he, map_zero]; rfl)
  · simp_rw [h]
    exact (Champernowne.eval_sum Q (algebraMap (Algebra.adjoin E {x}) ℂ) _ _
      (by exact le_rfl)).symm.trans hq

variable {S : Finset (V →₀ ℕ)} {w : V → ℂ} {p : (V →₀ ℕ) → E[X]}

/-- Minimal degree removes a common root even over the complex numbers. -/
theorem primitive (ht : Transcendental E x) (hp : Relation E w x S p) :
    ∃ (g : (V →₀ ℕ) → E[X]) (m : ℕ), Relation E w x S g ∧
      (∀ μ ∈ S, (g μ).natDegree ≤ m) ∧ (∃ μ ∈ S, (g μ).coeff m ≠ 0) ∧
      ∀ a : ℂ, ∃ μ ∈ S, aeval a (g μ) ≠ 0 := by
  classical
  let Q (n : ℕ) := ∃ g, Relation E w x S g ∧ ∀ μ ∈ S, (g μ).natDegree ≤ n
  have he : ∃ n, Q n := ⟨S.sup (fun μ => (p μ).natDegree), p, hp,
    fun _ h => le_sup (f := fun μ => (p μ).natDegree) h⟩
  let m := Nat.find he
  obtain ⟨g,hg,hd⟩ := Nat.find_spec he
  obtain ⟨μ,hμ,hm⟩ := hg.1
  refine ⟨g, m, hg, hd, ?_, ?_⟩
  · by_contra! h
    have hlt (ν) (hν : ν ∈ S) (hn : g ν ≠ 0) : (g ν).natDegree < m := by
      apply lt_of_le_of_ne (hd _ hν)
      intro hh
      have := h _ hν
      change (g ν).natDegree = m at hh
      rw [← hh, coeff_natDegree] at this
      exact leadingCoeff_ne_zero.mpr hn this
    have hpos := hlt _ hμ hm
    refine Nat.find_min he (m := m-1) (by change m-1 < m; omega) ⟨g,hg,?_⟩
    intro ν hν
    by_cases hn : g ν = 0
    · simp [hn]
    · have := hlt _ hν hn; omega
  intro a
  by_contra! h
  have ha : IsAlgebraic E a := ⟨g μ, hm, h μ hμ⟩
  let D := minpoly E a
  have hn : D ≠ 0 := minpoly.ne_zero ha.isIntegral
  have hn' : 0 < D.natDegree := minpoly.natDegree_pos ha.isIntegral
  choose l hl using fun ν => show ∃ q, ν ∈ S → g ν = D*q from by
    by_cases hν : ν ∈ S
    · obtain ⟨q,hq⟩ := minpoly.dvd E a (h ν hν)
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0,fun hv => (hν hv).elim⟩
  have hne : l μ ≠ 0 := by intro hh; exact hm (by rw [hl _ hμ, hh, mul_zero])
  have hlt (ν) (hν : ν ∈ S) (hnv : l ν ≠ 0) : (l ν).natDegree < m := by
    have hle : (g ν).natDegree ≤ m := hd _ hν
    rw [hl _ hν, natDegree_mul hn hnv] at hle
    omega
  have hpos := hlt _ hμ hne
  refine Nat.find_min he (m := m-1) (by change m-1 < m; omega)
    ⟨l, ⟨⟨μ,hμ,hne⟩, ?_⟩, ?_⟩
  · apply mul_left_cancel₀ (show aeval x D ≠ 0 from fun hz => ht ⟨D, hn, hz⟩)
    rw [mul_zero, mul_sum, ← hg.2]
    refine sum_congr rfl fun ν hν => ?_
    rw [hl _ hν, map_mul, mul_assoc]
  · intro ν hν
    by_cases hv : l ν = 0
    · simp [hv]
    · have := hlt _ hν hv; omega

end Champernowne.Descent
