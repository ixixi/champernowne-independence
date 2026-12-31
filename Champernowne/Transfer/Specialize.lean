module

public import Champernowne.Transfer.Stable
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Specialization of the stable coefficients

A numerical identity up to negligible errors yields a separate formal
polynomial identity for each row and each left scalar. Formal algebraic
independence then implies negligible size of every original coefficient.
-/

@[expose] public noncomputable section

namespace Champernowne.Transfer

open Filter MvPolynomial

variable {F : Ultrafilter ℕ} {K : NumField} {Γ V I J : Type} [AddCommGroup Γ]
variable {N : ℕ → ℕ} {P : UnitFrame K (SeqField F K) Γ}
variable {s : V → HahnSeries ℝ (SeqField F K)} {x : V → SeqField F ℂ}

/-- Monomial evaluation in any commutative ring. -/
def mon {T : Type} [CommRing T] (x : V → T) (m : V →₀ ℕ) : T :=
  m.prod (fun v d => x v ^ d)

theorem Realizes.mon (hN : Tendsto N (F : Filter ℕ) atTop)
    (h : ∀ v, Realizes N P (x v) (s v)) (m : V →₀ ℕ) :
    Realizes N P (mon x m) (mon s m) :=
  Realizes.prod hN fun i _ => (h i).pow hN _

theorem coeff_vanish {T : Type} [CommRing T] {A : Subring T} {s : V → T}
    (hi : AlgebraicIndependent A s) (S : Finset (V →₀ ℕ)) (b : (V →₀ ℕ) → A)
    (h : ∑ m ∈ S, (b m : T) * mon s m = 0) :
    ∀ m ∈ S, b m = 0 := by
  classical
  have hp : (∑ m ∈ S, monomial m (b m)) = 0 := by
    apply hi.eq_zero_of_aeval_eq_zero
    rw [map_sum]
    simp_rw [aeval_monomial]
    exact h
  intro m hm
  have he := congrArg (fun p : MvPolynomial V A => p.coeff m) hp
  simpa [coeff_sum, coeff_monomial, hm] using he

variable [Fintype I] [Fintype J] {α : I → SeqField F ℂ} {k : J → ℂ}
variable {S : Finset (V →₀ ℕ)} {f : J → (V →₀ ℕ) → SeqField F ℂ}
variable {b C D : ℝ}

/-- Moving forms with a finite set of prescribed exponents. -/
def value (S : Finset (V →₀ ℕ)) (k : J → ℂ) (f : J → (V →₀ ℕ) → SeqField F ℂ)
    (x : V → SeqField F ℂ) : SeqField F ℂ :=
  ∑ j, ∑ m ∈ S, (Germ.const (k j) * f j m) * mon x m

theorem specialize_stable (hN : Tendsto N (F : Filter ℕ) atTop)
    (hw : UnitRates N P) (hα : ∀ i, Rate N b (α i))
    (h0 : Upper N P (fun _ : Unit => (1 : SeqField F ℂ)) 0)
    (hκ : Upper N P (fun ij : I × J => α ij.1 * Germ.const (k ij.2)) D)
    (hi : AlgebraicIndependent (regular P.R₀.toSubring) s)
    (hs : ∀ v, Realizes N P (x v) (s v))
    (B : J → (V →₀ ℕ) → I → regular P.R₀.toSubring)
    (hB : ∀ j m, m ∈ S → Expansion N P α (f j m) (fun i => B j m i))
    (hz : Negligible N (value S k f x)) :
    ∀ j m, m ∈ S → Negligible N (f j m) := by
  classical
  let W := fun j m (ij : I × J) =>
    (if ij.2 = j then (B j m ij.1 : HahnSeries ℝ (SeqField F K)) else 0) * mon s m
  have he : Expansion N P (fun ij : I × J => α ij.1 * Germ.const (k ij.2))
      (value S k f x) (∑ j, ∑ m ∈ S, W j m) :=
    Expansion.sum hN fun j _ => Expansion.sum hN fun m hm =>
      ((hB j m hm).column hN k j).mul hN (Realizes.mon hN hs m)
  have heq := he.eq_zero_of_negligible hN hw hκ hz
  intro j m hm
  apply (hB j m hm).negligible_of_eq_zero hN hw h0 hα
  funext i
  have heij := congrFun heq (i, j)
  have hzj : ∑ n ∈ S, (B j n i : HahnSeries ℝ (SeqField F K)) * mon s n = 0 := by
    simp only [Finset.sum_apply, W, Pi.zero_apply] at heij
    rw [Finset.sum_eq_single j] at heij
    · simpa using heij
    · intro a _ ha
      simp [Ne.symm ha]
    · simp
  have hzero := coeff_vanish hi S (fun n => B j n i) hzj m hm
  simp [hzero]

/-- Transfer theorem at a fixed list of rows, with no lower bound on the
weights of the approximations assumed in advance. -/
theorem specialize (hN : Tendsto N (F : Filter ℕ) atTop)
    (hw : UnitRates N P) (hα : ∀ i, Rate N b (α i))
    (h0 : Upper N P (fun _ : Unit => (1 : SeqField F ℂ)) 0)
    (hu : Upper N P α C)
    (hκ : Upper N P (fun ij : I × J => α ij.1 * Germ.const (k ij.2)) D)
    (hi : AlgebraicIndependent (regular P.R₀.toSubring) s)
    (hs : ∀ v, Realizes N P (x v) (s v))
    (ha : ∀ j m, m ∈ S → Approx N P α (f j m))
    (hz : Negligible N (value S k f x)) :
    ∀ j m, m ∈ S → Negligible N (f j m) := by
  classical
  have hb (j : J) (m : V →₀ ℕ) :
      ∃ B : I → regular P.R₀.toSubring, m ∈ S → Expansion N P α (f j m) (fun i => B i) := by
    by_cases hm : m ∈ S
    · obtain ⟨B, hB⟩ := (ha j m hm).stable hN hw hu hα
      exact ⟨B, fun _ => hB⟩
    · exact ⟨0, fun h => (hm h).elim⟩
  choose B hB using hb
  exact specialize_stable hN hw hα h0 hκ hi hs B hB hz

end Champernowne.Transfer
