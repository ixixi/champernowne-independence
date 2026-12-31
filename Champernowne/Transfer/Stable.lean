module

public import Champernowne.Transfer.Expansion

/-!
# Stabilization of the coefficients at all cutoffs

The rows are fixed before any precision is requested.  The upper estimate
for differences gives agreement below each cutoff.  The limiting coefficients
are regular since they occur already at finite stages.
-/

@[expose] public noncomputable section

namespace Champernowne.Transfer

open Filter HahnSeries

variable {F : Ultrafilter ℕ} {K : NumField} {Γ I J : Type} [AddCommGroup Γ]
variable {N : ℕ → ℕ} {P : UnitFrame K (SeqField F K) Γ}
variable [Fintype I] {α : I → SeqField F ℂ} {x : SeqField F ℂ} {b C : ℝ}

def Approx (N : ℕ → ℕ) (P : UnitFrame K (SeqField F K) Γ)
    (α : I → SeqField F ℂ) (x : SeqField F ℂ) : Prop :=
  ∀ a, ∃ u : I → SeqField F K, (∀ i, u i ∈ P.R₀) ∧ Rate N a (x - pair α u)

/-- Comparison of two precision levels, including coincident degree weights. -/
theorem stable_difference (hN : Tendsto N (F : Filter ℕ) atTop) (hu : Upper N P α C)
    {u v : I → SeqField F K} {s t : I → HahnSeries ℝ (SeqField F K)}
    (hs : ∀ i, Lift P (u i) (s i)) (ht : ∀ i, Lift P (v i) (t i))
    (hx : Rate N b (x - pair α u)) (hy : Rate N b (x - pair α v)) :
    ∀ i, Agree (b-C) (s i) (t i) := by
  have hp : Rate N b (pair α (u-v)) := by
    rw [pair_sub]
    simpa using hy.sub hN hx
  intro i
  apply Agree.sub_zero_iff.mp
  exact hu.lift (t := s-t) (fun j => (hs j).sub (ht j)) hp i

/-- Existence of the regular vector of stable coefficients in (9). -/
theorem Approx.stable (hN : Tendsto N (F : Filter ℕ) atTop) (hw : UnitRates N P)
    (hu : Upper N P α C) (hα : ∀ i, Rate N b (α i)) (h : Approx N P α x) :
    ∃ B : I → regular P.R₀.toSubring, Expansion N P α x (fun i => B i) := by
  choose u hm he using h
  choose t ht using fun a i => Lift.exists_iff.mpr (hm a i)
  have hb : ∃ r, Rate N r x := by
    obtain ⟨a, ha⟩ := uniform_bound (p := fun i r => Agree r (t 0 i) 0)
      (fun i => Agree.bound _) (fun _ _ _ h hle => h.mono hle)
    have hr := pair_rate hN hw hα (ht 0) ha
    refine ⟨min 0 (b + a), ?_⟩
    simpa using ((he 0).mono (min_le_left 0 (b+a))).add hN (hr.mono (min_le_right ..))
  have hc (i : I) (a d : ℝ) : Agree (min a d) (t (a+C) i) (t (d+C) i) := by
    have hh := stable_difference hN hu (ht (a+C)) (ht (d+C))
      ((he _).mono (add_le_add_left (min_le_left a d) C))
      ((he _).mono (add_le_add_left (min_le_right a d) C)) i
    simpa using hh
  choose B hB using fun i => stabilize (fun a => t (a+C) i) (hc i)
  have hmem (i : I) : B i ∈ regular P.R₀.toSubring := by
    apply mem_regular.mpr
    intro r
    rw [hB i (r+1) r (by linarith)]
    exact mem_regular.mp (ht _ _).regular _
  refine ⟨fun i => ⟨B i, hmem i⟩, hb, fun a => ?_⟩
  let p := max a (a-C)
  exact ⟨u (p+C), t (p+C), fun i => (ht _ i).fraction, (he _).mono
    (sub_le_iff_le_add.mp (le_max_right _ _)), fun i => (hB i p).mono (le_max_left _ _)⟩

/-- Insert one coefficient in the column belonging to its left scalar.
No independence of the values themselves is needed at this stage. -/
theorem Expansion.column [Fintype J] [DecidableEq J]
    (hN : Tendsto N (F : Filter ℕ) atTop) (k : J → ℂ) (j : J)
    {B : I → HahnSeries ℝ (SeqField F K)} (h : Expansion N P α x B) :
    Expansion N P (fun ij : I × J => α ij.1 * Germ.const (k ij.2))
      (Germ.const (k j) * x) (fun ij => if ij.2 = j then B ij.1 else 0) := by
  obtain ⟨b, hb⟩ := h.1
  refine ⟨⟨0+b, (Rate.const hN (k j)).mul hb⟩, ?_⟩
  intro a
  obtain ⟨u, t, hf, hr, ht⟩ := h.2 a
  refine ⟨fun ij => if ij.2 = j then u ij.1 else 0,
    fun ij => if ij.2 = j then t ij.1 else 0, ?_, ?_, ?_⟩
  · intro ij
    dsimp only
    split
    · exact hf _
    · exact Fraction.zero
  · have hp :
        pair (fun ij : I × J => α ij.1 * Germ.const (k ij.2))
          (fun ij => if ij.2 = j then u ij.1 else 0) =
        Germ.const (k j) * pair α u := by
      simp [pair, Fintype.sum_prod_type, apply_ite, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hp, ← mul_sub]
    simpa using (Rate.const hN (k j)).mul hr
  · intro ij
    dsimp only
    split
    · exact ht _
    · exact Agree.refl _ _

end Champernowne.Transfer
