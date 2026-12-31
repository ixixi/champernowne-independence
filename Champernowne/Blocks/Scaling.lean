module

public import Champernowne.Support.Frame

/-!
# Simultaneous scaling without adjoining roots

The multipliers in all block denominators have degree one with respect to
logarithmic growth. We only need a linear map intertwining multiplication by
these multipliers. An integral grading on each coset therefore suffices.
-/

@[expose] public noncomputable section

namespace Champernowne.Poles

open Filter

/-- Give the elements of each class integer coordinates. The only required
translations are those with displacement one. -/
theorem integer_coordinates {Γ : Type} [AddCommGroup Γ]
    (R : Γ → Γ → ℤ → Prop) (hrefl : ∀ g, R g g 0)
    (huniq : ∀ {g h i j}, R g h i → R g h j → i = j) :
    ∃ φ : Γ → ℤ, ∀ z : Γ, (∀ g h i, R (z+g) h (i+1) ↔ R g h i) →
      ∀ g, φ (z+g) = φ g + 1 := by
  classical
  let s (g : Γ) : Set Γ := {h | ∃ i, R g h i}
  have hs (g) : (s g).Nonempty := ⟨g, 0, hrefl g⟩
  let rep (g : Γ) := Classical.choose (hs g)
  have hr (g) : ∃ i, R g (rep g) i := Classical.choose_spec (hs g)
  refine ⟨fun g => Classical.choose (hr g), fun z hz g => ?_⟩
  have he : s (z+g) = s g := by
    ext h
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i-1, (hz g h _).mp (by simpa using hi)⟩
    · rintro ⟨i, hi⟩
      exact ⟨i+1, (hz g h i).mpr hi⟩
  have her : rep (z+g) = rep g := by
    unfold rep
    congr 1
  refine huniq (Classical.choose_spec (hr (z+g))) ?_
  rw [her]
  exact (hz _ _ _).mpr (Classical.choose_spec _)

variable {K L Γ : Type} [Field K] [Field L] [Algebra K L] [AddCommGroup Γ]
variable (P : UnitFrame K L Γ) (φ : Γ → ℤ)

/-- Linear scaling of the unit span. Its extension away from the span is arbitrary. -/
theorem scaling_exists (Y : L) :
    ∃ T : L →ₗ[K] L, ∀ g, T (P.u g) = Y ^ φ g * P.u g := by
  let f := Finsupp.linearCombination K (fun g => Y ^ φ g * P.u g)
  obtain ⟨T, hT⟩ := (f.comp P.li.repr).exists_extend
  refine ⟨T, fun g => ?_⟩
  let x : Submodule.span K (Set.range P.u) := ⟨P.u g, Submodule.subset_span (Set.mem_range_self _)⟩
  change (T.comp (Submodule.span K (Set.range P.u)).subtype) x = _
  rw [hT, LinearMap.comp_apply, P.li.repr_eq_single g x rfl]
  exact (Finsupp.linearCombination_single _ _ _).trans (one_smul K _)

def scale (Y : L) : L →ₗ[K] L := (scaling_exists P φ Y).choose

theorem scale_unit (Y : L) (g : Γ) : scale P φ Y (P.u g) = Y ^ φ g * P.u g :=
  (scaling_exists P φ Y).choose_spec g

theorem scale_mul {Y : L} (hY : Y ≠ 0) (z : Γ) (hz : ∀ g, φ (z+g) = φ g + 1)
    {x : L} (hx : x ∈ P.R₀) :
    scale P φ Y (P.u z * x) = Y * P.u z * scale P φ Y x := by
  change x ∈ P.R₀.toSubmodule at hx
  rw [P.span_eq] at hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨g, rfl⟩ := h
    obtain ⟨c, _, hc⟩ := P.mul z g
    rw [hc, map_smul, scale_unit, scale_unit, hz, zpow_add₀ hY, zpow_one,
      ← mul_smul_comm, ← hc]
    ring
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
  | smul a x _ hx => rw [mul_smul_comm, map_smul, hx, map_smul, mul_smul_comm]

open Polynomial in
theorem scale_polynomial {x : L} (hx : x ∈ P.R₀) :
    ∃ (m : ℕ) (p : Polynomial L), p.eval 1 = x ∧
      ∀ Y : L, Y ≠ 0 → p.eval Y = Y^m * scale P φ Y x := by
  change x ∈ P.R₀.toSubmodule at hx
  rw [P.span_eq] at hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨g, rfl⟩ := h
    refine ⟨(-φ g).toNat, X^(φ g).toNat * C (P.u g), by simp, fun Y hY => ?_⟩
    rw [eval_mul, eval_pow, eval_X, eval_C, scale_unit, ← mul_assoc]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hY]
    congr 1
    omega
  | zero => exact ⟨0, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, p, hp, hp'⟩ := hx
    obtain ⟨b, q, hq, hq'⟩ := hy
    refine ⟨a+b, X^b * p + X^a * q, by simp [hp, hq], fun Y hY => ?_⟩
    simp only [eval_add, eval_mul, eval_pow, eval_X, hp' Y hY, hq' Y hY, map_add, pow_add]
    ring
  | smul a x _ hx =>
    obtain ⟨m, p, hp, hp'⟩ := hx
    refine ⟨m, C (algebraMap K L a) * p, by simp [hp, Algebra.smul_def], fun Y hY => ?_⟩
    rw [eval_mul, eval_C, hp' Y hY, map_smul, Algebra.smul_def, mul_left_comm]

theorem scale_ne_eventually (Y : ℕ → L) (hn : ∀ t, Y t ≠ 0)
    (hi : Function.Injective Y) {x : L} (hx : x ∈ P.R₀) (hne : x ≠ 0) :
    ∀ᶠ t in atTop, scale P φ (Y t) x ≠ 0 := by
  obtain ⟨m, p, hp, he⟩ := scale_polynomial P φ hx
  have hp' : p ≠ 0 := by
    intro h
    rw [h, Polynomial.eval_zero] at hp
    exact hne hp.symm
  obtain ⟨b, hb⟩ := ((Polynomial.finite_setOfPred_isRoot hp').preimage hi.injOn).bddAbove
  filter_upwards [eventually_gt_atTop b] with t ht
  intro h
  apply ht.not_ge
  apply hb
  change p.eval (Y t) = 0
  rw [he _ (hn _), h, mul_zero]

end Champernowne.Poles
