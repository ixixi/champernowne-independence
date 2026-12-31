module

public import Champernowne.Blocks.Detection

/-!
# Algebraic independence of the formal tails
-/

@[expose] public noncomputable section
namespace Champernowne.Blocks

open Filter Poles
open Support (frame)

variable {F : Ultrafilter ℕ} {M : ℕ → ℕ} (K : NumField) [NumberField K]
variable (hM : Tendsto M (F : Filter ℕ) atTop)
variable {ι : Base → Type} (σ : (b : Base) → ι b → Mask) (hs : FullRank σ)
variable {I : Type} [Fintype I]
local notation "L" => SeqField F K

omit [NumberField K] in
private theorem pole_sum {V : Subring L} {p u : L} (hp : p ∈ V) (hu : u ≠ 0)
    (hu' : u⁻¹ ∈ V) (r : ℕ) (x c : I → L)
    (h : ∀ j, Congr V p (p^(r+1)*x j) (c j))
    (hn : ∀ y ∈ V, (∑ j, c j) ≠ p * y) :
    (∑ j, u * x j) ∉ V := by
  intro he
  have hx : ∑ j, x j ∈ V := by
    rw [← Finset.mul_sum] at he
    simpa only [inv_mul_cancel_left₀ hu] using V.mul_mem hu' he
  obtain ⟨z,hz,hz'⟩ := Congr.sum Finset.univ h
  rw [← Finset.mul_sum, pow_succ'] at hz'
  exact hn _ (V.sub_mem (V.mul_mem (V.pow_mem hp r) hx) hz) (by rw [mul_sub, ← mul_assoc, hz']; ring)

include hs in
theorem nonregular (e : I ↪ Label ι) (b : Base) (D : LocalRings K hM b)
    (r : ℕ) (d : I → L) (i : I) (hi : (e i).fst = b ∧ blockDegree (e i) = r)
    (hd : d i ≠ 0) (hd' : ∀ j, d j ∈ fixedRing K hM)
    (hmax : ∀ j, d j ≠ 0 → (e j).fst = b → blockDegree (e j) ≤ r) :
    ∃ᶠ t in atTop, (∑ j, U F K M b t * selected K σ F M b t (e j) * d j) ∉ D.V t := by
  let : CharZero L := germCharZero K F
  obtain ⟨v,hv,h⟩ := leading_pairing σ hM hs e b r d i hi hd
  have hv' : v ∈ fixedRing K hM := by
    obtain ⟨t,ht⟩ := h.exists
    rw [← ht]
    exact (fixedRing K hM).sum_mem fun j _ =>
      (fixedRing K hM).mul_mem (leading_mem σ _ _ _ _ _ _ _) (hd' _)
  have he : ∀ᶠ t in atTop, ∀ j, d j ∈ D.V t :=
    eventually_all.mpr (fun j => D.eventual _ (hd' j))
  refine (h.and_eventually (he.and (D.avoid _ hv' hv))).mono ?_
  rintro t ⟨ht, ht', ha⟩
  let x := fun j => selected K σ F M b t (e j) * d j
  let c := fun j => leading F M σ b r t (e j) * d j
  have hcong (j) : Congr (D.V t) (parameter K F M b t)
      (parameter K F M b t ^ (r+1) * x j) (c j) := by
    by_cases hj : d j = 0
    · exact ⟨0, zero_mem _, by simp [x, c, hj]⟩
    have hu := (selected_principal K hM σ b D r t (e j) (hmax j hj)).mul (ht' j)
    simpa only [x, c, mul_left_comm (d j), mul_comm (d j)] using hu
  have hu := U_unit K hM b t
  have hne : ∀ y ∈ D.V t, (∑ j, c j) ≠ parameter K F M b t * y := by
    unfold c
    rw [ht]
    exact ha
  simpa only [x, mul_assoc] using pole_sum K (parameter_mem K hM b D t) hu.1
    (D.regular t _ hu.2) r x c hcong hne

variable (A : Subring (HahnSeries ℝ (SeqField F K)))
variable (hA : ∀ x : HahnSeries ℝ (SeqField F K), x ∈ A → ∀ z, x.coeff z ∈ (frame K hM).R₀)

include hs hA in
theorem detects_series (e : I ↪ Label ι) :
    Detects A (fixedRing K hM) (fun j => series K hM σ (e j)) := by
  classical
  intro J hJ
  obtain ⟨k,hk,hb⟩ := J.exists_max_image (fun j => (e j).fst) hJ
  let b := (e k).fst
  let H := J.filter (fun j => (e j).fst = b)
  have hh : H.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk,rfl⟩⟩
  obtain ⟨i,hi,hr⟩ := H.exists_max_image (fun j => blockDegree (e j)) hh
  obtain ⟨hij,hib⟩ := Finset.mem_filter.mp hi
  obtain ⟨D⟩ := localRings_nonempty K hM b
  let E (t : ℕ) (j : I) := if j ∈ J then
    U F K M b t * selected K σ F M b t (e j) else 0
  refine ⟨i, hij, wt hM b, E, D.V, wt_tendsto hM b,
    fun a ha t z => D.regular _ _ (hA a ha z), ?_, ?_, ?_⟩
  · intro j hj
    simpa only [E, ite_eq_left hj] using regular_other_terms K hM σ b D (e j) (hb j hj)
  · intro j hj t
    exact ite_eq_right hj
  · intro d hd hdi hd'
    have hm (j) (hn : d j ≠ 0) (he : (e j).fst = b) : blockDegree (e j) ≤ blockDegree (e i) :=
      hr j (Finset.mem_filter.mpr ⟨Classical.byContradiction fun hj => hn (hd' _ hj), he⟩)
    have h := nonregular K hM σ hs e b D _ d i ⟨hib,rfl⟩ hdi hd hm
    refine h.mono fun t ht => ?_
    have he (j) : E t j * d j = U F K M b t * selected K σ F M b t (e j) * d j := by
      by_cases hj : j ∈ J
      · simp [E,hj]
      · simp [E,hj,hd' j hj]
    simpa only [he] using ht

include hs hA in
/-- Full window rank suffices for algebraic independence over every ring of
series with coefficients in the unit algebra, even with negative weights. -/
theorem series_independent (e : I ↪ Label ι) :
    AlgebraicIndependent A (fun j => series K hM σ (e j)) := by
  let : CharZero L := germCharZero K F
  exact independent A (fixedRing K hM) _ (fun x hx z => fixed_mem K hM (hA x hx z))
    (fun j => series_mem K hM σ (e j)) (detects_series K hM σ hs A hA e)

end Champernowne.Blocks
