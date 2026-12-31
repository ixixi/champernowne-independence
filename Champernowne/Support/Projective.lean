module

public import Champernowne.Support.Realize

/-! # Fixed-dimensional projective estimates

All inequalities in this file are for a single fixed system. A numerical
zero of any of the forms is excluded by the projective estimate itself.
-/

@[expose] public noncomputable section
namespace Champernowne.Support

open Filter NumberField OrbitProof Real Finset
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.CurvePeriods
open scoped Classical Topology

variable {F : Ultrafilter ℕ} {N : ℕ → ℕ} {K : NumField} [NumberField K]
variable {J I : Type} [Fintype J] [Fintype I]

section Height
variable {L : Type} [Field L] [NumberField L]

theorem proj_le (x : J → L) : projHt x ≤ ∑ i, height (x i) := by
  rw [projHt_eq_height, ← projectiveHeight_eq (Set.finite_range x)]
  exact (projectiveHeight_le_affineHeight _).trans (affineHeight_le_sum _)

/-- The contribution outside S costs the heights of one copy of each initial factor. -/
theorem outside_cost (S : Marks L) (x : J → L) (e : I → L)
    (hx : x ≠ 0) (h : ∀ v ∉ S, ∀ j, ∃ i, v.abv (x j) = v.abv (e i)) :
    projHt x ≤ (∑ v : S, v.val.weight * log (supNormAt v.val x)) + ∑ i, height (e i) := by
  let a : Option I → L := fun j => Option.elim j 1 e
  have h1 (v : Place L) : 1 ≤ supNormAt v a := by simpa [a] using le_supNormAt v a none
  have ha : projHt a ≤ ∑ i, height (e i) := by
    rw [projHt_eq_height, ← projectiveHeight_eq (Set.finite_range a)]
    exact affineHeight_le_sum e
  let f (v : Place L) := v.weight * log (supNormAt v x)
  let g (v : Place L) := v.weight * log (supNormAt v a)
  have hf : Function.HasFiniteSupport f :=
    (hasFiniteSupport_log_supNormAt x).mul_right Place.weight
  have hg : Function.HasFiniteSupport g :=
    (hasFiniteSupport_log_supNormAt a).mul_right Place.weight
  have h' : ∀ v ∉ S, (f-g) v ≤ 0 := by
    intro v hv
    apply sub_nonpos.mpr
    refine mul_le_mul_of_nonneg_left (log_le_log (supNormAt_pos _ hx) ?_) v.weight_pos.le
    refine v.abvMax_le (zero_le_one.trans (h1 v)) ?_
    intro j
    obtain ⟨i, hi⟩ := h v hv j
    rw [hi]
    exact le_supNormAt v a (some i)
  have hb := S.finsum_le_sum (hf.sub hg) h'
  simp only [Pi.sub_apply] at hb
  rw [finsum_sub_distrib hf hg] at hb
  have hc : projHt x - projHt a ≤ ∑ v : S, f v.val := by
    apply hb.trans
    exact sum_le_sum fun v _ => sub_le_self _ (mul_nonneg v.val.weight_pos.le
      (log_nonneg (h1 v.val)))
  exact (sub_le_iff_le_add.mp hc).trans (add_le_add_right ha _)

theorem projHt_eventual {z : J → SeqField F L} {B : J → ℝ}
    (h : ∀ j, ∀ᶠ n in (F : Filter ℕ), height (seqOut (z j) n) ≤ B j * N n) :
    ∀ᶠ n in (F : Filter ℕ), projHt (fun j => seqOut (z j) n) ≤ (∑ j, B j) * N n := by
  filter_upwards [eventually_all.mpr h] with n hn
  rw [sum_mul]
  exact (proj_le _).trans (sum_le_sum fun j _ => hn j)

end Height

variable [DecidableEq J]

def systemValues (S : Marks K) (A : Matrix J J ℂ) :=
  localValues S (mainEmbedding K) (mainSystem K A)

theorem normalized_single (S : Marks K) [Unique J] {A : Matrix J J ℂ}
    (ha : LinearIndependent ℂ A.row) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : J → K, x ≠ 0 → normalizedProduct (systemValues S A) x = c := by
  let B := mainSystem K A
  have hb (v : InfinitePlace K) : LinearIndependent ℂ (B v).row := by
    unfold B mainSystem
    split
    · exact ha
    · exact Matrix.linearIndependent_rows_of_isUnit isUnit_one
  let a : S → ℝ := S.elim (fun v => ‖B v default default‖) (fun _ => 1)
  have hpos (v : S) : 0 < a v := by
    rcases v with ⟨w|p, _⟩
    · refine norm_pos_iff.mpr (show B w default default ≠ 0 from ?_)
      intro h
      refine (hb w).ne_zero default ?_
      funext i
      rw [Subsingleton.elim i default]
      exact h
    · exact one_pos
  refine ⟨∏ v : S, a v ^ v.val.weight, prod_pos fun v _ => Real.rpow_pos_of_pos (hpos v) _, ?_⟩
  intro x hx
  simp only [normalizedProduct, Fintype.prod_unique]
  refine prod_congr rfl fun v _ => ?_
  have he : systemValues S A v x default = a v * v.val.abv (x default) := by
    rcases v with ⟨w|p, _⟩
    · change ‖(B w).mulVec _ default‖ = ‖B w default default‖ * w.val (x default)
      rw [Matrix.mulVec_apply, dotProduct, Fintype.sum_unique, Matrix.row_apply, norm_mul,
        mainEmbedding_norm]
    · exact (one_mul _).symm
  have he' : supNormAt v.val x = v.val.abv (x default) := by
    simp [supNormAt]
  rw [he, ← he', mul_div_cancel_right₀ _ (supNormAt_pos _ hx).ne']

theorem projective_lower {Ω : CoeffField} (hΩ : ST₀ Ω) (hN : Tendsto N (F : Filter ℕ) atTop)
    [Nonempty J] (S : Marks K) {A : Matrix J J ℂ} (ha : LinearIndependent ℂ A.row)
    (hA : ∀ i j, A i j ∈ Ω) {x : ℕ → J → K} (hi : Escapes K x (F : Filter ℕ))
    {C : ℝ} (hC : 0 ≤ C) (hh : ∀ᶠ n in (F : Filter ℕ), projHt (x n) ≤ C * N n)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in (F : Filter ℕ), exp (-(Fintype.card J : ℝ) * projHt (x n) - δ * N n)
      ≤ normalizedProduct (systemValues S A) (x n) := by
  by_cases hd : 2 ≤ Fintype.card J
  · obtain ⟨U, hu, hc⟩ := hΩ K S J hd A ha hA (δ/(1+C)) (by positivity)
    filter_upwards [hi.avoids U hu, hi.eventually_ne, hh] with n hn hne hb
    by_contra! h
    have h' : δ/(1+C) * projHt (x n) ≤ δ * N n := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hb hδ.le, Nat.cast_nonneg (N n) (α := ℝ)]
    obtain ⟨W, hw, hw'⟩ := hc (x n) hne
      (h.trans_le (exp_le_exp.mpr (by linarith)))
    exact hn W hw hw'
  have hp : 0 < Fintype.card J := Fintype.card_pos
  obtain ⟨_⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp (show Fintype.card J = 1 by omega)
  obtain ⟨c, hc, he⟩ := normalized_single S ha
  have ht : Tendsto (fun n => (N n:ℝ)) (F : Filter ℕ) atTop := tendsto_natCast_atTop_atTop.comp hN
  filter_upwards [hi.eventually_ne, (ht.const_mul_atTop hδ).eventually
    (eventually_ge_atTop (-log c))] with n hn hm
  rw [he _ hn, ← exp_log hc, exp_le_exp]
  nlinarith [projHt_nonneg (x n), (Nat.cast_nonneg (Fintype.card J) : (0:ℝ) ≤ _)]

end Champernowne.Support
