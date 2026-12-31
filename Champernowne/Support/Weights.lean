module

public import Champernowne.Support.Degree

/-! # Exponential weights in the distinguished embedding -/

@[expose] public noncomputable section
namespace Champernowne.Support

open Filter NumberField OrbitProof Real Finset
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.CurvePeriods
open scoped Classical Topology

variable {F : Ultrafilter ℕ} {N : ℕ → ℕ} {K : NumField} [NumberField K]

theorem place_log_le_height {L : Type} [Field L] [NumberField L] (v : Place L) (x : L) :
    v.weight * log (v.abv x) ≤ height x := by
  by_cases hx : x = 0
  · simp [hx]
  let a : Fin 2 → L := ![x, 1]
  have h1 (w : Place L) : 1 ≤ supNormAt w a := by simpa [a] using le_supNormAt w a 1
  have hh : height x = projHt a := by
    rw [height_eq, Height.logHeight₁_eq_logHeight, projHt_eq_height]
  have hp (w : Place L) : 0 ≤ w.weight * log (supNormAt w a) :=
    mul_nonneg w.weight_pos.le (log_nonneg (h1 w))
  rw [hh]
  apply (mul_le_mul_of_nonneg_left (log_le_log (v.abv.pos hx)
    (show v.abv x ≤ supNormAt v a from le_supNormAt v a 0)) v.weight_pos.le).trans
  let f := fun w : Place L => w.weight * log (supNormAt w a)
  have hs : Function.HasFiniteSupport f :=
    (hasFiniteSupport_log_supNormAt a).mul_right Place.weight
  let s := insert v hs.toFinset
  change f v ≤ ∑ᶠ w, f w
  rw [finsum_eq_sum_of_support_subset f (s := s) (fun _ h => mem_insert_of_mem (hs.mem_toFinset.mpr h))]
  exact single_le_sum (fun w _ => hp w) (mem_insert_self _ _)

theorem main_log_le_height (x : K) :
    |log ‖(x:ℂ)‖| ≤ height x / mainWeight K := by
  rw [le_div_iff₀' mainWeight_pos]
  have h₁ : mainWeight K * log ‖(x : ℂ)‖ ≤ height x :=
    place_log_le_height (Place.inf (mainPlace K)) x
  have h₂ : mainWeight K * log ‖((x⁻¹ : K) : ℂ)‖ ≤ height x⁻¹ :=
    place_log_le_height (Place.inf (mainPlace K)) x⁻¹
  rw [IntermediateField.coe_inv, norm_inv, log_inv, height_inv] at h₂
  rcases le_total 0 (log ‖(x : ℂ)‖) with h|h
  · rwa [abs_of_nonneg h]
  · rwa [abs_of_nonpos h]

def WLimit (N : ℕ → ℕ) (x : SeqField F K) (a : ℝ) : Prop :=
  Tendsto (fun n => -log ‖K.val (seqOut x n)‖ / N n) (F : Filter ℕ) (𝓝 a)

theorem WLimit.exists {x : SeqField F K} {H : ℝ} (hx : SeqHeight N H x)
    (hN : Tendsto N (F : Filter ℕ) atTop) : ∃ a, WLimit N x a := by
  let f := fun n => -log ‖K.val (seqOut x n)‖ / N n
  let C := H / mainWeight K
  have hb : Set.Icc (-C) C ∈ F.map f := by
    change ∀ᶠ n in (F : Filter ℕ), f n ∈ Set.Icc (-C) C
    filter_upwards [seqHeight_iff.mp hx, hN.eventually (eventually_gt_atTop 0)] with n hn hn'
    have hp : 0 < (N n:ℝ) := Nat.cast_pos.mpr hn'
    rw [Set.mem_Icc, ← abs_le, show f n = _ from rfl, abs_div, abs_neg,
      abs_of_pos hp, div_le_iff₀ hp]
    apply (main_log_le_height (seqOut x n)).trans
    unfold C
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hn mainWeight_pos.le
  obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds' (F.map f) hb
  rw [Ultrafilter.coe_map] at ha
  exact ⟨a, ha⟩

omit [NumberField K] in
theorem WLimit.mul {x y : SeqField F K} {a b : ℝ}
    (hx : WLimit N x a) (hy : WLimit N y b) (hx' : x ≠ 0) (hy' : y ≠ 0) :
    WLimit N (x*y) (a+b) := by
  unfold WLimit at *
  apply (hx.add hy).congr'
  filter_upwards [seqOut_mul x y, seqOut_ne hx', seqOut_ne hy'] with n he hn hm
  simp only [he, Pi.mul_apply, map_mul, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr ((map_ne_zero_iff K.val K.val.injective).mpr hn))
      (norm_ne_zero_iff.mpr ((map_ne_zero_iff K.val K.val.injective).mpr hm)), neg_add, add_div]

omit [NumberField K] in
theorem WLimit.const (hN : Tendsto N (F : Filter ℕ) atTop) (c : K) :
    WLimit N (algebraMap K (SeqField F K) c) 0 := by
  have h : Tendsto (fun n => -log ‖K.val c‖ / N n) (F : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN)
  apply h.congr'
  filter_upwards [seqOut_const (F := F) c] with n hn
  change _ = -log ‖K.val (seqOut (Germ.const c : SeqField F K) n)‖ / N n
  rw [hn]

omit [NumberField K] in
theorem WLimit.rate {x : SeqField F K} {a : ℝ}
    (hx : WLimit N x a) (hx' : x ≠ 0) (hN : Tendsto N (F : Filter ℕ) atTop) :
    Rate N a (toComplexSeq F K x) := by
  intro t ht
  filter_upwards [hx.eventually (lt_mem_nhds ht), seqOut_ne hx', seqOut_toComplexSeq x,
    hN.eventually (eventually_gt_atTop 0)] with n hn hx he hn'
  rw [he, ← Real.log_le_iff_le_exp (norm_pos_iff.mpr ((map_ne_zero_iff K.val K.val.injective).mpr hx))]
  have h := (lt_div_iff₀ (Nat.cast_pos.mpr hn' : (0:ℝ) < N n)).mp hn
  linarith

variable (hN : Tendsto N (F : Filter ℕ) atTop)

include hN in
theorem exists_weight (g : Degrees F K N) : ∃ a, WLimit N (valU (liftUnit g)) a :=
  WLimit.exists (valU_height (liftUnit g)).choose_spec hN

def weightMap (hN : Tendsto N (F : Filter ℕ) atTop) : Degrees F K N →+ ℝ :=
  AddMonoidHom.mk' (fun g => (exists_weight hN g).choose) (by
    intro g h
    have a := (exists_weight hN g).choose_spec
    have b := (exists_weight hN h).choose_spec
    have d := (exists_weight hN (g+h)).choose_spec
    obtain ⟨c, hc, he⟩ := liftUnit_mul g h
    rw [Algebra.smul_def] at he
    have hab := a.mul b (valU_ne _) (valU_ne _)
    rw [he] at hab
    have hd := (WLimit.const hN c).mul d ((map_ne_zero_iff _ (algebraMap K (SeqField F K)).injective).mpr hc)
      (valU_ne _)
    rw [zero_add] at hd
    exact tendsto_nhds_unique hd hab)

def frame (K : NumField) [NumberField K] (hN : Tendsto N (F : Filter ℕ) atTop) :
    UnitFrame K (SeqField F K) (Degrees F K N) where
  u g := valU (liftUnit g)
  w := weightMap hN
  li := liftUnit_independent
  u_ne _ := valU_ne _
  mul := liftUnit_mul

theorem frame_limit (g : Degrees F K N) :
    WLimit N ((frame K hN).u g) ((frame K hN).w g) := (exists_weight hN g).choose_spec

theorem frame_rate (g : Degrees F K N) :
    Rate N ((frame K hN).w g) (toComplexSeq F K ((frame K hN).u g)) :=
  (frame_limit hN g).rate ((frame K hN).u_ne g) hN

end Champernowne.Support
