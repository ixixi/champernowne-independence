module

public import Champernowne.Support.Bounds
public import Champernowne.Support.Units

/-! # Unit sequences modulo nonzero constants -/

@[expose] public noncomputable section
namespace Champernowne.Support

open Filter NumberField OrbitProof
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.CurvePeriods
open scoped Classical Topology

variable {F : Ultrafilter ℕ} {N : ℕ → ℕ} {K : NumField} [NumberField K]

theorem seqHeight_iff {x : SeqField F K} {H : ℝ} :
    SeqHeight N H x ↔ ∀ᶠ n in (F : Filter ℕ), height (seqOut x n) ≤ H * N n := by
  simp only [SeqHeight, show ∀ y : K, K.val y = (y : ℂ) from fun _ => rfl, absLogHeight_coe]

def smallUnits (F : Ultrafilter ℕ) (K : NumField) [NumberField K] (N : ℕ → ℕ) :
    Subgroup (SeqField F K)ˣ where
  carrier := {x | MarkedGerm x.val ∧ ∃ H : ℝ, SeqHeight N H x.val}
  one_mem' := by
    refine ⟨?_, 0, seqHeight_iff.mpr ?_⟩
    · simpa using (MarkedGerm.const (F := F) (one_ne_zero : (1:K) ≠ 0))
    · filter_upwards [seqOut_one (F := F) (K := K)] with n hn
      change height (seqOut (1 : SeqField F K) n) ≤ _
      simp [hn]
  mul_mem' := by
    rintro x y ⟨hx, H, hH⟩ ⟨hy, B, hB⟩
    refine ⟨hx.mul hy, H+B, seqHeight_iff.mpr ?_⟩
    filter_upwards [seqHeight_iff.mp hH, seqHeight_iff.mp hB, seqOut_mul x.val y.val]
      with n h₁ h₂ h₃
    change height (seqOut (x.val*y.val) n) ≤ _
    rw [h₃, Pi.mul_apply, add_mul]
    exact (height_mul_le _ _).trans (add_le_add h₁ h₂)
  inv_mem' := by
    rintro x ⟨hx, H, hH⟩
    change MarkedGerm (x⁻¹ : (SeqField F K)ˣ).val ∧ ∃ C, SeqHeight N C (x⁻¹ : (SeqField F K)ˣ).val
    rw [Units.val_inv_eq_inv_val]
    refine ⟨hx.inv, H, seqHeight_iff.mpr ?_⟩
    filter_upwards [seqHeight_iff.mp hH, seqOut_inv x.val] with n h hn
    change height (seqOut x.val⁻¹ n) ≤ _
    rw [hn, Pi.inv_apply, height_inv]
    exact h

abbrev U (F : Ultrafilter ℕ) (K : NumField) [NumberField K] (N : ℕ → ℕ) :=
  ↥(smallUnits F K N)

def valU : U F K N →* SeqField F K :=
  Units.coeHom _ |>.comp (smallUnits F K N).subtype

theorem valU_ne (x : U F K N) : valU x ≠ 0 := x.val.ne_zero

theorem valU_marked (x : U F K N) : MarkedGerm (valU x) := x.prop.1

theorem valU_height (x : U F K N) : ∃ H, SeqHeight N H (valU x) := x.prop.2

theorem valU_inv (x : U F K N) : valU x⁻¹ = (valU x)⁻¹ := Units.val_inv_eq_inv_val x.val

theorem valU_div (x y : U F K N) : valU (x / y) = valU x / valU y := by
  rw [div_eq_mul_inv, map_mul, valU_inv, div_eq_mul_inv]

def constantUnits (F : Ultrafilter ℕ) (K : NumField) [NumberField K] (N : ℕ → ℕ) :
    Subgroup (U F K N) where
  carrier := {x | ∃ c : K, valU x = algebraMap K (SeqField F K) c}
  one_mem' := ⟨1, by rw [map_one, map_one]⟩
  mul_mem' := by
    rintro a b ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c*d, by rw [map_mul, map_mul, hc, hd]⟩
  inv_mem' := by
    rintro a ⟨c, hc⟩
    exact ⟨c⁻¹, by rw [valU_inv, hc, map_inv₀]⟩

omit [NumberField K] in
theorem pow_const {x : SeqField F K} {n : ℕ} (hn : n ≠ 0)
    {c : K} (h : x^n = algebraMap K (SeqField F K) c) :
    ∃ d : K, x = algebraMap K (SeqField F K) d := by
  have he : (seqOut x)^n =ᶠ[(F : Filter ℕ)] fun _ => c := by
    apply Germ.coe_eq.mp
    rw [Germ.coe_pow, seqOut_eq, h]
    rfl
  let s := Polynomial.nthRootsFinset n c
  have hroot : ∀ᶠ j in (F : Filter ℕ), ∃ d ∈ (s : Set K), seqOut x j = d := by
    filter_upwards [he] with j hj
    exact ⟨_, (Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hn) c).mpr hj, rfl⟩
  obtain ⟨d, _, hd⟩ := (Ultrafilter.eventually_exists_mem_iff s.finite_toSet).mp hroot
  exact ⟨d, (seqOut_eq x).symm.trans
    (Germ.coe_eq.mpr (show seqOut x =ᶠ[(F : Filter ℕ)] fun _ => d from hd))⟩

abbrev Degrees (F : Ultrafilter ℕ) (K : NumField) [NumberField K] (N : ℕ → ℕ) :=
  Additive (U F K N ⧸ constantUnits F K N)

instance torsionFreeDegrees : IsAddTorsionFree (Degrees F K N) where
  eq_of_nsmul_eq_nsmul_of_addCommute := by
    intro n hn a b _ h
    suffices a - b = 0 from sub_eq_zero.mp this
    have hh : n • (a - b) = 0 := (nsmul_sub a b n).trans (sub_eq_zero.mpr h)
    let t := (a-b).toMul
    have ht : t ^ n = 1 := congrArg Additive.toMul hh
    suffices t = 1 from congrArg Additive.ofMul this
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective t
    rw [← hx] at ht ⊢
    apply (QuotientGroup.eq_one_iff _).mpr
    have he : x^n ∈ constantUnits F K N := (QuotientGroup.eq_one_iff _).mp (by
      change QuotientGroup.mk' (constantUnits F K N) (x^n) = 1
      rw [map_pow]
      exact ht)
    obtain ⟨c, hc⟩ := he
    rw [map_pow] at hc
    exact pow_const hn hc

def degree (x : U F K N) : Degrees F K N :=
  Additive.ofMul (QuotientGroup.mk' (constantUnits F K N) x)

theorem degree_mul (x y : U F K N) : degree (x*y) = degree x + degree y := by
  unfold degree
  rw [map_mul]
  rfl

theorem degree_eq_iff (x y : U F K N) :
    degree x = degree y ↔ ∃ c : K, c ≠ 0 ∧ valU x = c • valU y := by
  change (QuotientGroup.mk x : U F K N ⧸ constantUnits F K N) = QuotientGroup.mk y ↔ _
  rw [QuotientGroup.eq_iff_div_mem]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun h => valU_ne (x / y) (hc.trans (by rw [h, map_zero])), ?_⟩
    rw [valU_div, div_eq_iff (valU_ne _)] at hc
    rw [hc, Algebra.smul_def]
  · rintro ⟨c, _, hc⟩
    exact ⟨c, by rw [valU_div, hc, Algebra.smul_def, mul_div_cancel_right₀ _ (valU_ne y)]⟩

theorem degree_surjective : Function.Surjective (@degree F N K _) := by
  intro g
  obtain ⟨x,hx⟩ := QuotientGroup.mk_surjective g.toMul
  exact ⟨x, congrArg Additive.ofMul hx⟩

def liftUnit (g : Degrees F K N) : U F K N := (degree_surjective g).choose

@[simp] theorem degree_liftUnit (g : Degrees F K N) : degree (liftUnit g) = g :=
  (degree_surjective g).choose_spec

theorem liftUnit_mul (g h : Degrees F K N) : ∃ c : K, c ≠ 0 ∧
    valU (liftUnit g) * valU (liftUnit h) = c • valU (liftUnit (g+h)) := by
  rw [← map_mul, ← degree_eq_iff, degree_mul, degree_liftUnit, degree_liftUnit, degree_liftUnit]

theorem liftUnit_independent :
    LinearIndependent K (fun g : Degrees F K N => valU (liftUnit g)) := by
  refine unit_independence (fun _ => valU_marked _) ?_
  intro i j c hc he
  simpa only [degree_liftUnit] using (degree_eq_iff _ _).mpr ⟨c, hc, he⟩

end Champernowne.Support
