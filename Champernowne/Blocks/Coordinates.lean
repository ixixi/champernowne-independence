module

public import Champernowne.Blocks.Local
public import Champernowne.Blocks.Germs

/-!
# A scaling compatible with all digit lengths
-/

@[expose] public noncomputable section
namespace Champernowne.Blocks

open Filter Topology Poles
open Support (frame Degrees)
variable {F : Ultrafilter ℕ} {M : ℕ → ℕ} (K : NumField) [NumberField K]
variable (hM : Tendsto M (F : Filter ℕ) atTop)

private def growth (g : Degrees F K M) (n : ℕ) : ℝ :=
  Real.log ‖K.val (seqOut ((frame K hM).u g) n)‖ / Real.log (M n)

private theorem shift_growth (b : Base) {z : Degrees F K M} {c : K}
    (hc : c ≠ 0) (hz : Z F K M b = c • (frame K hM).u z)
    (g : Degrees F K M) :
    Tendsto (fun n => growth K hM (z+g) n - growth K hM g n)
      (F : Filter ℕ) (𝓝 1) := by
  let P := frame K hM
  obtain ⟨d, hd, he⟩ := P.mul z g
  have hf : Z F K M b * P.u g = algebraMap K (SeqField F K) (c*d) * P.u (z+g) := by
    rw [hz, smul_mul_assoc, he, smul_smul, Algebra.smul_def]
  have const : Tendsto (fun n => Real.log ‖K.val (c*d)‖ / Real.log (M n))
      (F : Filter ℕ) (𝓝 0) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hM)).const_div_atTop _
  have hx := (Z_log K hM b).sub const
  rw [sub_zero] at hx
  have hh : seqOut (algebraMap K (SeqField F K) (c*d)) =ᶠ[(F : Filter ℕ)] fun _ => c*d :=
    seqOut_const (c*d)
  have hZ : Z F K M b ≠ 0 := by simpa using Z_at_ne K F M b 0
  apply hx.congr'
  filter_upwards [seqOut_mul (Z F K M b) (P.u g),
    seqOut_mul (algebraMap K (SeqField F K) (c*d)) (P.u (z+g)), hh,
    seqOut_ne hZ, seqOut_ne (P.u_ne g), seqOut_ne (P.u_ne (z+g))] with n h₁ h₂ h₃ h₄ h₅ h₆
  rw [hf, h₂, Pi.mul_apply, Pi.mul_apply, h₃] at h₁
  have hcd := (map_ne_zero_iff K.val K.val.injective).mpr (mul_ne_zero hc hd)
  have h₄' := (map_ne_zero_iff K.val K.val.injective).mpr h₄
  have h₅' := (map_ne_zero_iff K.val K.val.injective).mpr h₅
  have h₆' := (map_ne_zero_iff K.val K.val.injective).mpr h₆
  have hlog' := congrArg (fun a : K => Real.log ‖K.val a‖) h₁
  change Real.log ‖K.val (c*d * _)‖ = Real.log ‖K.val (_ * _)‖ at hlog'
  rw [map_mul K.val (c*d), map_mul K.val (seqOut (Z F K M b) n), norm_mul, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hcd) (norm_ne_zero_iff.mpr h₆'),
    Real.log_mul (norm_ne_zero_iff.mpr h₄') (norm_ne_zero_iff.mpr h₅')] at hlog'
  change Real.log ‖K.val (seqOut (Z F K M b) n)‖ / Real.log (M n) -
      Real.log ‖K.val (c*d)‖ / Real.log (M n) =
    Real.log ‖K.val (seqOut (P.u (z+g)) n)‖ / Real.log (M n) -
      Real.log ‖K.val (seqOut (P.u g) n)‖ / Real.log (M n)
  rw [← sub_div, ← sub_div]
  congr 1
  linarith

theorem choose_coordinate :
    ∃ φ : Degrees F K M → ℤ, ∀ b : Base, ∃ z : Degrees F K M, ∃ c : K,
      Z F K M b = c • (frame K hM).u z ∧ ∀ g, φ (z+g) = φ g + 1 := by
  let R (g h : Degrees F K M) (i : ℤ) :=
    Tendsto (fun n => growth K hM g n - growth K hM h n) (F : Filter ℕ) (𝓝 (i : ℝ))
  have href (g) : R g g 0 := by simp [R]
  have hu {g h i j} (h₁ : R g h i) (h₂ : R g h j) : i = j :=
    Int.cast_injective (α := ℝ) (tendsto_nhds_unique h₁ h₂)
  obtain ⟨φ, hφ⟩ := integer_coordinates R href hu
  refine ⟨φ, fun b => ?_⟩
  obtain ⟨z,c,hc,hz,_⟩ := Z_degree K hM b
  refine ⟨z,c,hz,hφ z ?_⟩
  intro g h i
  have hf := shift_growth K hM b hc hz g
  unfold R
  rw [Int.cast_add, Int.cast_one]
  constructor
  · intro he
    have hn := he.sub hf
    rw [add_sub_cancel_right] at hn
    exact hn.congr' (Eventually.of_forall (fun n => by simp))
  · intro he
    exact (he.add hf).congr' (Eventually.of_forall (fun n => by simp))

theorem scaling_intertwines :
    ∃ φ : Degrees F K M → ℤ, ∀ Y : SeqField F K, Y ≠ 0 →
      ∀ b : Base, ∀ s : ℕ, ∀ x ∈ (frame K hM).R₀,
        scale (frame K hM) φ Y (((b.val : SeqField F K)^s * Z F K M b - 1) * x) =
          (Y * ((b.val : SeqField F K)^s * Z F K M b) - 1) * scale (frame K hM) φ Y x := by
  obtain ⟨φ,hφ⟩ := choose_coordinate K hM
  refine ⟨φ, fun Y hy b s x hx => ?_⟩
  obtain ⟨g,c,hz,hg⟩ := hφ b
  let T := scale (frame K hM) φ Y
  have hn (y : SeqField F K) :
      T ((b.val : SeqField F K)^s * y) = (b.val : SeqField F K)^s * T y := by
    simpa only [Algebra.smul_def, map_pow, map_natCast] using T.map_smul ((b.val : K)^s) y
  have h : T (Z F K M b * x) = Y * Z F K M b * T x := by
    rw [hz, smul_mul_assoc, map_smul, scale_mul _ _ hy g hg hx, mul_smul_comm, smul_mul_assoc]
  change T _ = _ * T x
  rw [sub_mul, map_sub, one_mul, mul_assoc, hn, h, sub_mul, one_mul]
  ring

end Champernowne.Blocks
