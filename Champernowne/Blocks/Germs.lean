module

public import Champernowne.Blocks.Scales
public import Champernowne.Blocks.Series
public import Champernowne.Blocks.Prefix
public import Champernowne.Support.Realize

/-!
# Block data in the sequence field
-/

@[expose] public noncomputable section
namespace Champernowne.Blocks

open Filter Topology Support

variable {ι : Base → Type}
variable (F : Ultrafilter ℕ) (K : NumField) (M : ℕ → ℕ) (σ : (b : Base) → ι b → Mask)

def Z (b : Base) : SeqField F K := ((fun n => (blockZ b (M n) : K)) : SeqField F K)

def U (b : Base) (t : ℕ) : SeqField F K := ((fun n => (blockU b (M n) t : K)) : SeqField F K)

def prefixGerm (a : Label ι) : SeqField F K :=
  ((fun n => (blockPrefix σ a (M n) : K)) : SeqField F K)

theorem bit_exists (a : Label ι) (t : ℕ) :
    ∃ v : Bool, ∀ᶠ n in (F : Filter ℕ), blockMask σ a (kBlock a.fst (M n) + t) = v := by
  let x := fun n => blockMask σ a (kBlock a.fst (M n) + t)
  obtain ⟨c, _, hc⟩ := finite_constant (F := F) (x := x) (Set.toFinite _)
  exact ⟨c, hc⟩

def bit (a : Label ι) (t : ℕ) : Bool := (bit_exists F M σ a t).choose

theorem bit_eq (a : Label ι) (t : ℕ) :
    ∀ᶠ n in (F : Filter ℕ), blockMask σ a (kBlock a.fst (M n) + t) = bit F M σ a t :=
  (bit_exists F M σ a t).choose_spec

@[simp] theorem bit_moment (b : Base) (r t : ℕ) :
    bit F M σ ⟨b, .inl r⟩ t = false := by
  obtain ⟨_, h⟩ := (bit_eq F M σ ⟨b, .inl r⟩ t).exists
  exact h.symm

theorem bit_degree (a : Label ι) (t : ℕ) (h : bit F M σ a t = true) :
    blockDegree a = 1 := by
  rcases a with ⟨b,r|i⟩
  · simp at h
  · rfl

def jump (a : Label ι) (t : ℕ) : SeqField F K :=
  blockJump a.fst (blockDegree a) (bit F M σ a t) (bit F M σ a (t+1))
    ((a.fst.val : SeqField F K)^t * Z F K M a.fst)

variable {F M}
variable (hM : Tendsto M (F : Filter ℕ) atTop)

def series (hM : Tendsto M (F : Filter ℕ) atTop) (σ : (b : Base) → ι b → Mask) (a : Label ι) :
    HahnSeries ℝ (SeqField F K) :=
  formalSeries (wt hM a.fst) (fun t => U F K M a.fst t * jump F K M σ a t)
    (wt_strict hM _)

theorem germCharZero (F : Ultrafilter ℕ) : CharZero (SeqField F K) := by
  constructor
  intro m n he
  apply Nat.cast_injective (R := K)
  apply (algebraMap K (SeqField F K)).injective
  rwa [map_natCast, map_natCast]

theorem Z_at (b : Base) (t : ℕ) :
    (b.val : SeqField F K)^t * Z F K M b =
      ((fun n => (b.val : K)^(kBlock b (M n)+t)) : SeqField F K) := by
  rw [← map_natCast (algebraMap K (SeqField F K)), ← map_pow]
  change ((fun _ : ℕ => (b.val : K)^t) : SeqField F K) * _ = _
  rw [Z, ← Germ.coe_mul, Germ.coe_eq]
  filter_upwards with n
  simp [blockZ, pow_add, mul_comm]

include hM in
theorem Z_at_ne_one (b : Base) (t : ℕ) :
    (b.val : SeqField F K)^t * Z F K M b ≠ 1 := by
  rw [Z_at]
  intro he
  have h : ∀ᶠ n in (F : Filter ℕ), (b.val : K)^(kBlock b (M n)+t) = 1 :=
    (Germ.coe_eq (g := (1 : ℕ → K))).mp he
  obtain ⟨n, hn, hk⟩ := (h.and (((kBlock_tendsto b).comp hM).eventually_gt_atTop 0)).exists
  dsimp only [Function.comp_apply] at hk
  exact (one_lt_pow₀ b.property (by omega : kBlock b (M n)+t ≠ 0)).ne'
    (by exact_mod_cast hn)

theorem Z_at_ne (F : Ultrafilter ℕ) (M : ℕ → ℕ) (b : Base) (t : ℕ) :
    (b.val : SeqField F K)^t * Z F K M b ≠ 0 := by
  rw [Z_at]
  intro he
  obtain ⟨n, hn⟩ := ((Germ.coe_eq (g := (0 : ℕ → K))).mp he).exists
  have hb : b.val ≠ 0 := by have := b.property; omega
  exact (pow_ne_zero _ (Nat.cast_ne_zero.mpr hb : (b.val : K) ≠ 0)) hn

theorem Z_at_injective (F : Ultrafilter ℕ) (M : ℕ → ℕ) (b : Base) :
    Function.Injective (fun t : ℕ => (b.val : SeqField F K)^t * Z F K M b) := by
  intro r s h
  dsimp only at h
  rw [Z_at, Z_at] at h
  obtain ⟨n, he⟩ := (Germ.coe_eq.mp h).exists
  dsimp only at he
  have h' : b.val^(kBlock b (M n)+r) = b.val^(kBlock b (M n)+s) := by exact_mod_cast he
  exact Nat.add_left_cancel ((pow_right_strictMono₀ b.property).injective h')

include hM in
theorem Z_log (b : Base) :
    Tendsto (fun n => Real.log ‖K.val (seqOut (Z F K M b) n)‖ / Real.log (M n))
      (F : Filter ℕ) (𝓝 1) := by
  apply ((log_Z b).comp hM).congr'
  filter_upwards [seqOut_coe (F := F) (fun n => (blockZ b (M n) : K))] with n hn
  rw [Z, hn]
  simp [blockZ]

variable [NumberField K]

private theorem rational_degree {u : ℕ → ℚ} {m : ℕ} (hm : 0 < m)
    (hu : UnitSeq id K m (fun n => (u n : ℂ))) {a : ℝ}
    (ha : Tendsto (fun n => -Real.log ‖(u (M n) : ℂ)‖ / M n) (F : Filter ℕ) (𝓝 a)) :
    ∃ (g : Degrees F K M) (c : K), c ≠ 0 ∧
      ((fun n => (u (M n) : K)) : SeqField F K) = c • (frame K hM).u g ∧
      (frame K hM).w g = a := by
  have hh (n : ℕ) : K.val (u (M n) : K) = (u (M n) : ℂ) := by simp
  obtain ⟨C, hC⟩ := hu.2.1
  obtain ⟨g,c,hc,he⟩ := degree_of_unit hM hm (K := K) (x := fun n => (u (M n) : K))
    (by simp_rw [hh]; exact hM.eventually hu.2.2)
    ⟨C, by simp_rw [hh]; exact hM.eventually hC⟩
  exact ⟨g, c, hc, he, frame_weight hM hc he (by simpa only [hh] using ha)⟩

theorem Z_degree (b : Base) :
    ∃ (g : Degrees F K M) (c : K), c ≠ 0 ∧
      Z F K M b = c • (frame K hM).u g ∧ (frame K hM).w g = 0 := by
  apply rational_degree K hM (u := blockZ b) (by have := b.property; omega)
    (blockZ_unit b K (dvd_refl b.val))
  have h := ((log_Z b).mul (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop)).neg
  rw [mul_zero, neg_zero] at h
  apply (h.comp hM).congr'
  filter_upwards [hM.eventually_gt_atTop 1] with n hn
  have hl : Real.log (M n) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
  simp [blockZ, Real.log_pow, div_mul_div_comm]
  field_simp

theorem U_degree (b : Base) (t : ℕ) :
    ∃ (g : Degrees F K M) (c : K), c ≠ 0 ∧
      U F K M b t = c • (frame K hM).u g ∧ (frame K hM).w g = wt hM b t :=
  rational_degree K hM (u := fun n => blockU b n t) (by have := b.property; omega)
    (blockU_unit b K (dvd_refl b.val) t) (wt_limit hM b t)

end Champernowne.Blocks
