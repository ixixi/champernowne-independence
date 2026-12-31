module

public import Champernowne.Support.Product
public import Champernowne.Support.Replace
public import Champernowne.Support.Shift

/-! # Extracting the gain from all replaced rows -/

@[expose] public noncomputable section
namespace Champernowne.Support

open Filter NumberField OrbitProof Real Finset
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.CurvePeriods
open scoped Classical

variable {F : Ultrafilter ℕ} {N : ℕ → ℕ} {K : NumField} [NumberField K]
variable {J D : Type} [Fintype J] [DecidableEq J] [Fintype D]
variable {z : J → SeqField F K}

def rowRatio (z : J → SeqField F K) (m : J → ℂ) (i : J) : SeqField F ℂ :=
  (∑ j, (Germ.const (m j) : SeqField F ℂ) * toComplexSeq F K (z j)) /
    toComplexSeq F K (z i)

omit [NumberField K] [DecidableEq J] in
theorem rowRatio_apply (m : J → ℂ) (i : J) :
    rowRatio z m i = ((fun n => (∑ j, m j * K.val (seqOut (z j) n)) /
      K.val (seqOut (z i) n)) : SeqField F ℂ) := by
  let f (j : J) : ℕ → ℂ := fun n => m j * K.val (seqOut (z j) n)
  have h (j : J) : (f j : SeqField F ℂ) = Germ.const (m j) * toComplexSeq F K (z j) := by
    conv_rhs => rw [← seqOut_eq (z j)]
    rfl
  have he : (∑ j, f j) = fun n => ∑ j, m j * K.val (seqOut (z j) n) := by
    ext n
    simp only [Finset.sum_apply, f]
  have hsum : ((∑ j, f j : ℕ → ℂ) : SeqField F ℂ) = ∑ j, (f j : SeqField F ℂ) :=
    map_sum (Germ.coeRingHom (F : Filter ℕ)) f univ
  simp_rw [rowRatio, ← h]
  rw [← hsum, he]
  have hden : toComplexSeq F K (z i) =
      ((fun n => K.val (seqOut (z i) n)) : SeqField F ℂ) := by
    conv_lhs => rw [← seqOut_eq (z i)]
    rfl
  rw [hden]
  rfl

omit [NumberField K] [DecidableEq J] in
theorem row_estimate {m : J → ℂ} {i : J} (h : z i ≠ 0) {r t : ℝ} (ht : t < r)
    (hr : Rate N r (rowRatio z m i)) :
    ∀ᶠ n in (F : Filter ℕ), ‖∑ j, m j * K.val (seqOut (z j) n)‖ ≤
      ‖K.val (seqOut (z i) n)‖ * exp (-t * N n) := by
  rw [rowRatio_apply, Rate.coe_iff] at hr
  filter_upwards [hr t ht, seqOut_ne h] with n hn hne
  rw [norm_div, div_le_iff₀' (norm_pos_iff.mpr ((map_ne_zero_iff K.val K.val.injective).mpr hne))] at hn
  exact hn

theorem estimated_raw (S : Marks K) (p : D ↪ J) (M : D → J → ℂ)
    (hz : ∀ i, z i ≠ 0)
    {r t : ℝ} (ht : t < r) (hr : ∀ a, Rate N r (rowRatio z (M a) (p a))) :
    ∀ᶠ n in (F : Filter ℕ),
    rawProduct (systemValues S (replaceRows p M)) (fun j => seqOut (z j) n) ≤
      (∏ j, marked S (seqOut (z j) n)) * exp (mainWeight K * (Fintype.card D * (-t * N n))) := by
  let U := univ.map p
  filter_upwards [eventually_all.mpr (fun a => row_estimate (hz _) ht (hr a))] with n hn
  let b (j : J) := if j ∈ U then -t * N n else 0
  have hb : ∑ j, b j = Fintype.card D * (-t * N n) := by
    unfold b
    rw [← sum_filter, show univ.filter (· ∈ U) = U by ext; simp, sum_const,
      nsmul_eq_mul, show U.card = Fintype.card D by simp [U]]
  rw [← hb]
  apply raw_gain
  intro i
  by_cases h : i ∈ Set.range p
  · obtain ⟨a,rfl⟩ := h
    have hp : p a ∈ U := mem_map.mpr ⟨_, mem_univ a, rfl⟩
    simp only [b, ite_eq_left hp, Matrix.mulVec_apply, dotProduct, Matrix.row_apply, replaceRows_apply]
    exact hn a
  · have hi : i ∉ U := fun hh => by
      obtain ⟨a,_,ha⟩ := mem_map.mp hh
      exact h ⟨a, ha⟩
    rw [replaceRows_other_mulVec p M h]
    simp only [b, ite_eq_right hi, exp_zero, mul_one, le_refl]

theorem gain_bound {Ω : CoeffField} (hΩ : ST₀ Ω) (hN : Tendsto N (F : Filter ℕ) atTop)
    [Nonempty J] (S : Marks K) (p : D ↪ J) (M : D → J → ℂ)
    (ha : LinearIndependent ℂ (replaceRows p M).row)
    (hM : ∀ i j, M i j ∈ Ω) (hz : LinearIndependent K z)
    {C : ℝ} (hh : ∀ᶠ n in (F : Filter ℕ), projHt (fun j => seqOut (z j) n) ≤ C * N n)
    {a b : ℝ}
    (hc : ∀ᶠ n in (F : Filter ℕ), let x := fun j => seqOut (z j) n
      (x ≠ 0 → projHt x ≤ (∑ v : S, v.val.weight * log (supNormAt v.val x)) + a * N n) ∧
      (∏ j, marked S (x j)) ≤ exp (b * N n))
    {r t : ℝ} (ht : t < r) (hr : ∀ i, Rate N r (rowRatio z (M i) (p i))) :
    mainWeight K * Fintype.card D * t ≤ b + (Fintype.card J:ℝ)*a := by
  have he := escapes_of_li z hz
  have h := fixed_gain hΩ hN S ha (replaceRows_mem p M hM) he hh
    (a := a) (b := b - mainWeight K * Fintype.card D * t)
    ((hc.and he.eventually_ne).mono fun _ hn => hn.1.1 hn.2)
  suffices 0 ≤ b - mainWeight K * Fintype.card D * t + Fintype.card J * a by linarith
  apply h
  filter_upwards [estimated_raw S p M hz.ne_zero ht hr, hc] with n hn hn'
  apply hn.trans
  apply (mul_le_mul_of_nonneg_right hn'.2 (exp_pos _).le).trans_eq
  rw [← exp_add]
  congr 1
  ring

end Champernowne.Support
