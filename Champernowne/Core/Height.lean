module

public import Champernowne.Core.Basic
public import OrbitProof.Input.Height
public import OrbitProof.Orbit.Joint

/-! # Units and height budgets -/

@[expose] public noncomputable section

namespace Champernowne

open Filter OrbitProof NumberField OAI.NumberTheory.Transcendence.Arith

variable {N : ℕ → ℕ} {K K' : NumField} {m m' : ℕ} {x y : ℂ}

theorem exists_auxUnit {α : ℂ} (hα : α ∈ k) (hne : α ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ IsAuxUnit m α := by
  have hx : IsAlgebraic ℤ α := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr (mem_algebraicClosure_iff.mp hα)
  let m := Algebra.natDenominator α * Algebra.natDenominator α⁻¹
  refine ⟨m, Nat.pos_of_ne_zero (mul_ne_zero hx.natDenominator_ne_zero
    hx.inv.natDenominator_ne_zero), hne, 1, ?_, ?_⟩
  · rw [pow_one, ← nsmul_eq_mul, ← Algebra.natDenominator_dvd_iff]
    exact dvd_mul_right _ _
  · rw [pow_one, ← nsmul_eq_mul, ← Algebra.natDenominator_dvd_iff]
    exact dvd_mul_left _ _

theorem auxUnit_mul (hx : IsAuxUnit m x) (hy : IsAuxUnit m y) :
    IsAuxUnit m (x * y) := by
  obtain ⟨hx, a, ha, ha'⟩ := hx
  obtain ⟨hy, b, hb, hb'⟩ := hy
  refine ⟨mul_ne_zero hx hy, a + b, ?_, ?_⟩
  · rw [pow_add, mul_mul_mul_comm]
    exact ha.mul hb
  · rw [mul_inv, pow_add, mul_mul_mul_comm]
    exact ha'.mul hb'

theorem auxUnit_one (m : ℕ) : IsAuxUnit m 1 :=
  ⟨one_ne_zero, 0, by simpa using (isIntegral_one (R := ℤ) (B := ℂ)),
    by simpa using (isIntegral_one (R := ℤ) (B := ℂ))⟩

theorem auxUnit_pow (hx : IsAuxUnit m x) (e : ℕ) : IsAuxUnit m (x ^ e) := by
  induction e with
  | zero => simpa using auxUnit_one m
  | succ n ih => rw [pow_succ]; exact auxUnit_mul ih hx

theorem unitSeq_pow [NumberField K] {α : ℂ} (hα : α ∈ K) (hm : IsAuxUnit m α)
    (e : ℕ → ℕ) (he : ∃ C : ℕ, ∀ᶠ i in atTop, e i ≤ C * N i) :
    UnitSeq N K m (fun i => α ^ e i) := by
  refine ⟨fun i => pow_mem hα _, ?_, Eventually.of_forall fun i => auxUnit_pow hm _⟩
  obtain ⟨C, hC⟩ := he
  let a : K := ⟨α, hα⟩
  refine ⟨C * height a, ?_⟩
  filter_upwards [hC] with n hn
  rw [show α ^ e n = ((a ^ e n : K) : ℂ) by rfl, absLogHeight_coe, height_pow,
    mul_right_comm (C : ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (height_nonneg _)

theorem HeightO.const (hN : StrictMono N) (z : ℂ) : HeightO N (fun _ => z) := by
  refine ⟨|absLogHeight₁ z|, ?_⟩
  filter_upwards [hN.tendsto_atTop.eventually_ge_atTop 1] with n hn
  exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast hn))

theorem HeightO.mul [NumberField K] {f g : ℕ → ℂ} (hf : HeightO N f) (hg : HeightO N g)
    (hF : ∀ n, f n ∈ K) (hG : ∀ n, g n ∈ K) : HeightO N (fun n => f n * g n) := by
  obtain ⟨A, ha⟩ := hf
  obtain ⟨B, hb⟩ := hg
  refine ⟨A + B, ?_⟩
  filter_upwards [ha, hb] with n hn hn'
  rw [add_mul]
  apply le_trans _ (add_le_add hn hn')
  let a : K := ⟨f n, hF n⟩
  let b : K := ⟨g n, hG n⟩
  change absLogHeight₁ ((a * b : K) : ℂ) ≤ absLogHeight₁ (a : ℂ) + absLogHeight₁ (b : ℂ)
  simpa only [absLogHeight_coe] using (show height (a * b) ≤ _ from height_mul_le a b)

theorem UnitSeq.mono {u : ℕ → ℂ} (h : UnitSeq N K m u) (hK : K ≤ K') (hm : m ∣ m') :
    UnitSeq N K' m' u := ⟨fun n => hK (h.1 n), h.2.1, h.2.2.mono fun _ hn => hn.of_dvd hm⟩

theorem UnitSeq.mul [NumberField K] {u v : ℕ → ℂ} (hu : UnitSeq N K m u)
    (hv : UnitSeq N K m v) : UnitSeq N K m (fun n => u n * v n) :=
  ⟨fun n => mul_mem (hu.1 n) (hv.1 n), hu.2.1.mul hv.2.1 hu.1 hv.1,
    (hu.2.2.and hv.2.2).mono fun _ h => auxUnit_mul h.1 h.2⟩

theorem UnitSeq.one (K : NumField) (m : ℕ) (hN : StrictMono N) :
    UnitSeq N K m (fun _ => 1) :=
  ⟨fun _ => one_mem _, HeightO.const hN _, Eventually.of_forall fun _ => auxUnit_one _⟩

end Champernowne
