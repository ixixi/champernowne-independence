module

public import Champernowne.Core.Height
public import Champernowne.Core.Moving
public import OrbitProof.Orbit.Field

/-! # Growth and decay at integral scales -/

@[expose] public noncomputable section

namespace Champernowne

open Filter OrbitProof NumberField OAI.NumberTheory.Transcendence.Arith

variable {N : ℕ → ℕ} {K : NumField} {f g : ℕ → ℂ}

/-- At most exponential growth. -/
def ExpO (N : ℕ → ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ C : ℕ, ∀ᶠ n in atTop, ‖f n‖ ≤ Real.exp ((C : ℝ) * N n)

theorem ExpO.const (hN : StrictMono N) (x : ℂ) : ExpO N (fun _ => x) := by
  obtain ⟨C, hC⟩ := exists_nat_gt ‖x‖
  refine ⟨C, ?_⟩
  filter_upwards [hN.tendsto_atTop.eventually_ge_atTop 1] with n hn
  apply hC.le.trans
  exact (le_mul_of_one_le_right (Nat.cast_nonneg C) (by exact_mod_cast hn : 1 ≤ (N n : ℝ))).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

theorem HeightO.expO [NumberField K] (hf : HeightO N f) (hK : ∀ n, f n ∈ K) :
    ExpO N f := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := exists_nat_gt ((Module.finrank ℚ K : ℝ) * C)
  refine ⟨D, ?_⟩
  filter_upwards [hC] with n hn
  let a : K := ⟨f n, hK n⟩
  have ha : height a ≤ C * N n := (absLogHeight_coe a).symm.le.trans hn
  refine (norm_map_le K.val.toRingHom a).trans (Real.exp_le_exp.mpr ?_)
  calc
    _ ≤ (Module.finrank ℚ K : ℝ) * (C * N n) := mul_le_mul
      (by exact_mod_cast minpoly.natDegree_le a) ha (height_nonneg _) (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hD.le (by positivity)

theorem ExpO.mul (hf : ExpO N f) (hg : ExpO N g) : ExpO N (f * g) := by
  obtain ⟨C, hc⟩ := hf
  obtain ⟨D, hd⟩ := hg
  refine ⟨C+D, ?_⟩
  filter_upwards [hc, hd] with n hn hn'
  rw [Pi.mul_apply, norm_mul, Nat.cast_add, add_mul, Real.exp_add]
  exact mul_le_mul hn hn' (norm_nonneg _) (Real.exp_pos _).le

theorem ExpO.add (hN : StrictMono N) (hf : ExpO N f) (hg : ExpO N g) : ExpO N (f + g) := by
  obtain ⟨C, hc⟩ := hf
  obtain ⟨D, hd⟩ := hg
  refine ⟨C+D+1, ?_⟩
  filter_upwards [hc, hd, hN.tendsto_atTop.eventually_ge_atTop 1] with n hn hn' hp
  have htwo : 2 ≤ Real.exp (N n) := by
    linarith [Real.add_one_le_exp (N n), show (1 : ℝ) ≤ N n by exact_mod_cast hp]
  simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.exp_add]
  apply (norm_add_le (f n) (g n)).trans
  apply (add_le_add hn hn').trans
  have h1 : 1 ≤ Real.exp ((C : ℝ) * N n) := Real.one_le_exp (by positivity)
  have h2 : 1 ≤ Real.exp ((D : ℝ) * N n) := Real.one_le_exp (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left htwo (by positivity))
  rw [mul_two]
  exact add_le_add (le_mul_of_one_le_right (by positivity) h2)
    (le_mul_of_one_le_left (by positivity) h1)

theorem rapid_zero (N : ℕ → ℕ) : Rapid N 0 := fun _ =>
  Eventually.of_forall fun _ => by simp [le_of_lt (Real.exp_pos _)]

theorem Rapid.add (hN : StrictMono N) (hf : Rapid N f) (hg : Rapid N g) : Rapid N (f + g) := by
  intro A
  filter_upwards [hf (A+1), hg (A+1), hN.tendsto_atTop.eventually (exp_reserve A 2)]
    with n h1 h2 h3
  rw [two_mul] at h3
  simpa only [Pi.add_apply, Nat.cast_add, Nat.cast_one] using
    (norm_add_le _ _).trans ((add_le_add h1 h2).trans (by simpa only [Nat.cast_add, Nat.cast_one] using h3))

theorem Rapid.mul_expO (hf : Rapid N f) (hg : ExpO N g) : Rapid N (f * g) := by
  obtain ⟨C, hc⟩ := hg
  intro A
  filter_upwards [hf (A+C), hc] with n h1 h2
  rw [Pi.mul_apply, norm_mul]
  apply (mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Nat.cast_add]
  apply Real.exp_le_exp.mpr
  exact le_of_eq (by ring)

theorem Rapid.sum (hN : StrictMono N) {ι : Type} (s : Finset ι) (u : ι → ℕ → ℂ)
    (hu : ∀ i ∈ s, Rapid N (u i)) : Rapid N (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact rapid_zero _
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hu a (by simp)).add hN (ih fun i hi => hu i (by simp [hi]))

end Champernowne
