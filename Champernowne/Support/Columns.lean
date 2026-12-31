module

public import Champernowne.Support.Projective

/-! # The Cartesian array of basis elements and unit shifts -/

@[expose] public noncomputable section
namespace Champernowne.Support

open Filter NumberField OrbitProof Real Finset
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.CurvePeriods
open scoped Classical

variable {F : Ultrafilter ℕ} {N : ℕ → ℕ} {K : NumField} [NumberField K]
variable {Γ I : Type} [AddCommGroup Γ] [Fintype I]

omit [NumberField K] in
theorem shifted_independent (P : UnitFrame K (SeqField F K) Γ)
    {E : I → SeqField F K} (hE : LinearIndependent P.R E) (B : Finset Γ) :
    LinearIndependent K (fun j : I × B => E j.1 * P.u j.2.val) := by
  let y (g : Γ) : P.R := ⟨P.u g, P.R₀_le_R (P.u_mem g)⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let d (i : I) : P.R := ∑ g : B, c (i,g) • y g
  have hd : ∑ i, d i • E i = 0 := by
    rw [Fintype.sum_prod_type] at hc
    simp only [d, sum_smul, smul_assoc, show ∀ g i, y g • E i = E i * P.u g from
      fun g i => mul_comm _ _]
    exact hc
  have hli : LinearIndependent K (fun g : B => P.u g.val) :=
    P.li.comp (fun g : B => g.val) Subtype.val_injective
  rintro ⟨i,g⟩
  have he := congrArg P.R.val (Fintype.linearIndependent_iff.mp hE d hd i)
  simp only [d, map_sum, map_smul, map_zero] at he
  exact Fintype.linearIndependent_iff.mp hli (fun g => c (i,g)) he g

theorem columns_proj {E : I → SeqField F K} {H : ℝ} (hE : ∀ i, SeqHeight N H (E i))
    {B : Type} [Fintype B] {u : B → SeqField F K} (hu : ∀ j, ∃ C, SeqHeight N C (u j)) :
    ∃ C : ℝ, ∀ᶠ n in (F : Filter ℕ), projHt
      (fun j : I × B => seqOut (E j.1 * u j.2) n) ≤ C * N n := by
  choose D hD using hu
  refine ⟨_, projHt_eventual (z := fun j : I × B => E j.1 * u j.2)
    (B := fun j => H + D j.2) ?_⟩
  rintro ⟨i,j⟩
  filter_upwards [seqOut_mul (E i) (u j), seqHeight_iff.mp (hE i), seqHeight_iff.mp (hD j)]
    with n he h₁ h₂
  rw [he, Pi.mul_apply, add_mul]
  exact (height_mul_le _ _).trans (add_le_add h₁ h₂)

theorem columns_cost {E : I → SeqField F K} {H : ℝ} (hE : ∀ i, SeqHeight N H (E i))
    {B : Type} [Fintype B] {u : B → SeqField F K} (hu : ∀ j, MarkedGerm (u j)) :
    ∃ S : Marks K, ∀ᶠ n in (F : Filter ℕ),
      let x := fun j : I × B => seqOut (E j.1 * u j.2) n
      (x ≠ 0 → projHt x ≤ (∑ v : S, v.val.weight * log (supNormAt v.val x)) +
        (Fintype.card I : ℝ) * H * N n) ∧
      (∏ j, marked S (x j)) ≤ exp ((Fintype.card (I × B) : ℝ) * H * N n) := by
  obtain ⟨S, hS⟩ := MarkedGerm.common hu
  refine ⟨S, ?_⟩
  filter_upwards [hS, eventually_all.mpr (fun i => seqHeight_iff.mp (hE i)),
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => seqOut_mul (E i) (u j)))]
    with n hn ht he
  dsimp only
  constructor
  · intro hx
    apply (outside_cost S _ (fun i => seqOut (E i) n) hx ?_).trans
    · apply add_le_add_right
      apply (sum_le_sum (s := univ) (fun i _ => ht i)).trans_eq
      rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]
    · rintro v hv ⟨i,j⟩
      exact ⟨i, by rw [he, Pi.mul_apply, map_mul, (hn j).2 v hv, mul_one]⟩
  · rw [mul_assoc, exp_nat_mul, ← card_univ, ← prod_const]
    apply prod_le_prod₀ (fun _ _ => marked_nonneg _ _)
    rintro ⟨i,j⟩ _
    rw [he, Pi.mul_apply, map_mul, marked_eq_one S (hn j).1 (hn j).2, mul_one]
    exact (marked_le _ _).trans (exp_le_exp.mpr (ht i))

end Champernowne.Support
