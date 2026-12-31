module

public import Champernowne.Old.Flexible

/-!
# Products of auxiliary variables at a rescaled index

Two auxiliary slots per term suffice for both applications. A coefficient
with finite range or sublinear height can occupy one of these slots.
-/

@[expose] public noncomputable section

namespace Champernowne.Old

open OrbitProof MvPolynomial Filter NumberField IntermediateField

variable {N R q : ℕ → ℕ} {K : NumField} {m : ℕ} {z : ℂ} {I : Type}

def Aux (N : ℕ → ℕ) (K : NumField) (m : ℕ) (u : ℕ → ℂ) : Prop :=
  (∀ n, u n ∈ K) ∧ IsAux m (fun n => N n) u

def Model (N : ℕ → ℕ) (K : NumField) (m : ℕ) (y : I → ℕ → ℂ) (z : ℂ) : Prop :=
  ∀ p : ℕ, ∃ (J : Type) (_ : Fintype J) (i : J → I) (c u : J → ℕ → ℂ),
    (∀ j, Aux N K m (c j)) ∧ (∀ j, Aux N K m (u j)) ∧
    ∀ᶠ n in atTop, ‖z - ∑ j, y (i j) n * (c j n * u j n)‖ ≤
      Real.exp (-(p : ℝ) * N n)

theorem unit_aux {u : ℕ → ℂ} (hu : UnitSeq N K m u) : Aux N K m u := by
  obtain ⟨hk, ⟨C, hc⟩, hm⟩ := hu
  exact ⟨hk, Or.inl ⟨C, hm.and hc⟩⟩

theorem finite_aux (hN : Tendsto N atTop atTop) {c : ℕ → ℂ} (hc : ∀ n, c n ∈ K)
    (hf : (Set.range c).Finite) : Aux N K m c := by
  obtain ⟨a, ha⟩ := (hf.image absLogHeight₁).bddAbove
  refine ⟨hc, Or.inr fun ε hε => ?_⟩
  have ht := (tendsto_natCast_atTop_atTop.comp hN).const_mul_atTop hε
  filter_upwards [ht.eventually_ge_atTop a] with n hn
  exact (ha (Set.mem_image_of_mem _ (Set.mem_range_self n))).trans hn

theorem model_of_rep (hN : Tendsto N atTop atTop) {y : I → ℕ → ℂ}
    (h : ∀ p, ApproxAt N K m y z p) : Model N K m y z := by
  intro p
  obtain ⟨J, hJ, i, c, u, hc, hu, he⟩ := h p
  exact ⟨J, hJ, i, c, u, fun j => finite_aux hN (hc j).1 (hc j).2,
    fun j => unit_aux (hu j), he⟩

theorem IsAux_rescale {u : ℕ → ℂ} (hu : IsAux m (fun n => N n) u)
    (hq : Tendsto q atTop atTop) (hle : ∀ᶠ n in atTop, N (q n) ≤ R n) :
    IsAux m (fun n => R n) (u ∘ q) := by
  rcases hu with ⟨C, hC⟩ | h
  · refine Or.inl ⟨|C|, ?_⟩
    filter_upwards [hq.eventually hC, hle] with n hn hn'
    exact ⟨hn.1, hn.2.trans (mul_le_mul (le_abs_self _) (Nat.cast_le.mpr hn')
      (Nat.cast_nonneg _) (abs_nonneg _))⟩
  · refine Or.inr fun ε hε => ?_
    filter_upwards [hq.eventually (h ε hε), hle] with n hn hn'
    exact hn.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn') hε.le)

theorem uniform_height [Finite I] {y : I → ℕ → ℂ} (h : ∀ i, HeightO N (y i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ i, absLogHeight₁ (y i n) ≤ C * N n := by
  choose c hc using h
  obtain ⟨d, hd⟩ := Finite.bddAbove_range c
  refine ⟨max 1 d, lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  filter_upwards [eventually_all.mpr hc] with n hn i
  exact (hn i).trans (mul_le_mul_of_nonneg_right
    ((hd (Set.mem_range_self i)).trans (le_max_right _ _)) (Nat.cast_nonneg _))

theorem bounded_sum {J Y Z : Type} (s : Finset J) {F : Type} [Field F]
    (f : J → MvPolynomial (Y ⊕ Z) F) (hf : ∀ j, BiBound 1 2 (f j)) :
    BiBound 1 2 (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (BiBound.const (Y := Y) (Z := Z) (D := 1) (U := 2) (0 : F))
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (hf _).add ih

/-- The heights are registered before choosing σ and A. -/
theorem model_approx {y : I → ℕ → ℂ} (hy : ∀ i n, y i n ∈ K)
    (h : Model N K m y z) {F : NumField} (hK : K ≤ F)
    {C σ A : ℝ} (hC : 0 < C) (hc : ∀ᶠ n in atTop, ∀ i, absLogHeight₁ (y i n) ≤ C * N n)
    (hs : 0 < σ) (hs' : σ ≤ 1) (hq : Tendsto q atTop atTop)
    (hqr : ∀ᶠ n in atTop, σ/2 * R n ≤ N (q n) ∧ (N (q n) : ℝ) ≤ σ * R n) :
    ApproxOn R F m I 1 C σ A (fun _ : Unit => z) := by
  obtain ⟨p, hp⟩ := exists_nat_gt (A / (σ/2))
  have hp' := ((div_lt_iff₀ (half_pos hs)).mp hp).le
  obtain ⟨J, hJ, i, c, u, hcf, huf, he⟩ := h p
  have hle : ∀ᶠ n in atTop, N (q n) ≤ R n := by
    filter_upwards [hqr] with n hn
    exact Nat.cast_le (α := ℝ) |>.mp <| hn.2.trans
      (mul_le_of_le_one_left (Nat.cast_nonneg _) hs')
  let a (n : ℕ) (j : I) : F := ⟨y j (q n), hK (hy _ _)⟩
  let b (n : ℕ) : J ⊕ J → F := Sum.elim
    (fun j => ⟨c j (q n), hK ((hcf j).1 _)⟩) (fun j => ⟨u j (q n), hK ((huf j).1 _)⟩)
  let f (j : J) : MvPolynomial (I ⊕ (J ⊕ J)) F :=
    X (.inl (i j)) * (X (.inr (.inl j)) * X (.inr (.inr j)))
  refine ⟨J ⊕ J, Unit, inferInstance, inferInstance, 2, fun _ => ⟨1, fun _ => ∑ j, f j⟩,
    fun _ => (), a, b, ?_, ?_, ?_⟩
  · intro
    exact ⟨BiBound.one, fun _ => bounded_sum _ f fun j =>
      (BiBound.left _).mul ((BiBound.right _).mul (BiBound.right _))⟩
  · rintro (j|j)
    · exact IsAux_rescale (hcf j).2 hq hle
    · exact IsAux_rescale (huf j).2 hq hle
  · filter_upwards [hq.eventually hc, hq.eventually he, hqr] with n hn hen hr
    refine ⟨fun j => (hn j).trans ?_, by simp, fun _ => ?_⟩
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hr.2 hC.le
    · simp only [map_one, IntermediateField.coe_one, div_one, map_sum, f,
        map_mul, eval_X, Sum.elim_inl, Sum.elim_inr, IntermediateField.coe_sum,
        IntermediateField.coe_mul, a, b]
      rw [norm_sub_rev]
      exact hen.trans (Real.exp_le_exp.mpr (by
        rw [neg_mul, neg_mul, neg_le_neg_iff]
        exact (mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg _)).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hr.1 (Nat.cast_nonneg _))))

end Champernowne.Old
