module

public import Champernowne.Values.System
public import Champernowne.Core.Scale

/-! # Growth of the row obtained by regular iteration -/

@[expose] public noncomputable section

namespace Champernowne.Mahler

open OrbitProof Polynomial Filter Topology Finset NumberField
open OAI.NumberTheory.Transcendence.Arith

/-- Uniform height of a fixed polynomial evaluated on geometric powers. -/
theorem poly_height (P : k[X]) (a : k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m → height (P.eval (a^m)) ≤ C * m := by
  let s := range (P.natDegree + 1)
  let c (i : ℕ) := height (P.coeff i) + i * height a
  refine ⟨Real.log s.card + ∑ i ∈ s, c i, add_nonneg (Real.log_natCast_nonneg _)
    (sum_nonneg fun i _ => add_nonneg (height_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
      (height_nonneg _))), ?_⟩
  intro m hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [eval_eq_sum_range]
  apply (height_sum_le s _).trans
  rw [add_mul, sum_mul]
  refine add_le_add (le_mul_of_one_le_right (Real.log_natCast_nonneg _) hm') ?_
  apply sum_le_sum
  intro i _
  apply (height_mul_le _ _).trans
  rw [height_pow, height_pow]
  unfold c
  rw [add_mul, mul_comm (m : ℝ), ← mul_assoc (i : ℝ)]
  exact add_le_add (le_mul_of_one_le_right (height_nonneg _) hm') le_rfl

variable {I : Type} [Fintype I]

theorem row_step (y : I → k) (M : I → I → k) :
    affineHeight (fun j => ∑ i, y i * M i j) ≤
      Real.log (Fintype.card I) + (affineHeight y + affineHeight (Function.uncurry M)) := by
  apply (affineHeight_sum_le_joint (x := fun j i => y i * M i j) (Set.finite_range _) univ).trans
  rw [card_univ]
  apply add_le_add le_rfl
  exact (affineHeight_mul_le (Set.finite_range (fun z : I × I => y z.2))
    (Set.finite_range (fun z : I × I => M z.2 z.1))).trans
      (add_le_add (affineHeight_comp_le (Set.finite_range y) Prod.snd)
        (affineHeight_comp_le (Set.finite_range (Function.uncurry M)) Prod.swap))

namespace System

variable (A : System I) (a : k) (q : ℕ)

def matrix (m : ℕ) (i j : I) : k :=
  (A.num i j).eval (a^m) / A.den.eval (a^m)

theorem matrix_height :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
      Real.log (Fintype.card I) + affineHeight (Function.uncurry (A.matrix a m)) ≤ C * m := by
  obtain ⟨D, hD, hd⟩ := poly_height A.den a
  choose B hB hb using fun p : I × I => poly_height (A.num p.1 p.2) a
  refine ⟨Real.log (Fintype.card I) + ∑ p, (B p + D), add_nonneg (Real.log_natCast_nonneg _)
    (sum_nonneg fun p _ => add_nonneg (hB p) hD), ?_⟩
  intro m hm
  rw [add_mul, sum_mul]
  refine add_le_add (le_mul_of_one_le_right (Real.log_natCast_nonneg _) (by exact_mod_cast hm))
    ((affineHeight_le_sum _).trans ?_)
  apply sum_le_sum
  intro p _
  rw [add_mul]
  exact (height_div_le _ _).trans (add_le_add (hb p _ hm) (hd _ hm))

def row (i : I) : ℕ → I → k
  | 0 => by
    classical
    exact fun j => if i = j then 1 else 0
  | n+1 => fun j => ∑ l, row i n l * A.matrix a (q^n) l j

theorem row_height (hq : 2 ≤ q) (i : I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, affineHeight (A.row a q i t) ≤ C * (q^t : ℕ) := by
  obtain ⟨C, hC, h⟩ := A.matrix_height a
  let B := C + affineHeight (A.row a q i 0)
  have hB : C ≤ B := le_add_of_nonneg_right (affineHeight_nonneg _)
  refine ⟨B, hC.trans hB, ?_⟩
  intro t
  induction t with
  | zero => simpa only [pow_zero, Nat.cast_one, mul_one] using
      (le_add_of_nonneg_left hC : affineHeight (A.row a q i 0) ≤ B)
  | succ t ih =>
    rw [row]
    apply (row_step _ _).trans
    have ht := h (q^t) (Nat.one_le_pow _ _ (by omega))
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hc : 0 ≤ B := hC.trans hB
    rw [pow_succ, Nat.cast_mul, ← mul_assoc]
    exact le_trans (by linarith only [ih, ht,
      mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (α := ℝ) (q^t))] :
      _ ≤ B * (q^t : ℕ) * 2) (mul_le_mul_of_nonneg_left hq' (by positivity))

theorem coe_eval (P : k[X]) (a : k) :
    algebraMap k ℂ (P.eval a) = aeval (a : ℂ) P :=
  (eval₂_at_apply (p := P) (algebraMap k ℂ) a).symm

omit [Fintype I] in
theorem coe_matrix (m : ℕ) (i j : I) :
    (A.matrix a m i j : ℂ) = aeval ((a : ℂ)^m) (A.num i j) / aeval ((a : ℂ)^m) A.den := by
  change algebraMap k ℂ ((A.num i j).eval (a^m) / A.den.eval (a^m)) = _
  rw [map_div₀, show algebraMap k ℂ ((A.num i j).eval (a^m)) = _ from coe_eval _ _,
    show algebraMap k ℂ (A.den.eval (a^m)) = _ from coe_eval _ _]
  rfl

theorem row_eq (U : I → ℂ → ℂ)
    (h : ∀ t : ℕ, A.Law U q ((a : ℂ) ^ (q ^ t)))
    (hd : ∀ t : ℕ, aeval ((a : ℂ) ^ (q ^ t)) A.den ≠ 0)
    (i : I) (t : ℕ) :
    U i a = ∑ j, (A.row a q i t j : ℂ) * U j ((a : ℂ) ^ (q ^ t)) := by
  classical
  induction t with
  | zero => simp [row, apply_ite (Subtype.val : k → ℂ), ite_mul]
  | succ t ih =>
    have hx (j : I) : U j ((a : ℂ) ^ (q ^ t)) =
        ∑ l, (A.matrix a (q^t) j l : ℂ) * U l ((a : ℂ) ^ (q ^ (t+1))) := by
      apply mul_left_cancel₀ (hd t)
      rw [h t j, mul_sum]
      apply sum_congr rfl
      intro l _
      rw [coe_matrix, ← mul_assoc, mul_div_cancel₀ _ (hd t), pow_succ q t, pow_mul]
    rw [ih]
    simp only [hx, row, IntermediateField.coe_sum, IntermediateField.coe_mul, mul_sum, sum_mul]
    rw [sum_comm]
    simp only [mul_assoc]

theorem row_mem :
    ∀ᶠ s : Finset k in atTop, ∀ (i : I) (t : ℕ) (j : I), (A.row a q i t j : ℂ) ∈ fieldOf s := by
  have hn : ∀ᶠ s : Finset k in atTop, ∀ i j n, ((A.num i j).coeff n : ℂ) ∈ fieldOf s :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_poly _
  filter_upwards [eventually_mem a.property, eventually_poly A.den, hn] with s ha hd hN i t j
  let S := (fieldOf s).toSubfield.toSubring
  induction t generalizing j with
  | zero =>
    classical
    simp [row, apply_ite (Subtype.val : k → ℂ)]
    split <;> simp
  | succ t ih =>
    rw [row, IntermediateField.coe_sum]
    apply (fieldOf s).sum_mem
    intro l _
    rw [IntermediateField.coe_mul, coe_matrix]
    exact (fieldOf s).mul_mem (ih _) ((fieldOf s).div_mem
      (poly_mem (S := S) (hN _ _) (S.pow_mem ha _)) (poly_mem hd (S.pow_mem ha _)))

theorem scaled_height (hq : 2 ≤ q) (i j : I) :
    HeightO id (fun n => (A.row a q i (Nat.log q n) j : ℂ)) := by
  obtain ⟨C, hC, h⟩ := A.row_height a q hq i
  refine ⟨C, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  let x := A.row a q i (Nat.log q n) j
  have hx : IsIntegral ℚ (x : ℂ) := (mem_algebraicClosure_iff.mp x.property).isIntegral
  rw [absLogHeight_eq _ hx, show height (x : ℂ) = height x from height_map (algebraMap k ℂ) x]
  apply (height_le_affineHeight (Set.finite_range (A.row a q i (Nat.log q n))) j).trans
  exact (h _).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.pow_log_le_self q hn.ne')) hC)

end System
end Champernowne.Mahler
