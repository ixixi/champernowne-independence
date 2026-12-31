module

public import Champernowne.Transfer.Estimate

/-!
# Simultaneous formal and numerical approximation

At each real precision we compare a numerical germ and the formal vector
using a single finite list of terms.  Choosing different lists at higher
precisions is allowed.  Multiplying by a tail requires extra precision if
some weights are negative.
-/

@[expose] public noncomputable section

namespace Champernowne.Transfer

open Filter HahnSeries

variable {F : Ultrafilter ℕ} {K : NumField} {Γ I : Type} [AddCommGroup Γ]
variable {N : ℕ → ℕ} {P : UnitFrame K (SeqField F K) Γ}
variable {x y : SeqField F ℂ} {s t : HahnSeries ℝ (SeqField F K)}

theorem uniform_bound {A : Type} [Finite A] {p : A → ℝ → Prop}
    (h : ∀ i, ∃ b, p i b) (hm : ∀ i a b, p i a → b ≤ a → p i b) :
    ∃ b, ∀ i, p i b := by
  choose a ha using h
  obtain ⟨b, hb⟩ := (Set.finite_range a).bddBelow
  exact ⟨b, fun i => hm i (a i) b (ha i) (hb (Set.mem_range_self i))⟩

/-- Finite approximations to a single tail. -/
def Realizes (N : ℕ → ℕ) (P : UnitFrame K (SeqField F K) Γ)
    (x : SeqField F ℂ) (s : HahnSeries ℝ (SeqField F K)) : Prop :=
  (∃ b, Rate N b x) ∧ ∀ a : ℝ, ∃ u t, Fraction P u t ∧
    Rate N a (x - toComplexSeq F K u) ∧ Agree a s t

variable [Fintype I] {α : I → SeqField F ℂ}
variable {B D : I → HahnSeries ℝ (SeqField F K)}

/-- A simultaneous expansion in the fixed rows `α`. -/
def Expansion (N : ℕ → ℕ) (P : UnitFrame K (SeqField F K) Γ)
    (α : I → SeqField F ℂ) (x : SeqField F ℂ) (B : I → HahnSeries ℝ (SeqField F K)) : Prop :=
  (∃ b, Rate N b x) ∧ ∀ a : ℝ, ∃ (u : I → SeqField F K) (t : I → HahnSeries ℝ (SeqField F K)),
    (∀ i, Fraction P (u i) (t i)) ∧ Rate N a (x - pair α u) ∧ ∀ i, Agree a (B i) (t i)

variable (hN : Tendsto N (F : Filter ℕ) atTop)

namespace Expansion

theorem finite (h : Expansion N P α x B) (i : I) (a : ℝ) :
    {r | (B i).coeff r ≠ 0 ∧ r < a}.Finite := by
  apply finite_below
  intro r
  obtain ⟨u, t, hf, -, he⟩ := h.2 r
  exact ⟨t i, (hf i).finite, he i⟩

theorem zero : Expansion N P α 0 0 := by
  refine ⟨⟨0, Rate.zero⟩, fun a => ⟨0, 0, fun _ => Fraction.zero, ?_, fun _ => Agree.refl _ _⟩⟩
  rw [pair_zero, sub_zero]
  exact Rate.zero

include hN

theorem add (h : Expansion N P α x B) (k : Expansion N P α y D) :
    Expansion N P α (x+y) (B+D) := by
  obtain ⟨a, ha⟩ := h.1
  obtain ⟨b, hb⟩ := k.1
  refine ⟨⟨min a b, (ha.mono (min_le_left ..)).add hN (hb.mono (min_le_right ..))⟩, ?_⟩
  intro r
  obtain ⟨u, t, hf, hx, ht⟩ := h.2 r
  obtain ⟨v, z, hg, hy, hz⟩ := k.2 r
  refine ⟨u+v, t+z, fun i => (hf i).add (hg i), ?_, fun i => (ht i).add (hz i)⟩
  rw [pair_add, add_sub_add_comm]
  exact hx.add hN hy

theorem sum {J : Type} {u : Finset J} {f : J → SeqField F ℂ}
    {g : J → I → HahnSeries ℝ (SeqField F K)}
    (h : ∀ j ∈ u, Expansion N P α (f j) (g j)) :
    Expansion N P α (∑ j ∈ u, f j) (∑ j ∈ u, g j) := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | @insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add hN
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The cutoffs are chosen using a common lower bound, including negative
weights in the coefficient vector. -/
theorem mul (h : Expansion N P α x B) (k : Realizes N P y s) :
    Expansion N P α (x*y) (fun i => B i * s) := by
  obtain ⟨a, ha⟩ := h.1
  obtain ⟨b, hb⟩ := k.1
  obtain ⟨c, hc⟩ := Agree.bound s
  obtain ⟨d, hd⟩ := uniform_bound (p := fun i d => Agree d (B i) 0)
    (fun i => Agree.bound (B i)) (fun _ _ _ hx hle => hx.mono hle)
  refine ⟨⟨a+b, ha.mul hb⟩, ?_⟩
  intro r
  let p := max (max a d) (max (r-b) (r-c))
  let q := max (r-a) (r-d)
  obtain ⟨u, t, hf, hx, ht⟩ := h.2 p
  obtain ⟨v, z, hg, hy, hz⟩ := k.2 q
  have hp : a ≤ p ∧ d ≤ p ∧ r-b ≤ p ∧ r-c ≤ p :=
    ⟨le_max_of_le_left (le_max_left ..), le_max_of_le_left (le_max_right ..),
      le_max_of_le_right (le_max_left ..), le_max_of_le_right (le_max_right ..)⟩
  have hq : r-a ≤ q ∧ r-d ≤ q := ⟨le_max_left .., le_max_right ..⟩
  refine ⟨fun i => u i * v, fun i => t i * z, fun i => (hf i).mul hg, ?_, ?_⟩
  · have hu : Rate N a (pair α u) := by
      simpa using ha.sub hN (hx.mono hp.1)
    rw [pair_mul, show x*y - pair α u * toComplexSeq F K v =
      (x - pair α u) * y + pair α u * (y - toComplexSeq F K v) by ring]
    exact ((hx.mul hb).mono (by linarith [hp.2.2.1])).add hN
      ((hu.mul hy).mono (by linarith [hq.1]))
  · intro i
    have ht0 : Agree d (t i) 0 := ((ht i).symm.mono hp.2.1).trans (hd i)
    exact (((ht i).mul_right hc).mono (by linarith [hp.2.2.2])).trans
      ((hz.mul_left ht0).mono (by linarith [hq.2]))

/-- Uniformity in the support rules out the loss of a fixed nonzero tag. -/
theorem eq_zero_of_negligible {C : ℝ} (hw : UnitRates N P) (hu : Upper N P α C)
    (h : Expansion N P α x B) (hx : Negligible N x) : B = 0 := by
  funext i
  apply Agree.eq_of_all
  intro r
  let a := max r (r+C)
  obtain ⟨u, t, hf, he, ht⟩ := h.2 a
  have hp : Rate N a (pair α u) := by simpa using (hx a).sub hN he
  exact ((ht i).mono (le_max_left _ _)).trans
    ((hu.fraction hN hw hf hp i).mono (le_sub_iff_add_le.mpr
      (by linarith [show r+C ≤ a from le_max_right _ _])))

/-- Reverse implication, used to prove survival of a translated coefficient. -/
theorem negligible_of_eq_zero {b : ℝ} (hw : UnitRates N P)
    (hu : Upper N P (fun _ : Unit => (1 : SeqField F ℂ)) 0) (hα : ∀ i, Rate N b (α i))
    (h : Expansion N P α x B) (hb : B = 0) : Negligible N x := by
  subst B
  intro r
  let a := max r (r-b)
  obtain ⟨u, t, hf, he, ht⟩ := h.2 a
  have hp : Rate N r (pair α u) := by
    apply Rate.sum hN
    intro i _
    exact ((hα i).mul ((hf i).rate hN hw hu (ht i).symm)).mono
      (by linarith [show r-b ≤ a from le_max_right _ _])
  simpa using (he.mono (show r ≤ a from le_max_left _ _)).add hN hp

end Expansion

namespace Realizes

theorem expansion_iff : Realizes N P x s ↔
    Expansion N P (fun _ : Unit => (1 : SeqField F ℂ)) x (fun _ => s) := by
  constructor
  · rintro ⟨h, he⟩
    refine ⟨h, fun a => ?_⟩
    obtain ⟨u, t, hf, hu, ht⟩ := he a
    exact ⟨fun _ => u, fun _ => t, fun _ => hf, by simpa [pair] using hu, fun _ => ht⟩
  · rintro ⟨h, he⟩
    refine ⟨h, fun a => ?_⟩
    obtain ⟨u, t, hf, hu, ht⟩ := he a
    exact ⟨u (), t (), hf (), by simpa [pair] using hu, ht ()⟩

include hN

theorem one : Realizes N P 1 1 := by
  refine ⟨⟨0, Rate.one hN⟩, fun _ => ⟨1, 1, Fraction.one, ?_, Agree.refl _ _⟩⟩
  rw [map_one, sub_self]
  exact Rate.zero

theorem mul (h : Realizes N P x s) (k : Realizes N P y t) : Realizes N P (x*y) (s*t) :=
  expansion_iff.mpr ((expansion_iff.mp h).mul hN k)

theorem prod {J : Type} {u : Finset J} {f : J → SeqField F ℂ}
    {g : J → HahnSeries ℝ (SeqField F K)}
    (h : ∀ j ∈ u, Realizes N P (f j) (g j)) :
    Realizes N P (∏ j ∈ u, f j) (∏ j ∈ u, g j) := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact one hN
  | @insert a u ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul hN
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem pow (h : Realizes N P x s) (a : ℕ) : Realizes N P (x^a) (s^a) := by
  induction a with
  | zero => rw [pow_zero, pow_zero]; exact one hN
  | succ a ih => rw [pow_succ, pow_succ]; exact ih.mul hN h

end Realizes
end Champernowne.Transfer
