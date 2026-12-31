module

public import Champernowne.Blocks.Germs
public import Champernowne.Order.Rank

/-!
# Noncancellation for the leading coefficients

The ordered constant itself is a coordinate of the tuple. At a block of
degree one its leading coefficient is the signed bit `1 - 2 e`.
-/

@[expose] public noncomputable section
namespace Champernowne.Blocks

open Filter

variable {F : Ultrafilter ℕ} {M : ℕ → ℕ}
variable {ι : Base → Type} {I : Type} [Fintype I] {L : Type} [Field L]
variable (σ : (b : Base) → ι b → Mask)

def leading (F : Ultrafilter ℕ) (M : ℕ → ℕ) (σ : (b : Base) → ι b → Mask)
    (b : Base) (r : ℕ) (t : ℕ) (a : Label ι) : L :=
  if a.fst = b ∧ blockDegree a = r then
    (if bit F M σ a (t+1) then -1 else (r.factorial : L))
  else 0

theorem leading_mem (F : Ultrafilter ℕ) (M : ℕ → ℕ) (V : Subring L)
    (b : Base) (r : ℕ) (t : ℕ) (a : Label ι) :
    leading F M σ b r t a ∈ V := by
  unfold leading
  split
  · split
    · exact V.neg_mem V.one_mem
    · exact natCast_mem _ _
  · exact V.zero_mem

private theorem degree_one_unique (b : Base) {a : Label ι}
    (ha : a.fst = b ∧ blockDegree a = 1) (h : ¬∃ y : ι b, a = ⟨b, .inr y⟩) :
    a = ⟨b, .inl 1⟩ := by
  rcases a with ⟨c,r|y⟩
  · simp only [blockDegree] at ha
    obtain ⟨rfl,rfl⟩ := ha
    rfl
  · obtain ⟨rfl,_⟩ := ha
    exact (h ⟨y,rfl⟩).elim

private theorem degree_ne_one_unique (b : Base) {a : Label ι} {r : ℕ}
    (hr : r ≠ 1) (ha : a.fst = b ∧ blockDegree a = r) :
    a = ⟨b, .inl r⟩ := by
  rcases a with ⟨c,s|y⟩
  · simp only [blockDegree] at ha
    obtain ⟨rfl,rfl⟩ := ha
    rfl
  · exact (hr ha.2.symm).elim

variable [CharZero L] (hM : Tendsto M (F : Filter ℕ) atTop)

include hM in
private theorem signed_pairing (hs : FullRank σ) (e : I ↪ Label ι)
    (b : Base) (d : I → L) (i : I)
    (hi : (e i).fst = b ∧ blockDegree (e i) = 1) (hd : d i ≠ 0) :
    ∃ v : L, v ≠ 0 ∧ ∃ᶠ t in atTop,
      ∑ j, leading F M σ b 1 t (e j) * d j = v := by
  classical
  let m (j : I) := ∃ y : ι b, e j = ⟨b, .inr y⟩
  let y : Subtype m ↪ ι b :=
    ⟨fun j => j.property.choose, by
      intro j l h
      exact Subtype.ext (e.injective (j.property.choose_spec.trans (by
        rw [show j.property.choose = l.property.choose from h]
        exact l.property.choose_spec.symm)))⟩
  have hy (j : Subtype m) : e j.val = ⟨b, .inr (y j)⟩ := j.property.choose_spec
  let D (j : I) := if (e j).fst = b ∧ blockDegree (e j) = 1 then d j else 0
  let d' (j : Subtype m) := d j.val
  let α (j : Subtype m) := bit F M σ (e j.val)
  have hα (j : Subtype m) (t : ℕ) :
      ∀ᶠ n in (F : Filter ℕ), (σ b ∘ y) j (kBlock b (M n)+t) = α j t := by
    unfold α
    rw [hy]
    exact bit_eq F M σ ⟨b, .inr (y j)⟩ t
  have hne : (∑ j, D j) ≠ 0 ∨ d' ≠ 0 := by
    by_cases h : d' = 0
    · left
      have hz (j) (hj : m j) : d j = 0 := congrFun h ⟨j,hj⟩
      have hi' := degree_one_unique b hi (fun h' => hd (hz i h'))
      rw [Finset.sum_eq_single i]
      · simpa [D, hi] using hd
      · intro j _ hj
        unfold D
        split
        · rename_i hD
          by_cases hm : m j
          · exact hz j hm
          · exact (hj (e.injective ((degree_one_unique b hD hm).trans hi'.symm))).elim
        · rfl
      · simp
    · exact Or.inr h
  obtain ⟨v,hv,h⟩ := windowRank_pairing (hs b (Subtype m) y)
    ((kBlock_tendsto b).comp hM) hα hne
  refine ⟨v, hv, h.mono fun t ht => ?_⟩
  let G (j : I) := if m j ∧ bit F M σ (e j) (t+1) = true then d j else 0
  have hg : (∑ j : Subtype m, if α j (t+1) then d' j else 0) = ∑ j, G j := by
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
    · intro j hj
      have hj' : ¬m j := fun h => hj ⟨⟨j,h⟩,rfl⟩
      simp [G, hj']
    · intro j
      simp [G, show m j.val from j.property, α, d']
  rw [hg, Finset.mul_sum, ← Finset.sum_sub_distrib] at ht
  refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) ht
  by_cases hm : m j
  · obtain ⟨x,hx⟩ := hm
    simp only [leading, D, G, show m j from ⟨x,hx⟩, hx, blockDegree, and_self,
      true_and, ite_true, Nat.factorial_one, Nat.cast_one]
    split <;> ring
  · unfold D G leading
    by_cases hj : (e j).fst = b ∧ blockDegree (e j) = 1
    · rw [degree_one_unique b hj hm]
      simp [hm, blockDegree]
    · simp [hm, hj]

include hM in
theorem leading_pairing (hs : FullRank σ) (e : I ↪ Label ι)
    (b : Base) (r : ℕ) (d : I → L) (i : I)
    (hi : (e i).fst = b ∧ blockDegree (e i) = r) (hd : d i ≠ 0) :
    ∃ v : L, v ≠ 0 ∧ ∃ᶠ t in atTop,
      ∑ j, leading F M σ b r t (e j) * d j = v := by
  classical
  by_cases hr : r = 1
  · subst r
    exact signed_pairing σ hM hs e b d i hi hd
  refine ⟨(r.factorial : L)*d i, mul_ne_zero
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hd, ?_⟩
  apply Eventually.frequently
  filter_upwards with t
  rw [Finset.sum_eq_single i]
  · simp [degree_ne_one_unique b hr hi, leading, blockDegree]
  · intro j _ hj
    have h : ¬((e j).fst = b ∧ blockDegree (e j) = r) := fun he =>
      hj (e.injective ((degree_ne_one_unique b hr he).trans (degree_ne_one_unique b hr hi).symm))
    simp [leading, h]
  · simp

end Champernowne.Blocks
