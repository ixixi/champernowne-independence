module

public import Champernowne.Core.Basic

/-!
# Window rank for arbitrary families of binary masks

The annihilator formulation of (13) uses integer coefficients.  Clearing
denominators and testing against the algebraic dual gives the same test over
every field of characteristic zero, also after a simultaneous filter limit.
-/

@[expose] public noncomputable section

namespace Champernowne

open Filter

variable {ι : Type} [Fintype ι]

/-- Dot product with a binary row augmented by an initial one. -/
def maskPair {K : Type*} [AddCommMonoid K] (v : ι → Bool) (d₀ : K) (d : ι → K) : K :=
  d₀ + ∑ i, if v i then d i else 0

/-- The given rows have trivial annihilator over the specified ring. -/
def Separates (K : Type*) [AddCommMonoid K] (v : ℕ → ι → Bool) (L : ℕ) : Prop :=
  ∀ (d₀ : K) (d : ι → K), (∀ j < L, maskPair (v j) d₀ d = 0) → d₀ = 0 ∧ d = 0

/-- Rank condition (13) on one finite selection of labels. -/
def WindowRank (σ : ι → Mask) : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∀ᶠ n in atTop, Separates ℤ (fun j i => σ i (n+j)) L

/-- The hypothesis ranges over labelled selections, even for repeated masks. -/
def FullRank {I : Base → Type} (σ : (b : Base) → I b → Mask) : Prop :=
  ∀ (b : Base) (J : Type) [Fintype J] (e : J ↪ I b), WindowRank (σ b ∘ e)

/-- Simultaneous clearing of the denominators of a finite tuple. -/
theorem clearRatTuple (a : ι → ℚ) :
    ∃ (q : ℤ) (_ : q ≠ 0) (z : ι → ℤ), ∀ i, (z i : ℚ) = q * a i := by
  obtain ⟨q, hq⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) a
  have h : ∀ i, ∃ z : ℤ, (z : ℚ) = (q.val : ℚ) * a i := by
    intro i
    obtain ⟨z, hz⟩ := hq i
    exact ⟨z, by simpa [zsmul_eq_mul] using hz⟩
  choose z hz using h
  exact ⟨q.val, mem_nonZeroDivisors_iff_ne_zero.mp q.property, z, hz⟩

variable {v : ℕ → ι → Bool} {L : ℕ}

theorem Separates.rat (h : Separates ℤ v L) : Separates ℚ v L := by
  classical
  intro d₀ d hd
  obtain ⟨q, hq, z, hz⟩ := clearRatTuple (fun i : Option ι => i.elim d₀ d)
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hz₀ : (z none : ℚ) = q * d₀ := hz none
  have hz' (i) : (z (some i) : ℚ) = q * d i := hz (some i)
  have hzero : ∀ j < L, maskPair (v j) (z none) (fun i => z (some i)) = 0 := by
    intro j hj
    apply (Int.cast_eq_zero (α := ℚ)).mp
    simpa [maskPair, hz₀, hz', mul_add, Finset.mul_sum, mul_ite] using
      congrArg ((q : ℚ) * ·) (hd j hj)
  obtain ⟨h₀, h₁⟩ := h _ _ hzero
  refine ⟨(mul_eq_zero.mp (hz₀.symm.trans (by simp [h₀]))).resolve_left hq', ?_⟩
  funext i
  have hi : z (some i) = 0 := congrFun h₁ i
  exact (mul_eq_zero.mp ((hz' i).symm.trans (by simp [hi]))).resolve_left hq'

theorem Separates.extend (h : Separates ℤ v L) (K : Type*) [Field K] [CharZero K] :
    Separates K v L := by
  intro d₀ d hd
  have hh (f : Module.Dual ℚ K) : f d₀ = 0 ∧ (fun i => f (d i)) = 0 := by
    apply h.rat
    intro j hj
    simpa [maskPair, apply_ite f] using congrArg f (hd j hj)
  refine ⟨(Module.forall_dual_apply_eq_zero_iff ℚ _).mp (fun f => (hh f).1), ?_⟩
  funext i
  exact (Module.forall_dual_apply_eq_zero_iff ℚ _).mp (fun f => congrFun (hh f).2 i)

theorem separates_int_iff_rat : Separates ℤ v L ↔ Separates ℚ v L := by
  refine ⟨Separates.rat, fun h d₀ d hd => ?_⟩
  obtain ⟨h₀, h₁⟩ := h d₀ (fun i => d i) (by
    intro j hj
    simpa [maskPair] using congrArg (Int.cast (R := ℚ)) (hd j hj))
  refine ⟨Int.cast_eq_zero.mp h₀, ?_⟩
  funext i
  exact (Int.cast_eq_zero (α := ℚ)).mp (congrFun h₁ i)

variable {σ : ι → Mask} {F : Filter ℕ} [F.NeBot] {s : ℕ → ℕ} {e : ι → Mask}

/-- No interval in a simultaneous limit of late translates loses rank. -/
theorem WindowRank.limit (hr : WindowRank σ) (hs : Tendsto s F atTop)
    (he : ∀ i t, ∀ᶠ n in F, σ i (s n+t) = e i t) :
    ∃ L : ℕ, 0 < L ∧ ∀ m, Separates ℤ (fun j i => e i (m+j)) L := by
  obtain ⟨L, hL, h⟩ := hr
  refine ⟨L, hL, fun m => ?_⟩
  have h₁ : ∀ᶠ n in F, Separates ℤ (fun j i => σ i (s n+m+j)) L :=
    (tendsto_atTop_mono (fun n => Nat.le_add_right (s n) m) hs).eventually h
  have h₂ : ∀ᶠ n in F, ∀ (j : Fin L) i, σ i (s n+(m+j.val)) = e i (m+j.val) :=
    eventually_all.mpr fun j => eventually_all.mpr fun i => he i (m+j.val)
  obtain ⟨n, hsn, hne⟩ := (h₁.and h₂).exists
  intro d₀ d hd
  apply hsn
  intro j hj
  have hv : (fun i => σ i (s n+m+j)) = fun i => e i (m+j) := by
    funext i
    rw [Nat.add_assoc]
    exact hne ⟨j,hj⟩ i
  change maskPair (fun i => σ i (s n+m+j)) d₀ d = 0
  rw [hv]
  exact hd j hj

/-- The same nonzero leading expression in (8a) occurs arbitrarily late. -/
theorem windowRank_pairing (hr : WindowRank σ) (hs : Tendsto s F atTop)
    (he : ∀ i t, ∀ᶠ n in F, σ i (s n+t) = e i t)
    {K : Type*} [Field K] [CharZero K] {d₀ : K} {d : ι → K}
    (hd : d₀ ≠ 0 ∨ d ≠ 0) :
    ∃ v : K, v ≠ 0 ∧ ∃ᶠ t in atTop, d₀ - 2 * ∑ i, (if e i (t+1) then d i else 0) = v := by
  classical
  obtain ⟨L, _, h⟩ := hr.limit hs he
  let P : (ι → Bool) → K := fun v => d₀ - 2 * ∑ i, if v i then d i else 0
  have hfreq : ∃ᶠ t in atTop, P (fun i => e i (t+1)) ≠ 0 := by
    rw [frequently_atTop]
    intro m
    by_contra! hz
    have hp : ∀ j < L, maskPair (fun i => e i (m+1+j)) d₀ (fun i => -(2 * d i)) = 0 := by
      intro j _
      simpa [P, maskPair, Nat.add_right_comm m 1 j, Finset.mul_sum,
        mul_ite, sub_eq_add_neg, ← Finset.sum_neg_distrib, neg_ite] using
        hz (m+j) (by omega)
    obtain ⟨h₀,h₁⟩ := (h (m+1)).extend K d₀ _ hp
    refine hd.elim (fun H => H h₀) (fun H => H ?_)
    funext i
    simpa using congrFun h₁ i
  have hex : ∃ᶠ t in atTop, ∃ v : ι → Bool, P v ≠ 0 ∧ P (fun i => e i (t+1)) = P v :=
    hfreq.mono fun t ht => ⟨_, ht, rfl⟩
  obtain ⟨v, hv⟩ := frequently_exists.mp hex
  exact ⟨P v, hv.exists.choose_spec.1, hv.mono fun _ ht => ht.2⟩

end Champernowne
