module

public import Champernowne.Order.Rank

/-! # Deficient intervals, single masks, and the mask of the squares -/

@[expose] public noncomputable section

namespace Champernowne
open Filter

/-- Unbounded zero intervals occur arbitrarily late. -/
def HasGaps (f : ℕ → ℤ) : Prop :=
  ∀ L m : ℕ, ∃ n ≥ m, ∀ j < L, f (n+j) = 0

variable {ι : Type} [Fintype ι]

/-- An integer combination of the mask columns and the constant column.
The block index `j` starts at zero and its length is `j+1`. -/
def maskSum (σ : ι → Mask) (d₀ : ℤ) (d : ι → ℤ) (j : ℕ) : ℤ :=
  maskPair (fun i => σ i (j+1)) d₀ d

theorem maskSum_bounded (σ : ι → Mask) (d₀ : ℤ) (d : ι → ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j, |(maskSum σ d₀ d j : ℝ)| ≤ C := by
  refine ⟨1 + |(d₀ : ℝ)| + ∑ i, |(d i : ℝ)|, by positivity, fun j => ?_⟩
  simp only [maskSum, maskPair, Int.cast_add, Int.cast_sum, Int.cast_ite, Int.cast_zero]
  refine (abs_add_le _ _).trans (add_le_add (by linarith) ?_)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum (fun i _ => by split <;> simp [abs_nonneg])

/-- The same integer vector kills the rows of intervals of arbitrarily large
length.  A nonzero coefficient is attached to an actual mask. -/
theorem failed_rank_gaps {σ : ι → Mask} (h : ¬WindowRank σ) :
    ∃ d₀ d, d ≠ 0 ∧ HasGaps (maskSum σ d₀ d) := by
  classical
  let row (j : ℕ) : ι → Bool := fun i => σ i j
  let rows (n L : ℕ) : Set (ι → Bool) := {v | ∃ j < L, v = row (n+j)}
  have hh (k : ℕ) : ∃ n > k, ¬Separates ℤ (fun j => row (n+j)) (k+1) := by
    apply frequently_atTop'.mp _ k
    exact not_eventually.mp (fun hh => h ⟨k+1, by omega, hh⟩)
  choose n hn hr using hh
  have hf : ∃ᶠ k in atTop, ∃ S : Set (ι → Bool), rows (n k) (k+1) = S :=
    Eventually.frequently (Eventually.of_forall fun k => ⟨_, rfl⟩)
  obtain ⟨S,hS⟩ := frequently_exists.mp hf
  obtain ⟨k,hk⟩ := hS.exists
  have hh' := hr k
  unfold Separates at hh'
  push Not at hh'
  obtain ⟨d₀,d,hz,hne⟩ := hh'
  have hd : d ≠ 0 := by
    intro hd
    have h₀ := hz 0 (by omega)
    have hzero : d₀ = 0 := by simpa [maskPair,hd] using h₀
    exact hne hzero hd
  refine ⟨d₀,d,hd,fun L m => ?_⟩
  obtain ⟨t,ht,ht'⟩ := frequently_atTop.mp hS (L+m)
  have hn' := hn t
  refine ⟨n t-1,by omega,fun j hj => ?_⟩
  have hv : row (n t-1+j+1) ∈ rows (n k) (k+1) := by
    rw [hk, ← ht']
    exact ⟨j, by omega, congrArg row (by omega)⟩
  obtain ⟨i,hi,hi'⟩ := hv
  change maskPair (row (n t-1+j+1)) d₀ d = 0
  rw [hi']
  exact hz i hi

/-- With one mask both orders must recur with bounded gaps. -/
theorem windowRank_single_iff (σ : Mask) :
    WindowRank (fun _ : Unit => σ) ↔ ∃ L : ℕ, 0 < L ∧
      ∀ᶠ n in atTop, ∀ a : Bool, ∃ j < L, σ (n+j) = a := by
  constructor
  · rintro ⟨L,hL,h⟩
    refine ⟨L,hL,h.mono fun n hn a => ?_⟩
    by_contra! ha
    cases a
    · have hz := hn (-1) (fun _ => 1) (by
        intro j hj
        simp [maskPair, Bool.eq_true_of_not_eq_false (ha j hj)])
      exact (by decide : (-1 : ℤ) ≠ 0) hz.1
    · have hz := hn 0 (fun _ => 1) (by
        intro j hj
        simp [maskPair, ha j hj])
      exact one_ne_zero (α := ℤ) (congrFun hz.2 ())
  · rintro ⟨L,hL,h⟩
    refine ⟨L,hL,h.mono fun n hn d₀ d hd => ?_⟩
    obtain ⟨j,hj,h₀⟩ := hn false
    obtain ⟨k,hk,h₁⟩ := hn true
    have hzero : d₀ = 0 := by simpa [maskPair,h₀] using hd j hj
    refine ⟨hzero,funext fun i => ?_⟩
    cases i
    simpa [maskPair,h₁,hzero] using hd k hk

def squareMask (j : ℕ) : Bool := by
  classical
  exact decide (∃ n : ℕ, n^2 = j)

theorem squareMask_iff (j : ℕ) : squareMask j = true ↔ ∃ n : ℕ, n^2 = j := by
  classical
  simp [squareMask]

def squareWeight (j : ℕ) : ℤ := if squareMask (j+1) then 1 else 0

theorem squareWeight_gaps : HasGaps squareWeight := by
  intro L m
  let k := L+m+1
  have h : L+m < k := by unfold k; omega
  have hk : k ≤ k^2 := Nat.le_self_pow (by decide) k
  refine ⟨k^2,by omega,fun j hj => ?_⟩
  apply ite_eq_right
  rw [squareMask_iff]
  rintro ⟨n,hn⟩
  rcases le_or_gt n k with hnk | hnk
  · have := Nat.pow_le_pow_left hnk 2
    omega
  · have := Nat.pow_le_pow_left (show k+1 ≤ n by omega) 2
    nlinarith

theorem squareWeight_frequently : ∃ᶠ j in atTop, squareWeight j ≠ 0 := by
  rw [frequently_atTop]
  intro m
  have h := Nat.le_self_pow (by decide : 2 ≠ 0) (m+1)
  refine ⟨(m+1)^2-1,by omega,?_⟩
  have hm : squareMask ((m+1)^2-1+1) = true := (squareMask_iff _).mpr ⟨m+1,by omega⟩
  simp [squareWeight,hm]

end Champernowne
