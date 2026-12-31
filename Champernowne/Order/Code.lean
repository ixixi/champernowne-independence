module

public import Champernowne.Order.Rank

/-! # The binary prefix masks -/

@[expose] public noncomputable section
namespace Champernowne

open Filter

/-- The binary expansion starts with a one and then reads the first `l` bits of `x`. -/
def prefixCode (x : ℕ → Bool) : ℕ → ℕ
  | 0 => 1
  | l + 1 => 2 * prefixCode x l + (x l).toNat

theorem prefixCode_pos (x : ℕ → Bool) (l : ℕ) : 0 < prefixCode x l := by
  induction l <;> simp only [prefixCode] <;> omega

theorem prefixCode_injective {x y : ℕ → Bool} {l m : ℕ}
    (h : prefixCode x l = prefixCode y m) : l = m ∧ ∀ j < l, x j = y j := by
  induction l generalizing m with
  | zero =>
    cases m with
    | zero => simp
    | succ m =>
      have := prefixCode_pos y m
      simp only [prefixCode] at h
      omega
  | succ l ih =>
    cases m with
    | zero =>
      have := prefixCode_pos x l
      simp only [prefixCode] at h
      omega
    | succ m =>
      simp only [prefixCode] at h
      have hp : prefixCode x l = prefixCode y m ∧ x l = y m := by
        cases hx : x l <;> cases hy : y m <;> simp [hx, hy] at h ⊢ <;> omega
      obtain ⟨rfl, hxy⟩ := ih hp.1
      refine ⟨rfl, fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
      · exact hxy _ hj
      · exact hp.2

/-- The empty prefix is excluded. -/
def codeMask (x : ℕ → Bool) (j : ℕ) : Bool := by
  classical
  exact decide (∃ l : ℕ, 0 < l ∧ prefixCode x l = padicValNat 2 j)

theorem codeMask_iff (x : ℕ → Bool) (j : ℕ) :
    codeMask x j = true ↔ ∃ l : ℕ, 0 < l ∧ prefixCode x l = padicValNat 2 j := by
  classical
  simp [codeMask]

private theorem progression_val (e k : ℕ) :
    padicValNat 2 (2^e + 2^(e+1)*k) = e := by
  rw [show 2^e + 2^(e+1)*k = 2^e * (1 + 2*k) by ring,
      padicValNat.mul (by positivity) (by omega), padicValNat.pow,
      padicValNat.self (by decide), padicValNat.eq_zero_of_not_dvd (by omega)]
  simp

theorem codeMask_odd (x : ℕ → Bool) (k : ℕ) : codeMask x (1 + 2*k) = false := by
  rw [Bool.eq_false_iff, ne_eq, codeMask_iff, padicValNat.eq_zero_of_not_dvd (by omega)]
  rintro ⟨l, _, hl⟩
  exact (prefixCode_pos x l).ne' hl

variable {ι : Type} [Fintype ι] (x : ι ↪ (ℕ → Bool))

theorem codeMask_singleton (i : ι) :
    ∃ e : ℕ, ∀ k j, codeMask (x j) (2^e + 2^(e+1)*k) = true ↔ j = i := by
  have hdiff : ∀ᶠ l in atTop, ∀ j, (∀ t < l, x j t = x i t) → j = i := by
    apply eventually_all.mpr
    intro j
    by_cases h : j = i
    · exact Eventually.of_forall fun _ _ => h
    obtain ⟨t, ht⟩ := Function.ne_iff.mp (x.injective.ne h)
    exact (eventually_gt_atTop t).mono fun _ hl hji => False.elim (ht (hji t hl))
  obtain ⟨l, hl, hu⟩ := ((eventually_gt_atTop 0).and hdiff).exists
  refine ⟨prefixCode (x i) l, fun k j => ?_⟩
  rw [codeMask_iff, progression_val]
  constructor
  · rintro ⟨m, _, hm⟩
    obtain ⟨rfl, hp⟩ := prefixCode_injective hm
    exact hu j hp
  · rintro rfl
    exact ⟨l, hl, rfl⟩

private theorem progression_gap (e n : ℕ) :
    ∃ j < 2^(e+1) + 2^e + 1, ∃ k, n+j = 2^e + 2^(e+1)*k := by
  let p := 2^(e+1)
  have hp : 0 < p := by unfold p; positivity
  let k := n / p + 1
  have hk : p * k = p * (n / p) + p := by unfold k; ring
  have h₁ := Nat.mod_add_div n p
  have h₂ := Nat.mod_lt n hp
  refine ⟨2^e+p*k-n, ?_, k, ?_⟩ <;> unfold p at * <;> omega

/-- All-zero and singleton rows have a common bound for their gaps. -/
theorem codeMask_patterns :
    ∃ L : ℕ, 0 < L ∧ ∀ n : ℕ,
      (∃ j < L, ∀ i, codeMask (x i) (n+j) = false) ∧
      ∀ i, ∃ j < L, ∀ i', codeMask (x i') (n+j) = true ↔ i' = i := by
  choose e he using codeMask_singleton x
  have hL : ∀ᶠ L in atTop, ∀ i, 2^(e i+1) + 2^(e i) + 1 ≤ L :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨L,hL₀,hL⟩ := ((eventually_ge_atTop (4 : ℕ)).and hL).exists
  refine ⟨L, by omega, fun n => ⟨?_, fun i => ?_⟩⟩
  · obtain ⟨j,hj,k,hk⟩ := progression_gap 0 n
    refine ⟨j, by norm_num at hj; omega, fun i => ?_⟩
    rw [hk]
    simpa using codeMask_odd (x i) k
  · obtain ⟨j,hj,k,hk⟩ := progression_gap (e i) n
    refine ⟨j, lt_of_lt_of_le hj (hL i), fun i' => ?_⟩
    rw [hk]
    exact he i k i'

theorem codeMask_windowRank : WindowRank (codeMask ∘ x) := by
  classical
  obtain ⟨L,hL,h⟩ := codeMask_patterns x
  refine ⟨L,hL,Eventually.of_forall fun n d₀ d hd => ?_⟩
  obtain ⟨⟨j,hj,h₀⟩,h₁⟩ := h n
  have hd₀ : d₀ = 0 := by simpa [maskPair,h₀] using hd j hj
  refine ⟨hd₀, ?_⟩
  funext i
  obtain ⟨a,ha,hv⟩ := h₁ i
  simpa [maskPair,hd₀,hv] using hd a ha

theorem codeMask_fullRank : FullRank (I := fun _ => ℕ → Bool) (fun _ => codeMask) :=
  fun _ _ _ x => codeMask_windowRank x

/-- Every simultaneous limit retains both kinds of row with the same gap bound. -/
theorem codeMask_limit_patterns {F : Filter ℕ} [F.NeBot] {s : ℕ → ℕ} {e : ι → Mask}
    (he : ∀ i t, ∀ᶠ n in F, codeMask (x i) (s n+t) = e i t) :
    ∃ L : ℕ, 0 < L ∧ ∀ m : ℕ, (∃ j < L, ∀ i, e i (m+j) = false) ∧
      ∀ i, ∃ j < L, ∀ i', e i' (m+j) = true ↔ i' = i := by
  obtain ⟨L,hL,h⟩ := codeMask_patterns x
  refine ⟨L,hL,fun m => ?_⟩
  have hv : ∀ᶠ n in F, ∀ (j : Fin L) i, codeMask (x i) (s n+(m+j.val)) = e i (m+j.val) :=
    eventually_all.mpr fun j => eventually_all.mpr fun i => he i (m+j.val)
  obtain ⟨n,hn⟩ := hv.exists
  obtain ⟨⟨j,hj,h₀⟩,h₁⟩ := h (s n+m)
  refine ⟨⟨j,hj,fun i => ?_⟩,fun i => ?_⟩
  · exact (hn ⟨j,hj⟩ i).symm.trans (by simpa only [Nat.add_assoc] using h₀ i)
  · obtain ⟨k,hk,h'⟩ := h₁ i
    refine ⟨k,hk,fun i' => ?_⟩
    rw [← show codeMask (x i') (s n+(m+k)) = e i' (m+k) from hn ⟨k,hk⟩ i']
    simpa only [Nat.add_assoc] using h' i'

end Champernowne
