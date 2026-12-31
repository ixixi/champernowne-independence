module

public import Champernowne.Digits.Consequences

/-! # Separate sequences of good prefix lengths give no field restriction -/

@[expose] public noncomputable section
namespace Champernowne.Digits
open Filter Finset OrbitProof
open scoped Classical

variable {α : Type}

theorem complexity_of_gap (v : ℕ → α) {n M : ℕ} (z : α)
    (hg : ∀ i, n ≤ i → i < M → v i = z) : complexity v M n ≤ n + 1 := by
  let s := (range n).image (window v n)
  have hs : (range (M + 1 - n)).image (window v n) ⊆ insert (fun _ => z) s := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    by_cases h : i < n
    · exact mem_insert_of_mem (mem_image.mpr ⟨_, mem_range.mpr h, rfl⟩)
    · rw [mem_range] at hi
      refine mem_insert.mpr (Or.inl ?_)
      funext j
      exact hg _ (by omega) (by omega)
  refine (card_le_card hs).trans ((card_insert_le _ _).trans (Nat.add_le_add_right ?_ _))
  exact card_image_le.trans (card_range _).le

def GoodPrefixes (v : ℕ → α) : Prop :=
  ∃ N M : ℕ → ℕ, StrictMono N ∧ LongPrefixes N M ∧
    ∀ i, complexity v (M i) (N i) ≤ N i + 1

def cut (i : ℕ) := Nat.factorial (i+1)

theorem cut_strict : StrictMono cut :=
  fun _ _ h => Nat.factorial_lt_of_lt (Nat.succ_pos _) (by omega)

theorem good_of_alternating_gaps (v : ℕ → α) (z : α) (j : ℕ)
    (h : ∀ i r : ℕ, cut (2*i+j) ≤ r → r < cut (2*i+j+1) → v r = z) :
    GoodPrefixes v := by
  refine ⟨fun i => cut (2*i+j), fun i => cut (2*i+j+1), ?_, ?_,
    fun i => complexity_of_gap _ z (h i)⟩
  · exact fun _ _ hij => cut_strict (by omega)
  · intro r
    filter_upwards [eventually_ge_atTop r] with i hi
    rw [cut, cut, Nat.factorial_succ (2*i+j+1)]
    exact Nat.mul_le_mul_right _ (by omega)

def evenBlock (r : ℕ) : Prop := ∃ i : ℕ, cut (2*i) ≤ r ∧ r < cut (2*i+1)

theorem outside_evenBlock {i r : ℕ} (hl : cut (2*i+1) ≤ r) (hu : r < cut (2*i+1+1)) :
    ¬ evenBlock r := by
  rintro ⟨j,hj,hj'⟩
  have h1 := cut_strict.lt_iff_lt.mp (hl.trans_lt hj')
  have h2 := cut_strict.lt_iff_lt.mp (hj.trans_lt hu)
  omega

theorem split_word (b : Base) (w : ℕ → Fin b.val) :
    ∃ u v : ℕ → Fin b.val, GoodPrefixes u ∧ GoodPrefixes v ∧
      (∀ j, (u j).val + (v j).val = (w j).val) ∧
      digitsValue b u + digitsValue b v = digitsValue b w := by
  let z : Fin b.val := ⟨0, by have := b.property; omega⟩
  let u (r) := if evenBlock r then z else w r
  let v (r) := if evenBlock r then w r else z
  have hadd (r) : (u r).val + (v r).val = (w r).val := by
    unfold u v z
    split <;> simp
  refine ⟨u,v,good_of_alternating_gaps u z 0 ?_,good_of_alternating_gaps v z 1 ?_,hadd,?_⟩
  · exact fun i r hl hu => ite_eq_left (show evenBlock r from ⟨i,hl,hu⟩)
  · exact fun i r hl hu => ite_eq_right (outside_evenBlock hl hu)
  · unfold digitsValue Real.ofDigits
    rw [← Real.summable_ofDigitsTerm.tsum_add Real.summable_ofDigitsTerm]
    apply tsum_congr
    intro r
    simp only [Real.ofDigitsTerm, ← add_mul, ← Nat.cast_add, hadd]

theorem split_real (b : Base) {x : ℝ} (h : x ∈ Set.Ico (0 : ℝ) 1) :
    ∃ u v : ℕ → Fin b.val, GoodPrefixes u ∧ GoodPrefixes v ∧
      (∀ j, (u j).val + (v j).val = (digit b x j).val) ∧
      digitsValue b u + digitsValue b v = x := by
  obtain ⟨u,v,hu,hv,hd,hval⟩ := split_word b (digit b x)
  rw [digitsValue_digit, Int.fract_eq_self.mpr h] at hval
  exact ⟨u,v,hu,hv,hd,hval⟩

theorem GoodPrefixes.mem (b : Base) {u : ℕ → Fin b.val} (hu : GoodPrefixes u) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ (digitsValue b u : ℂ) ∈ BOn N := by
  obtain ⟨N,M,hN,hM,h⟩ := hu
  refine ⟨N,hN,digitsValue_mem b u (represented_of_prefixes hN hM (C := 2)
    (reciprocal_mem b) (reciprocal_ne_zero b) (norm_reciprocal b)
    (letters_finite _) (letters_mem _) ?_)⟩
  filter_upwards [hN.tendsto_atTop.eventually_ge_atTop 1] with i hi
  exact (complexity_map _ _ _ _).trans ((h i).trans (by omega))

/-- Every real belongs to the field obtained by allowing unrelated subsequences. -/
theorem split_field (b : Base) (x : ℝ) :
    (x : ℂ) ∈ IntermediateField.adjoin k
      {z : ℂ | ∃ N : ℕ → ℕ, StrictMono N ∧ z ∈ BOn N} := by
  obtain ⟨u,v,hu,hv,_,he⟩ := split_word b (digit b x)
  rw [digitsValue_digit] at he
  have h : (x : ℂ) = ((⌊x⌋ : ℤ) : ℂ) + ((digitsValue b u + digitsValue b v : ℝ) : ℂ) := by
    rw [he]
    exact_mod_cast (Int.floor_add_fract x).symm
  rw [h, Complex.ofReal_add]
  exact add_mem (intCast_mem _ _) (add_mem (IntermediateField.subset_adjoin k _ (hu.mem b))
    (IntermediateField.subset_adjoin k _ (hv.mem b)))

end Champernowne.Digits
