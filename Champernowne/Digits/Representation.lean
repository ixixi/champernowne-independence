module

public import Champernowne.Digits.Series

/-! # Linear complexity on one scale gives a comparison series -/

@[expose] public noncomputable section
namespace Champernowne
open Finset Filter OrbitProof NumberField
open scoped Classical
namespace Digits

variable {K : NumField} [NumberField K] {H : ℝ} {a : ℂ} {N M : ℕ → ℕ}
    {w : ℕ → ℂ} {v : ℕ → ℕ → ℂ} {C D : ℕ}

/-- The ratio of available length to scale tends to infinity. -/
def LongPrefixes (N M : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, ∀ᶠ i in atTop, r*N i ≤ M i

theorem represented_of_sheets (hN : StrictMono N)
    (ha : a ∈ K) (habs : ‖a‖ < 1) {m : ℕ} (hm : IsAuxUnit m a) (hmp : 0 < m)
    {s : Finset ℂ} (hs : ∀ x ∈ s, Budget K H x) (ha' : Budget K H a)
    (hw : ∀ j, w j ∈ s) (hv : ∀ r j, v r j ∈ s) (herr : SparseChanges N w v)
    (S : ∀ i, Sheet K H a (v i) (max 1 (N i)) C D) : Represented N (series a w) := by
  let I := (Fin D ⊕ Fin D) ⊕ Bool
  let y : I → ℕ → ℂ := Sum.elim
    (Sum.elim (fun j i => ((S i).y j).1) (fun j i => ((S i).y j).2))
    (fun b i => if b then (segment a w 0 (N i) - segment a (v i) 0 (N i)) else 1)
  have hn := hN.tendsto_atTop.eventually_ge_atTop 1
  refine ⟨K, inferInstance, m, hmp, I, inferInstance, y, ?_, ?_⟩
  · rintro ((j|j)|(_|_))
    · refine ⟨fun i => ((S i).bound j).1.1, cost C H, ?_⟩
      filter_upwards [hn] with i hi
      simpa only [max_eq_right hi, y, Sum.elim] using ((S i).bound j).1.2
    · refine ⟨fun i => ((S i).bound j).2.1, cost C H, ?_⟩
      filter_upwards [hn] with i hi
      simpa only [max_eq_right hi, y, Sum.elim] using ((S i).bound j).2.2
    · exact ⟨fun _ => one_mem _, HeightO.const hN _⟩
    · have h (i) := (segment_budget ha' (fun j => hs _ (hw j)) 0 (N i)).sub
        (segment_budget ha' (fun j => hs _ (hv i j)) 0 (N i))
      refine ⟨fun i => (h i).1, Real.log 2 + 2*(Real.log 2 + 2*H), ?_⟩
      filter_upwards [hn] with i hi
      apply (h i).2.trans
      have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have : (1 : ℝ) ≤ N i := by exact_mod_cast hi
      nlinarith
  intro A
  have hfin : (Set.range w).Finite := s.finite_toSet.subset (by rintro _ ⟨j,rfl⟩; exact hw j)
  obtain ⟨r,hr,hprec⟩ := series_precision habs hfin A
  let R := 8*r
  let t (i) := (S i).point R
  have lo (i) : r*N i ≤ t i :=
    (Nat.mul_le_mul_left r (le_max_right _ _)).trans ((S i).lower r)
  have up (p : ℕ) : ∀ᶠ i in atTop, (S i).point p ≤ p*(C+2)*N i := by
    filter_upwards [hn] with i hi
    simpa only [max_eq_right hi, Nat.mul_assoc] using (S i).upper p
  have h1 := Encoded.powers (N := N) ha hm y
    (fun (j : Fin R) i => Sum.inl (Sum.inl ((S i).select j.val)))
    (fun j i => (S i).point j.val) (fun j => ⟨_, up _⟩)
  have h2 := Encoded.powers (N := N) ha hm y
    (fun (j : Fin R) i => Sum.inl (Sum.inr ((S i).select j.val)))
    (fun j i => (S i).point (j.val+1)) (fun j => ⟨_, up _⟩)
  have hp : Encoded N K m y (fun i => segment a (v i) 0 (t i)) := by
    refine (h1.add h2).congr (Eventually.of_forall fun i => ?_)
    rw [show t i = (S i).point R from rfl, (S i).value, sum_add_distrib,
      ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    rfl
  have hc := Encoded.changes_sum ha hm y (Sum.inr false) (fun _ => rfl)
    (fun x hx => (hs x hx).1) hw hv herr t (up R)
  have hall : Encoded N K m y (fun i => segment a w 0 (t i)) := by
    refine ((hp.add (Encoded.fixed hN K m y (.inr true))).add hc).congr
      (Eventually.of_forall fun i => ?_)
    exact prefix_correction a w (v i) ((Nat.le_mul_of_pos_left (N i) hr).trans (lo i))
  exact hall.approx (hn.mono fun i hi => hprec _ _ hi (lo i))

theorem represented_with_changes (hN : StrictMono N) (hM : LongPrefixes N M)
    (ha : a ∈ k) (hne : a ≠ 0) (habs : ‖a‖ < 1)
    {s : Finset ℂ} (hs : ∀ x ∈ s, x ∈ k)
    (hw : ∀ j, w j ∈ s) (hv : ∀ i j, v i j ∈ s)
    (hcomp : ∀ᶠ i in atTop, complexity (v i) (M i) (N i) ≤ C*N i)
    (herr : SparseChanges N w v) : Represented N (series a w) := by
  let u := insert (0 : ℂ) s
  obtain ⟨K,hK,H,hH,hA,hU⟩ := exists_budget u (by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact zero_mem _
    · exact hs _ hx) ha
  obtain ⟨m,hmp,hm⟩ := exists_auxUnit ha hne
  let n (i) := max 1 (N i)
  let G (i) := 1 ≤ N i ∧ complexity (v i) (M i) (N i) ≤ C*N i
  let L (i) := if G i then M i else 0
  let p (i) := pad (v i) (L i)
  have hp (i j) : p i j ∈ u := by
    unfold p pad
    split
    · exact mem_insert_of_mem (hv _ _)
    · exact mem_insert_self ..
  have hex (i) : Nonempty (Sheet K H a (p i) (n i) (C+1) (slots (C+1) u.card)) := by
    have hn : 0 < n i := (show 1 ≤ max 1 (N i) from le_max_left _ _)
    have hc : complexity (v i) (L i) (n i) ≤ C * n i := by
      by_cases hi : G i
      · simpa only [L, n, ite_eq_left hi, max_eq_right hi.1] using hi.2
      · simp [L, hi, complexity, show 0+1-n i=0 by omega]
    obtain ⟨marks⟩ := exists_marks hn hc
    exact marks.sheet hH hA habs (fun j => hU _ (hp i j)) (hp i)
  refine represented_of_sheets hN hA.1 habs hm hmp hU hA
    (fun j => mem_insert_of_mem (hw j)) hp ?_ (fun i => (hex i).some)
  intro r
  obtain ⟨d, hd⟩ := herr r
  refine ⟨d, ?_⟩
  filter_upwards [hN.tendsto_atTop.eventually_ge_atTop 1, hcomp, hM r, hd] with i hi hc hl he
  have hg : G i := ⟨hi,hc⟩
  refine (card_le_card ?_).trans he
  intro j hj
  obtain ⟨hj,hneq⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hj, by
    simpa only [p, pad, L, ite_eq_left hg, ite_eq_left ((mem_Ico.mp hj).2.trans_le hl)] using hneq⟩

theorem represented_of_prefixes (hN : StrictMono N) (hM : LongPrefixes N M)
    (ha : a ∈ k) (hne : a ≠ 0) (habs : ‖a‖ < 1)
    (hf : (Set.range w).Finite) (hw : ∀ j, w j ∈ k)
    (hcomp : ∀ᶠ i in atTop, complexity w (M i) (N i) ≤ C*N i) :
    Represented N (series a w) := by
  have hs (x) (hx : x ∈ hf.toFinset) : x ∈ k := by
    obtain ⟨j,rfl⟩ := hf.mem_toFinset.mp hx
    exact hw j
  have hj (j) : w j ∈ hf.toFinset := hf.mem_toFinset.mpr ⟨j,rfl⟩
  refine represented_with_changes hN hM ha hne habs hs hj (fun _ => hj) hcomp ?_
  intro r
  exact ⟨0, by simp [changes]⟩

theorem represented_of_factors (hN : StrictMono N)
    (ha : a ∈ k) (hne : a ≠ 0) (habs : ‖a‖ < 1)
    (hf : (Set.range w).Finite) (hw : ∀ j, w j ∈ k)
    (hcomp : ∀ᶠ i in atTop, factorCount w (N i) ≤ C*N i) :
    Represented N (series a w) := by
  have hm : LongPrefixes N (fun i => N i * N i) := fun r =>
    (hN.tendsto_atTop.eventually_ge_atTop r).mono fun i hi => Nat.mul_le_mul_right _ hi
  exact represented_of_prefixes hN hm ha hne habs hf hw
    (hcomp.mono fun i hi => (complexity_le_factorCount hf _ _).trans hi)

theorem IsDigitSeries.represented {z : ℂ} (hz : IsDigitSeries z) : Represented id z := by
  obtain ⟨a,w,ha,hne,habs,hf,hw,⟨C,hc⟩,rfl⟩ := hz
  exact represented_of_factors strictMono_id ha hne habs hf hw hc

end Digits

theorem DField_le_B : DField ≤ B :=
  IntermediateField.adjoin_le_iff.mpr fun _ hz => (Digits.IsDigitSeries.represented hz).mem

end Champernowne
