module

public import Champernowne.Transfer.Rows
public import Champernowne.Support.Realize

/-! # The finite set of rows in the variable representations -/

@[expose] public noncomputable section

namespace Champernowne.Transfer

open Filter Support

variable {F : Ultrafilter ℕ} {K : NumField} [NumberField K]
    {N : ℕ → ℕ} {m : ℕ} {z : ℕ → ℂ}
    (hN : Tendsto N (F : Filter ℕ) atTop)

def liftK (K : NumField) (x : ℕ → ℂ) (h : ∀ n, x n ∈ K) : SeqField F K :=
  ((fun n => (⟨x n, h n⟩ : K)) : SeqField F K)

omit [NumberField K] in
theorem liftK_map {x : ℕ → ℂ} (h : ∀ n, x n ∈ K) :
    toComplexSeq F K (liftK K x h) = (x : SeqField F ℂ) := rfl

omit [NumberField K] in
theorem liftK_height (hF : (F : Filter ℕ) ≤ atTop)
    {x : ℕ → ℂ} (h : ∀ n, x n ∈ K) (hx : HeightO N x) :
    ∃ H, SeqHeight N H (liftK (F := F) K x h) := by
  obtain ⟨H, hH⟩ := hx
  refine ⟨H, ?_⟩
  filter_upwards [hH.filter_mono hF, seqOut_coe (F := F)
    (fun n => (⟨x n, h n⟩ : K))] with n hn he
  rw [show seqOut (liftK (F := F) K x h) n = (⟨x n, h n⟩ : K) from he]
  exact hn

theorem finite_in_frame {x : ℕ → ℂ} (h : ∀ n, x n ∈ K) (hx : (Set.range x).Finite) :
    ∃ v ∈ (frame K hN).R₀, toComplexSeq F K v = (x : SeqField F ℂ) := by
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := finite_constant (F := F) hx
  refine ⟨algebraMap K (SeqField F K) ⟨x n, h n⟩, (frame K hN).R₀.algebraMap_mem _, ?_⟩
  exact (Germ.coe_eq.mpr (show x =ᶠ[(F : Filter ℕ)] (fun _ => x n) from hn)).symm

/-- All finite products in one approximation lie in the same regular span. -/
theorem approx_span (hF : (F : Filter ℕ) ≤ atTop) (hm : 0 < m)
    {I : Type} {y : I → ℕ → ℂ} {A : ℕ}
    (hy : ∀ i n, y i n ∈ K) (ha : VarApproxAt N K m y z A) :
    ∃ u ∈ Submodule.span (frame K hN).R₀ (Set.range (fun i => liftK K (y i) (hy i))),
      Rate N (A : ℝ) ((z : SeqField F ℂ) - toComplexSeq F K u) := by
  obtain ⟨J, _, i, c, w, hc, hw, he⟩ := ha
  choose v hv hcv using fun j => finite_in_frame hN (hc j).1 (hc j).2
  choose t ht hwt using fun j => mem_frame hN hm hF (hw j)
  let Y := fun i => liftK (F := F) K (y i) (hy i)
  refine ⟨∑ j, Y (i j) * (v j * t j), ?_, ?_⟩
  · apply Submodule.sum_mem
    intro j _
    rw [mul_comm]
    exact Submodule.smul_mem _ (⟨v j * t j, (frame K hN).R₀.mul_mem (hv j) (ht j)⟩ :
      (frame K hN).R₀) (Submodule.subset_span (Set.mem_range_self (i j)))
  · have hs : Rate N (A : ℝ)
        (Germ.coeRingHom (F : Filter ℕ) (z - ∑ j, y (i j) * (c j * w j))) := by
      apply Rate.of_bound
      simpa only [Pi.sub_apply, Finset.sum_apply, Pi.mul_apply] using he.filter_mono hF
    simp only [map_sub, map_sum, map_mul, Germ.coe_coeRingHom] at hs
    simpa only [Y, map_sum, map_mul, liftK_map, hcv, hwt] using hs

theorem single_cover (hF : (F : Filter ℕ) ≤ atTop) (hm : 0 < m)
    (hz : VarRep N K m z) :
    ∃ Y : Set (SeqField F K), Y.Finite ∧ (∀ y ∈ Y, ∃ H, SeqHeight N H y) ∧
      Covered N (frame K hN) Y (z : SeqField F ℂ) := by
  obtain ⟨I, _, y, hy, ha⟩ := hz
  refine ⟨Set.range (fun i => liftK K (y i) (hy i).1), Set.finite_range _, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact liftK_height hF (hy i).1 (hy i).2
  · intro a
    obtain ⟨A, hA⟩ := exists_nat_gt a
    obtain ⟨u, hu, he⟩ := approx_span hN hF hm (fun i => (hy i).1) (ha A)
    exact ⟨u, hu, he.mono hA.le⟩

/-- Take the union before choosing a basis or a precision. -/
theorem simultaneous_cover (hF : (F : Filter ℕ) ≤ atTop) (hm : 0 < m)
    {J M : Type} [Finite J] {S : Finset M} {b : J → M → ℕ → ℂ}
    (hb : ∀ j a, a ∈ S → VarRep N K m (b j a)) :
    ∃ Y : Set (SeqField F K), Y.Finite ∧ (∀ y ∈ Y, ∃ H, SeqHeight N H y) ∧
      ∀ j a, a ∈ S → Covered N (frame K hN) Y (b j a : SeqField F ℂ) := by
  choose A hfin hht hc using fun u : J × S =>
    single_cover hN hF hm (hb u.1 u.2 u.2.property)
  refine ⟨⋃ u, A u, Set.finite_iUnion hfin, ?_, ?_⟩
  · intro y hy
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hy
    exact hht u y hu
  · intro j a ha
    exact (hc (j,⟨a,ha⟩)).mono (Set.subset_iUnion _ _)

omit [NumberField K] in
/-- Choose the common height bound only after the list has been fixed. -/
theorem simultaneous_height {I : Type} [Finite I] (E : I → SeqField F K)
    (h : ∀ i, ∃ H, SeqHeight N H (E i)) :
    ∃ H, 0 ≤ H ∧ ∀ i, SeqHeight N H (E i) := by
  choose a ha using h
  obtain ⟨H, hH⟩ := (Set.finite_range a).bddAbove
  refine ⟨max H 0, le_max_right .., fun i => ?_⟩
  filter_upwards [ha i] with n hn
  exact hn.trans (mul_le_mul_of_nonneg_right
    ((hH (Set.mem_range_self i)).trans (le_max_left ..)) (Nat.cast_nonneg _))

end Champernowne.Transfer
