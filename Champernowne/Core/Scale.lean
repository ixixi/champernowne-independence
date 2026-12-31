module

public import Champernowne.Core.Arithmetic

/-! # The field generated at a common sequence of scales -/

@[expose] public noncomputable section

namespace Champernowne

open OrbitProof NumberField Filter

variable {N : ℕ → ℕ} {z w : ℂ} {L : Type}

theorem represented_iff :
    Represented N z ↔ ∃ (K : NumField) (_ : NumberField K) (m : ℕ) (_ : 0 < m),
      VarRep N K m (fun _ => z) := Iff.rfl

theorem Represented.reindex (h : Represented N z) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Represented (N ∘ φ) z := by
  obtain ⟨K, hK, m, hm, hz⟩ := represented_iff.mp h
  exact represented_iff.mpr ⟨K, hK, m, hm, hz.reindex hφ⟩

theorem BOn_reindex {φ : ℕ → ℕ} (N : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) :
    BOn N ≤ BOn (N ∘ φ) := IntermediateField.adjoin.mono k _ _ fun _ h =>
  Represented.reindex h hφ

theorem B_le_BOn (hN : StrictMono N) : B ≤ BOn N := BOn_reindex id hN.tendsto_atTop

theorem Represented.mem (h : Represented N z) : z ∈ BOn N :=
  IntermediateField.subset_adjoin k _ h

theorem Represented.algebraic (hN : StrictMono N) (hz : z ∈ k) : Represented N z := by
  let K := IntermediateField.adjoin ℚ ({z} : Set ℂ)
  have : FiniteDimensional ℚ K :=
    IntermediateField.adjoin.finiteDimensional (mem_algebraicClosure_iff.mp hz).isIntegral
  exact represented_iff.mpr ⟨K, {}, 1, one_pos,
    VarRep.exact hN (HeightO.const hN z) fun _ => IntermediateField.subset_adjoin ℚ _ rfl⟩

theorem Represented.add (hN : StrictMono N) (hz : Represented N z) (hw : Represented N w) :
    Represented N (z + w) := by
  obtain ⟨K, hK, m, hm, h⟩ := represented_iff.mp hz
  obtain ⟨K', hK', m', hm', h'⟩ := represented_iff.mp hw
  exact represented_iff.mpr ⟨K ⊔ K', {}, m*m', mul_pos hm hm',
    (h.mono le_sup_left (dvd_mul_right m m')).add hN
      (h'.mono le_sup_right (dvd_mul_left m' m))⟩

theorem Represented.mul (hN : StrictMono N) (hz : Represented N z) (hw : Represented N w) :
    Represented N (z * w) := by
  obtain ⟨K, hK, m, hm, h⟩ := represented_iff.mp hz
  obtain ⟨K', hK', m', hm', h'⟩ := represented_iff.mp hw
  let : NumberField (K ⊔ K' : NumField) := {}
  exact represented_iff.mpr ⟨K ⊔ K', inferInstance, m*m', mul_pos hm hm',
    (h.mono le_sup_left (dvd_mul_right m m')).mul hN
      (h'.mono le_sup_right (dvd_mul_left m' m)) (ExpO.const hN _) (ExpO.const hN _)⟩

theorem represented_adjoin (hN : StrictMono N)
    (hz : z ∈ Algebra.adjoin k {w : ℂ | Represented N w}) : Represented N z := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r => exact Represented.algebraic hN r.property
  | add _ _ _ _ h h' => exact h.add hN h'
  | mul _ _ _ _ h h' => exact h.mul hN h'

theorem clear_one (hN : StrictMono N) (hz : z ∈ BOn N) :
    ∃ t : ℂ, t ≠ 0 ∧ Represented N t ∧ Represented N (z * t) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  by_cases h : b = 0
  · refine ⟨1, one_ne_zero, Represented.algebraic hN (one_mem _), ?_⟩
    rw [h, div_zero, zero_mul]
    exact Represented.algebraic hN (zero_mem _)
  refine ⟨b, h, represented_adjoin hN hb, ?_⟩
  rw [div_mul_cancel₀ _ h]
  exact represented_adjoin hN ha

/-- Clear the denominators of all fixed coefficients by the same nonzero number. -/
theorem clear_tuple [Fintype L] (hN : StrictMono N) {β : L → ℂ}
    (hb : ∀ l, β l ∈ BOn N) :
    ∃ t : ℂ, t ≠ 0 ∧ Represented N t ∧ ∀ l, Represented N (β l * t) := by
  classical
  suffices h : ∀ s : Finset L, ∃ t : ℂ, t ≠ 0 ∧ Represented N t ∧
      ∀ l ∈ s, Represented N (β l * t) by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, Represented.algebraic hN (one_mem _), by simp⟩
  | @insert i s _ ih =>
    obtain ⟨u, hu, hru, hi⟩ := clear_one hN (hb i)
    obtain ⟨v, hv, hrv, hs⟩ := ih
    refine ⟨u*v, mul_ne_zero hu hv, hru.mul hN hrv, fun l hl => ?_⟩
    rcases Finset.mem_insert.mp hl with rfl | hl
    · rw [← mul_assoc]
      exact hi.mul hN hrv
    · rw [mul_comm u v, ← mul_assoc]
      exact (hs _ hl).mul hN hru

/-- Choose one extension and one set of places before asking for any precision. -/
theorem common_data [Fintype L] (K₀ : NumField) [NumberField K₀] {β : L → ℂ}
    (hb : ∀ l, Represented N (β l)) :
    ∃ (K : NumField) (_ : NumberField K) (_ : K₀ ≤ K) (m : ℕ) (_ : 0 < m),
      ∀ l, VarRep N K m (fun _ => β l) := by
  classical
  suffices h : ∀ s : Finset L,
      ∃ (K : NumField) (_ : NumberField K) (_ : K₀ ≤ K) (m : ℕ) (_ : 0 < m),
        ∀ l ∈ s, VarRep N K m (fun _ => β l) by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨K₀, inferInstance, le_rfl, 1, one_pos, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨K, hK, hK₀, m, hm, h⟩ := ih
    obtain ⟨K', hK', m', hm', h'⟩ := represented_iff.mp (hb i)
    refine ⟨K ⊔ K', {}, hK₀.trans le_sup_left, m*m', mul_pos hm hm', fun l hl => ?_⟩
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact h'.mono le_sup_right (dvd_mul_left m' m)
    · exact (h _ hl).mono le_sup_left (dvd_mul_right m m')

end Champernowne
