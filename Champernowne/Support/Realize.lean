module

public import Champernowne.Support.Weights

/-! # Sequences from the approximation data in the unit frame -/

@[expose] public noncomputable section
namespace Champernowne.Support

open Filter NumberField OrbitProof Real
open OAI.NumberTheory.Transcendence.Arith
open scoped Topology

variable {F : Ultrafilter ℕ} {N : ℕ → ℕ} {K : NumField} [NumberField K]
variable (hN : Tendsto N (F : Filter ℕ) atTop)

theorem represent_unit {x : SeqField F K} (hx : MarkedGerm x)
    (ht : ∃ C, SeqHeight N C x) :
    ∃ (g : Degrees F K N) (c : K), c ≠ 0 ∧ x = c • (frame K hN).u g := by
  let y : U F K N := ⟨Units.mk0 x hx.ne, hx, ht⟩
  refine ⟨degree y, ?_⟩
  exact (degree_eq_iff y (liftUnit (degree y))).mp (degree_liftUnit _).symm

theorem degree_of_unit {m : ℕ} (hm : 0 < m) {x : ℕ → K}
    (hu : ∀ᶠ n in (F : Filter ℕ), IsAuxUnit m (K.val (x n)))
    (ht : ∃ C : ℝ, ∀ᶠ n in (F : Filter ℕ), absLogHeight₁ (K.val (x n)) ≤ C * N n) :
    ∃ (g : Degrees F K N) (c : K), c ≠ 0 ∧ (x : SeqField F K) = c • (frame K hN).u g := by
  apply represent_unit
  · obtain ⟨S, _, hS⟩ := marksFor K hm ∅
    refine ⟨S, ?_⟩
    filter_upwards [hu, seqOut_coe (F := F) x] with n hn he
    rw [he]
    exact ⟨fun h => hn.1 (by rw [h, map_zero]), IsAuxUnit.abv_eq_one (x := x n) hn hS⟩
  · obtain ⟨C, hC⟩ := ht
    refine ⟨C, ?_⟩
    filter_upwards [hC, seqOut_coe (F := F) x] with n hn he
    rwa [he]

theorem degree_of_unitSeq {m : ℕ} (hm : 0 < m) (hF : (F : Filter ℕ) ≤ atTop)
    {u : ℕ → ℂ} (hu : UnitSeq N K m u) :
    ∃ (g : Degrees F K N) (c : K), c ≠ 0 ∧
      ((fun n => (⟨u n, hu.1 n⟩ : K)) : SeqField F K) = c • (frame K hN).u g := by
  obtain ⟨C, hC⟩ := hu.2.1
  exact degree_of_unit hN hm (hu.2.2.filter_mono hF) ⟨C, hC.filter_mono hF⟩

theorem frame_weight {x : ℕ → K} {g : Degrees F K N} {c : K} (hc : c ≠ 0)
    (he : (x : SeqField F K) = c • (frame K hN).u g)
    {a : ℝ} (ha : Tendsto (fun n => -log ‖K.val (x n)‖ / N n) (F : Filter ℕ) (𝓝 a)) :
    (frame K hN).w g = a := by
  have hx : WLimit N (x : SeqField F K) a := by
    apply ha.congr'
    filter_upwards [seqOut_coe (F := F) x] with n hn
    rw [hn]
  rw [he, Algebra.smul_def] at hx
  have hc' : algebraMap K (SeqField F K) c ≠ 0 := (map_ne_zero_iff _ (algebraMap _ _).injective).mpr hc
  have hw := (WLimit.const hN c).mul (frame_limit hN g) hc' ((frame K hN).u_ne g)
  rw [zero_add] at hw
  exact tendsto_nhds_unique hw hx

omit [NumberField K] in
theorem finite_constant {A : Type} {x : ℕ → A} (h : (Set.range x).Finite) :
    ∃ c ∈ Set.range x, ∀ᶠ n in (F : Filter ℕ), x n = c :=
  (Ultrafilter.eventually_exists_mem_iff h).mp (.of_forall fun n => ⟨_, Set.mem_range_self n, rfl⟩)

theorem mem_frame {m : ℕ} (hm : 0 < m) (hF : (F : Filter ℕ) ≤ atTop)
    {u : ℕ → ℂ} (hu : UnitSeq N K m u) :
    ∃ v ∈ (frame K hN).R₀, toComplexSeq F K v = (u : SeqField F ℂ) := by
  obtain ⟨g, c, _, he⟩ := degree_of_unitSeq hN hm hF hu
  refine ⟨((fun n => (⟨u n, hu.1 n⟩ : K)) : SeqField F K), ?_, rfl⟩
  rw [he]
  exact (frame K hN).R₀.smul_mem ((frame K hN).u_mem g) c

end Champernowne.Support
