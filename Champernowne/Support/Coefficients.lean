module

public import Champernowne.Support.Bounds

/-! # Collecting the complex coefficient at each degree -/

@[expose] public noncomputable section
namespace Champernowne.Support

open Filter NumberField OrbitProof Finset
open scoped Classical

variable {F : Ultrafilter ℕ} {K : NumField} [NumberField K]
variable {Γ I J : Type} [AddCommGroup Γ] [Fintype I] [Fintype J]
variable {Ω : CoeffField}

theorem val_mem (x : K) : K.val x ∈ Ω :=
  Ω.algebraMap_mem (⟨(x : ℂ), le_algebraicClosure ℚ ℂ K x.prop⟩ : k)

def coeff (κ : J → ℂ) (c : I → J → Γ →₀ K) (i : I) (g : Γ) : ℂ :=
  ∑ j, K.val (c i j g) * κ j

omit [AddCommGroup Γ] [Fintype I] in
theorem coeff_mem {κ : J → ℂ} (hκ : ∀ j, κ j ∈ Ω)
    (c : I → J → Γ →₀ K) (i : I) (g : Γ) : coeff κ c i g ∈ Ω :=
  Ω.sum_mem fun j _ => Ω.mul_mem (val_mem _) (hκ j)

omit [NumberField K] [AddCommGroup Γ] [Fintype I] in
theorem coeff_ne {κ : J → ℂ} (hκ : LinearIndependent K κ)
    {c : I → J → Γ →₀ K} {i : I} {j : J} {g : Γ} (h : c i j g ≠ 0) :
    coeff κ c i g ≠ 0 :=
  fun he => h (Fintype.linearIndependent_iff.mp hκ (fun k => c i k g) he j)

def formSum (P : UnitFrame K (SeqField F K) Γ) (E : I → SeqField F K) (s : Finset Γ)
    (b : I → Γ → ℂ) : SeqField F ℂ :=
  ∑ i, ∑ g ∈ s, (Germ.const (b i g) : SeqField F ℂ) * toComplexSeq F K (E i * P.u g)

def support (c : I → J → Γ →₀ K) : Finset Γ :=
  univ.biUnion fun i => univ.biUnion fun j => (c i j).support

omit [NumberField K] [AddCommGroup Γ] in
theorem support_sub (c : I → J → Γ →₀ K) (i : I) (j : J) :
    (c i j).support ⊆ support c :=
  fun _ h => mem_biUnion.mpr ⟨i, mem_univ _, mem_biUnion.mpr ⟨j,mem_univ _,h⟩⟩

omit [NumberField K] in
theorem form_collect (P : UnitFrame K (SeqField F K) Γ) (E : I → SeqField F K)
    (κ : J → ℂ) (c : I → J → Γ →₀ K) :
    P.form E κ c = formSum P E (support c) (coeff κ c) := by
  let φ := toComplexSeq F K
  let ψ := algebraMap ℂ (SeqField F ℂ)
  have hs (i : I) (j : J) : Finsupp.linearCombination K P.u (c i j) =
      ∑ g ∈ support c, c i j g • P.u g := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact sum_subset (support_sub c i j) fun g _ hg =>
      by rw [Finsupp.notMem_support_iff.mp hg, zero_smul]
  have he (a : K) : φ (algebraMap K (SeqField F K) a) = ψ (K.val a) := rfl
  change (∑ i, ∑ j, φ (E i * Finsupp.linearCombination K P.u (c i j)) * ψ (κ j)) =
    ∑ i, ∑ g ∈ support c, ψ (coeff κ c i g) * φ (E i * P.u g)
  apply sum_congr rfl
  intro i _
  simp only [hs, coeff, Algebra.smul_def, map_mul, map_sum, sum_mul, mul_sum, he]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro g _
  apply sum_congr rfl
  intros
  ring

end Champernowne.Support
