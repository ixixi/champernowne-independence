module

public import Champernowne.Support.UnitProduct
public import OrbitProof.Estimates.Cost

/-! # Linear independence of representatives of distinct degrees -/

@[expose] public noncomputable section
namespace Champernowne.Support

open Filter NumberField OrbitProof Finset
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.CurvePeriods
open scoped Classical

variable {F : Ultrafilter ℕ} {K : Type} [Field K] [NumberField K] {J : Type}

omit [NumberField K] in
theorem escapes_of_li [Fintype J] (z : J → SeqField F K) (hz : LinearIndependent K z) :
    Escapes K (fun n j => seqOut (z j) n) (F : Filter ℕ) := by
  intro W hw
  obtain ⟨f, hf, hker⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hw)
  let c := fun j => f (Pi.single j 1)
  have he (u : J → K) : f u = ∑ j, c j * u j := by
    have h : (∑ j, u j • (Pi.single j 1 : J → K)) = u := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [← h]
    simp only [map_sum, map_smul, smul_eq_mul, c, mul_comm]
  let x : ℕ → K := ∑ j, c j • seqOut (z j)
  have hx : (x : SeqField F K) ≠ 0 := by
    intro h
    have h' : Germ.coeRingHom (F : Filter ℕ) x = (0 : SeqField F K) := h
    unfold x at h'
    rw [map_sum] at h'
    simp only [Germ.coe_coeRingHom, Germ.coe_smul, seqOut_eq] at h'
    have hc := Fintype.linearIndependent_iff.mp hz c h'
    apply hf
    ext u
    simp [he, hc]
  filter_upwards [seqOut_ne hx, seqOut_coe (F := F) x] with n hn hne hnW
  apply hn
  rw [hne]
  have he' : f (fun j => seqOut (z j) n) = 0 := hker hnW
  simpa [he, x, Finset.sum_apply] using he'

def MarkedGerm (x : SeqField F K) : Prop :=
  ∃ S : Marks K, ∀ᶠ n in (F : Filter ℕ), IsMarkedUnit S (seqOut x n)

theorem IsMarkedUnit.mono {S T : Marks K} {x : K} (hx : IsMarkedUnit S x)
    (h : S.finite ⊆ T.finite) : IsMarkedUnit T x := by
  refine ⟨hx.1, ?_⟩
  rintro (v|v) hv
  · exact False.elim (hv (T.mem_inf v))
  · exact hx.2 _ fun hs => hv (h hs)

theorem MarkedGerm.ne {x : SeqField F K} (hx : MarkedGerm x) : x ≠ 0 := by
  obtain ⟨S, hs⟩ := hx
  rintro rfl
  obtain ⟨n, h, hn⟩ := (hs.and (seqOut_zero (K := K))).exists
  exact h.1 hn

theorem MarkedGerm.mul {x y : SeqField F K} (hx : MarkedGerm x) (hy : MarkedGerm y) :
    MarkedGerm (x*y) := by
  obtain ⟨S, hS⟩ := hx
  obtain ⟨T, hT⟩ := hy
  let U : Marks K := ⟨S.finite ∪ T.finite⟩
  refine ⟨U, ?_⟩
  filter_upwards [hS, hT, seqOut_mul x y] with n hn hm he
  have ha : IsMarkedUnit U (seqOut x n) := hn.mono subset_union_left
  have hb : IsMarkedUnit U (seqOut y n) := hm.mono subset_union_right
  rw [he, Pi.mul_apply]
  refine ⟨mul_ne_zero hn.1 hm.1, fun v hv => ?_⟩
  rw [map_mul, ha.2 _ hv, hb.2 _ hv, one_mul]

theorem MarkedGerm.inv {x : SeqField F K} (hx : MarkedGerm x) : MarkedGerm x⁻¹ := by
  obtain ⟨S, hS⟩ := hx
  refine ⟨S, ?_⟩
  filter_upwards [hS, seqOut_inv x] with n hn he
  rw [he, Pi.inv_apply]
  refine ⟨inv_ne_zero hn.1, fun v hv => ?_⟩
  rw [map_inv₀, hn.2 v hv, inv_one]

theorem MarkedGerm.const {c : K} (hc : c ≠ 0) :
    MarkedGerm (algebraMap K (SeqField F K) c) := by
  have h : {v : FinPlace K | v.abv c ≠ 1}.Finite :=
    Place.eventually_iff_fin.mp (Place.eventually_one hc)
  let S : Marks K := ⟨h.toFinset⟩
  refine ⟨S, ?_⟩
  change ∀ᶠ n in (F : Filter ℕ), IsMarkedUnit S (seqOut (Germ.const c : SeqField F K) n)
  filter_upwards [seqOut_const (F := F) c] with n hn
  rw [hn]
  refine ⟨hc, ?_⟩
  rintro (v|v) hv
  · exact False.elim (hv (S.mem_inf v))
  · exact by_contra fun hn => hv (h.mem_toFinset.mpr hn)

theorem MarkedGerm.common [Fintype J] {z : J → SeqField F K} (hz : ∀ j, MarkedGerm (z j)) :
    ∃ S : Marks K, ∀ᶠ n in (F : Filter ℕ), ∀ j, IsMarkedUnit S (seqOut (z j) n) := by
  unfold MarkedGerm at hz
  choose T ht using hz
  let S : Marks K := ⟨univ.biUnion fun j => (T j).finite⟩
  refine ⟨S, eventually_all.mpr fun j => (ht j).mono fun n hn => hn.mono ?_⟩
  exact fun p hp => mem_biUnion.mpr ⟨j, mem_univ _, hp⟩

theorem no_sum_germs [Fintype J] {z : J → SeqField F K}
    (hi : LinearIndependent K z) (hz : ∀ j, MarkedGerm (z j)) (hs : MarkedGerm (∑ j, z j)) :
    Fintype.card J < 2 := by
  by_contra! hd
  obtain ⟨S, hS⟩ := MarkedGerm.common hz
  obtain ⟨T, hT⟩ := hs
  let U : Marks K := ⟨S.finite ∪ T.finite⟩
  apply no_unit_sum (S := U) hd (escapes_of_li z hi)
  · exact hS.mono fun n hn j => (hn j).mono subset_union_left
  · have he : seqOut (∑ j, z j) =ᶠ[(F : Filter ℕ)] ∑ j, seqOut (z j) := by
      apply Germ.coe_eq.mp
      change (seqOut (∑ j, z j) : SeqField F K) = Germ.coeRingHom (F : Filter ℕ) (∑ j, seqOut (z j))
      rw [seqOut_eq, map_sum]
      simp only [Germ.coe_coeRingHom, seqOut_eq]
    filter_upwards [he, hT] with n hn ht
    rw [hn, Finset.sum_apply] at ht
    exact ht.mono subset_union_right

/-- Lemma 3.1. The number of terms and the marked places may vary with the relation. -/
theorem unit_independence {u : J → SeqField F K} (hu : ∀ j, MarkedGerm (u j))
    (hsep : ∀ i j (c : K), c ≠ 0 → u i = c • u j → i = j) : LinearIndependent K u := by
  rw [linearIndependent_iff_notMem_span]
  intro i hi
  obtain ⟨b, hb, he, hl⟩ := exists_linearIndependent K (u '' (Set.univ \ {i}))
  rw [← he] at hi
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_iff_linearCombination K b (u i)).mp hi
  let z : c.support → SeqField F K := fun j => c j.val • j.val.val
  have hli : LinearIndependent K z := by
    have h := hl.comp (fun j : c.support => j.val) Subtype.val_injective
    exact h.units_smul (fun j => Units.mk0 (c j.val) (Finsupp.mem_support_iff.mp j.prop))
  have hz (j : c.support) : MarkedGerm (z j) := by
    obtain ⟨k, _, hk⟩ := hb j.val.prop
    unfold z
    rw [Algebra.smul_def, ← hk]
    exact (MarkedGerm.const (Finsupp.mem_support_iff.mp j.prop)).mul (hu k)
  have hsum : (∑ j, z j) = u i := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hc
    exact (Finset.sum_attach c.support (fun j => c j • j.val)).trans hc
  have hd := no_sum_germs hli hz (hsum.symm ▸ hu i)
  by_cases h : Fintype.card c.support = 0
  · have : IsEmpty c.support := Fintype.card_eq_zero_iff.mp h
    exact (hu i).ne (hsum.symm.trans (by simp))
  · obtain ⟨_⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp
      (show Fintype.card c.support = 1 by omega)
    let j : c.support := default
    obtain ⟨k, hk, hk'⟩ := hb j.val.prop
    have hne : k ≠ i := hk.2
    rw [Fintype.sum_unique] at hsum
    have eq : u i = c j.val • u k := by rw [hk']; exact hsum.symm
    exact hne (hsep _ _ _ (Finsupp.mem_support_iff.mp j.prop) eq).symm

end Champernowne.Support
