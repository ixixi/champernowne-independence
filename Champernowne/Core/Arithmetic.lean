module

public import Champernowne.Core.Growth

/-! # Arithmetic with the list of fixed weights -/

@[expose] public noncomputable section

namespace Champernowne

open Filter OrbitProof NumberField

variable {N : ℕ → ℕ} {K K' : NumField} {m m' : ℕ} {f g : ℕ → ℂ}

theorem VarRep.mono (h : VarRep N K m f) (hK : K ≤ K') (hm : m ∣ m') :
    VarRep N K' m' f := by
  obtain ⟨I, hI, y, hy, h⟩ := h
  refine ⟨I, hI, y, fun i => ⟨fun n => hK ((hy i).1 n), (hy i).2⟩, fun A => ?_⟩
  obtain ⟨J, hJ, i, c, u, hc, hu, he⟩ := h A
  exact ⟨J, hJ, i, c, u, fun j => ⟨fun n => hK ((hc j).1 n), (hc j).2⟩,
    fun j => (hu j).mono hK hm, he⟩

theorem VarRep.reindex {φ : ℕ → ℕ} (h : VarRep N K m f) (hφ : Tendsto φ atTop atTop) :
    VarRep (N ∘ φ) K m (f ∘ φ) := by
  have hh {z : ℕ → ℂ} (hz : HeightO N z) : HeightO (N ∘ φ) (z ∘ φ) := by
    obtain ⟨C, hC⟩ := hz
    exact ⟨C, hφ.eventually hC⟩
  obtain ⟨I, hI, y, hy, h⟩ := h
  refine ⟨I, hI, fun i => y i ∘ φ, fun i =>
    ⟨fun n => (hy i).1 _, hh (hy i).2⟩, fun A => ?_⟩
  obtain ⟨J, hJ, i, c, u, hc, hu, he⟩ := h A
  exact ⟨J, hJ, i, fun j => c j ∘ φ, fun j => u j ∘ φ,
    fun j => ⟨fun _ => (hc j).1 _, (hc j).2.subset (Set.range_comp_subset_range _ _)⟩,
    fun j => ⟨fun _ => (hu j).1 _, hh (hu j).2.1, hφ.eventually (hu j).2.2⟩, hφ.eventually he⟩

theorem VarRep.exact (hN : StrictMono N) (hf : HeightO N f) (hK : ∀ n, f n ∈ K) :
    VarRep N K m f := by
  refine ⟨Unit, inferInstance, fun _ => f, fun _ => ⟨hK, hf⟩, fun A => ?_⟩
  refine ⟨Unit, inferInstance, id, fun _ _ => 1, fun _ _ => 1,
    fun _ => ⟨fun _ => one_mem _, Set.finite_range_const⟩,
    fun _ => UnitSeq.one _ _ hN, ?_⟩
  exact Eventually.of_forall fun n => by simp [le_of_lt (Real.exp_pos _)]

theorem VarRep.add (hN : StrictMono N) (hf : VarRep N K m f) (hg : VarRep N K m g) :
    VarRep N K m (f + g) := by
  obtain ⟨I, hI, y, hy, hf⟩ := hf
  obtain ⟨I', hI', y', hy', hg⟩ := hg
  refine ⟨I ⊕ I', inferInstance, Sum.elim y y', ?_, fun A => ?_⟩
  · rintro (i | i)
    · exact hy i
    · exact hy' i
  obtain ⟨J, hJ, i, c, u, hc, hu, he⟩ := hf (A+1)
  obtain ⟨J', hJ', i', c', u', hc', hu', he'⟩ := hg (A+1)
  refine ⟨J ⊕ J', inferInstance, Sum.map i i', Sum.elim c c', Sum.elim u u', ?_, ?_, ?_⟩
  · rintro (j | j)
    · exact hc j
    · exact hc' j
  · rintro (j | j)
    · exact hu j
    · exact hu' j
  filter_upwards [he, he', hN.tendsto_atTop.eventually (exp_reserve A 2)] with n hn hn' hh
  simp only [Fintype.sum_sum_type, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr,
    Pi.add_apply, add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add hn hn').trans ?_)
  simpa only [Nat.cast_add, Nat.cast_one, two_mul] using hh

private theorem mul_error {x x' y y' : ℂ} {D E : ℝ} (hx : ‖x‖ ≤ D) (hy : ‖y‖ ≤ D)
    (hD : 1 ≤ D) (hx' : ‖x-x'‖ ≤ E) (hy' : ‖y-y'‖ ≤ E) (he : E ≤ 1) :
    ‖x*y-x'*y'‖ ≤ 3 * (D*E) := by
  have hxx : ‖x'‖ ≤ 2 * D := by linarith [norm_sub_norm_le x' x, norm_sub_rev x' x]
  rw [show x*y-x'*y' = x'*(y-y')+(x-x')*y by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, mul_comm ‖x-x'‖]
  have h0 : 0 ≤ E := (norm_nonneg _).trans hx'
  exact (add_le_add (mul_le_mul hxx hy' (norm_nonneg _) (by linarith))
    (mul_le_mul hy hx' (norm_nonneg _) (by linarith))).trans (le_of_eq (by ring))

theorem VarRep.mul [NumberField K] (hN : StrictMono N)
    (hf : VarRep N K m f) (hg : VarRep N K m g) (hf' : ExpO N f) (hg' : ExpO N g) :
    VarRep N K m (f * g) := by
  obtain ⟨C, hC⟩ := hf'
  obtain ⟨D, hD⟩ := hg'
  obtain ⟨I, hI, y, hy, hf⟩ := hf
  obtain ⟨I', hI', y', hy', hg⟩ := hg
  refine ⟨I × I', inferInstance, fun p n => y p.1 n * y' p.2 n, fun p =>
    ⟨fun n => mul_mem ((hy _).1 n) ((hy' _).1 n),
      (hy _).2.mul (hy' _).2 (hy _).1 (hy' _).1⟩, fun A => ?_⟩
  obtain ⟨J, hJ, i, c, u, hc, hu, he⟩ := hf (A+1+(C+D))
  obtain ⟨J', hJ', i', c', u', hc', hu', he'⟩ := hg (A+1+(C+D))
  refine ⟨J × J', inferInstance, Prod.map i i', fun p n => c p.1 n * c' p.2 n,
    fun p n => u p.1 n * u' p.2 n, fun p => ⟨fun n =>
      mul_mem ((hc _).1 n) ((hc' _).1 n), ?_⟩,
    fun p => (hu _).mul (hu' _), ?_⟩
  · refine (((hc p.1).2.prod (hc' p.2).2).image (fun q => q.1 * q.2)).subset ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨(c p.1 n, c' p.2 n), ⟨⟨n, rfl⟩, ⟨n, rfl⟩⟩, rfl⟩
  filter_upwards [he, he', hC, hD, hN.tendsto_atTop.eventually (exp_reserve A 3)]
    with n hn hn' hfn hgn hh
  have h1 : ‖f n‖ ≤ Real.exp (((C+D : ℕ) : ℝ) * N n) :=
    hfn.trans (Real.exp_le_exp.mpr (by gcongr; omega))
  have h2 : ‖g n‖ ≤ Real.exp (((C+D : ℕ) : ℝ) * N n) :=
    hgn.trans (Real.exp_le_exp.mpr (by gcongr; omega))
  have h3 := mul_error h1 h2 (Real.one_le_exp (by positivity)) hn hn'
    (Real.exp_le_one_iff.mpr (by
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by positivity)))
  rw [← Real.exp_add, show (((C+D : ℕ) : ℝ) * N n +
      -((A+1+(C+D) : ℕ) : ℝ) * N n) = -(A+1 : ℝ) * N n by push_cast; ring] at h3
  rw [Pi.mul_apply, Fintype.sum_prod_type]
  convert h3.trans hh using 3
  simp only [Finset.sum_mul, Finset.mul_sum, Prod.map_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  ring

/-- Ring of represented sequences of at most exponential growth. -/
def repRing (N : ℕ → ℕ) (hN : StrictMono N) (K : NumField) [NumberField K] (m : ℕ) :
    Subring (ℕ → ℂ) where
  carrier := {f | VarRep N K m f ∧ ExpO N f}
  one_mem' := ⟨VarRep.exact hN (HeightO.const hN 1) (fun _ => one_mem _), ExpO.const hN 1⟩
  zero_mem' := ⟨VarRep.exact hN (HeightO.const hN 0) (fun _ => zero_mem _), ExpO.const hN 0⟩
  add_mem' hf hg := ⟨hf.1.add hN hg.1, hf.2.add hN hg.2⟩
  mul_mem' hf hg := ⟨hf.1.mul hN hg.1 hf.2 hg.2, hf.2.mul hg.2⟩
  neg_mem' := by
    intro z hz
    have h : VarRep N K m (fun _ => -1) :=
      VarRep.exact hN (HeightO.const hN _) fun _ => neg_mem (one_mem _)
    have h' := ExpO.const hN (-1)
    rw [← neg_one_mul z]
    exact ⟨h.mul hN hz.1 h' hz.2, h'.mul hz.2⟩

end Champernowne
