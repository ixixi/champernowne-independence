module

public import Champernowne.Core.Uniform

/-! # Translation by sequences of bounded height

We work with polynomials whose coefficients are actual sequences.  The inverse
translation preserves rapid decay of every coefficient.  This avoids a choice
of a norm on a varying family of translates.
-/

@[expose] public noncomputable section

namespace Champernowne

open Filter OrbitProof MvPolynomial

variable {α V J : Type} {Ω : CoeffField} {N : ℕ → ℕ} {K : NumField} {m : ℕ}
variable {f : α → ℕ → ℂ}

theorem Sequential.rapid_coeff [Fintype V] [Fintype J] [NumberField K]
    (hf : Sequential f Ω) (hN : StrictMono N) (X : V ↪ α) (κ : J → ℂ)
    (hκ : ∀ j, κ j ∈ Ω) (hli : LinearIndependent k κ) (hm : 0 < m)
    (S : Finset (V →₀ ℕ)) (b : J → (V →₀ ℕ) → ℕ → ℂ)
    (hb : ∀ j μ, μ ∈ S → VarRep N K m (b j μ))
    (he : Rapid N (fun n => PolySum S κ (fun j μ => b j μ n) (fun v => f (X v) (N n)))) :
    ∀ j μ, μ ∈ S → Rapid N (b j μ) := by
  intro j μ hμ A
  by_contra h
  obtain ⟨φ, hφ, hh⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  refine hf (N ∘ φ) (hN.comp hφ) V J X κ hκ hli K m hm S
    (fun i ν => b i ν ∘ φ) (fun i ν hν => (hb i ν hν).reindex hφ.tendsto_atTop)
    ⟨A, Eventually.of_forall fun n => ⟨j, μ, hμ, (lt_of_not_ge (hh n)).le⟩⟩
    fun k => hφ.tendsto_atTop.eventually (he k)

section Shift

variable {R : Type} [CommRing R]

def shift (a : V → R) : MvPolynomial V R →ₐ[R] MvPolynomial V R :=
  bind₁ fun v => C (a v) + X v

theorem shift_inverse (a : V → R) (p : MvPolynomial V R) : shift (-a) (shift a p) = p := by
  simp [shift, bind₁_bind₁, bind₁_X_right, ← add_assoc, bind₁_X_left]

theorem eval_shift (a : V → R) (p : MvPolynomial V R) (ρ : R →+* ℂ) (x : V → ℂ) :
    eval₂Hom ρ x (shift a p) = eval₂Hom ρ (fun v => ρ (a v) + x v) p := by
  simp [shift, eval₂Hom_bind₁]

theorem eval_sum (p : MvPolynomial V R) (ρ : R →+* ℂ) (x : V → ℂ)
    (S : Finset (V →₀ ℕ)) (hs : p.support ⊆ S) :
    eval₂Hom ρ x p = ∑ μ ∈ S, ρ (p.coeff μ) * eval x (monomial μ 1) := by
  have he : ∑ μ ∈ S, monomial μ (p.coeff μ) = p :=
    (Finset.sum_subset hs (fun μ _ h => by rw [notMem_support_iff.mp h, map_zero])).symm.trans
      p.support_sum_monomial_coeff
  conv_lhs => rw [← he]
  simp only [map_sum, eval₂Hom_monomial, eval_monomial, one_mul]

end Shift

section Rep

variable [NumberField K] {hN : StrictMono N}

private theorem shift_rapid (a : V → repRing N hN K m) (p : MvPolynomial V (repRing N hN K m))
    (h : ∀ μ, Rapid N (p.coeff μ).val) (ν : V →₀ ℕ) :
    Rapid N ((shift a p).coeff ν).val := by
  rw [p.as_sum]
  simp only [shift, map_sum, bind₁_monomial, coeff_sum, coeff_C_mul]
  change Rapid N ((repRing N hN K m).subtype _)
  rw [map_sum]
  refine Rapid.sum hN _ _ fun μ _ => ?_
  rw [map_mul]
  apply (h μ).mul_expO
  exact (show ∀ z : repRing N hN K m, ExpO N ((repRing N hN K m).subtype z) from
    fun z => z.property.2) _

private def readAt (n : ℕ) : repRing N hN K m →+* ℂ :=
  (Pi.evalRingHom (fun _ : ℕ => ℂ) n).comp (repRing N hN K m).subtype

private theorem poly_rapid [Fintype V] [Fintype J]
    (hf : Sequential f Ω) (X : V ↪ α) (κ : J → ℂ)
    (hκ : ∀ j, κ j ∈ Ω) (hli : LinearIndependent k κ) (hm : 0 < m)
    (p : J → MvPolynomial V (repRing N hN K m))
    (he : Rapid N (fun n => ∑ j, κ j *
      eval₂Hom (readAt n) (fun v => f (X v) (N n)) (p j))) :
    ∀ j μ, Rapid N ((p j).coeff μ).val := by
  classical
  let S := Finset.univ.biUnion fun j => (p j).support
  have hs (j) : (p j).support ⊆ S :=
    Finset.subset_biUnion_of_mem (fun j => (p j).support) (Finset.mem_univ j)
  have h : Rapid N (fun n => PolySum S κ (fun j μ => ((p j).coeff μ).val n)
      (fun v => f (X v) (N n))) := by
    convert he using 1
    funext n
    exact Finset.sum_congr rfl fun j _ => congrArg (κ j * ·)
      (eval_sum (p j) (readAt n) _ S (hs j)).symm
  intro j μ
  by_cases hμ : μ ∈ S
  · exact hf.rapid_coeff (K := K) hN X κ hκ hli hm S (fun j ν => ((p j).coeff ν).val)
      (fun i ν _ => ((p i).coeff ν).property.1) h j μ hμ
  · rw [notMem_support_iff.mp (fun h => hμ (hs j h))]
    exact rapid_zero _


omit [NumberField K] in
private theorem expO_sum (hN : StrictMono N) {I : Type} (s : Finset I)
    (u : I → ℕ → ℂ) (hu : ∀ i, ExpO N (u i)) : ExpO N (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ExpO.const hN 0
  | @insert i t hi ih => rw [Finset.sum_insert hi]; exact (hu i).add hN ih

theorem VarRep.expO (hN : StrictMono N) {z : ℕ → ℂ} (hz : VarRep N K m z) : ExpO N z := by
  obtain ⟨I, _, y, hy, h⟩ := hz
  obtain ⟨J, _, i, c, u, hc, hu, he⟩ := h 0
  let w : ℕ → ℂ := ∑ j, y (i j) * (c j * u j)
  have hw : ExpO N w := by
    apply expO_sum hN
    intro j
    have hc' : ExpO N (c j) := by
      obtain ⟨C, hC⟩ := ((hc j).2.image (fun a => ‖a‖)).bddAbove
      obtain ⟨D, hD⟩ := exists_nat_gt C
      refine ⟨D, ?_⟩
      filter_upwards [hN.tendsto_atTop.eventually_ge_atTop 1] with n hn
      have hn' : (1:ℝ) ≤ N n := by exact_mod_cast hn
      have ha : ‖c j n‖ ≤ C := hC (Set.mem_image_of_mem _ ⟨n, rfl⟩)
      linarith [Real.add_one_le_exp ((D:ℝ)*N n),
        le_mul_of_one_le_right (Nat.cast_nonneg D) hn']
    exact ((hy _).2.expO (hy _).1).mul (hc'.mul ((hu j).2.1.expO (hu j).1))
  have herr : ExpO N (z - w) := by
    refine ⟨0, ?_⟩
    filter_upwards [he] with n hn
    simpa [w, Finset.sum_apply] using hn
  simpa using herr.add hN hw

end Rep

private theorem rapid_small [Fintype J] (hN : StrictMono N) (S : Finset (V →₀ ℕ))
    (b : J → (V →₀ ℕ) → ℕ → ℂ) (h : ∀ j μ, μ ∈ S → Rapid N (b j μ))
    (D : ℝ) : ∀ᶠ n in atTop, ¬HasSize S (fun j μ => b j μ n) D (N n) := by
  obtain ⟨A, hA⟩ := exists_nat_gt D
  have he : ∀ᶠ n in atTop, ∀ j μ, μ ∈ S →
      ‖b j μ n‖ ≤ Real.exp (-(A:ℝ)*N n) :=
    eventually_all.mpr fun j => (eventually_all_finset S).mpr fun μ hm => h j μ hm A
  filter_upwards [he, hN.tendsto_atTop.eventually_ge_atTop 1] with n hn hp hh
  obtain ⟨j, μ, hμ, hh⟩ := hh
  have hn' : (0:ℝ) < N n := by exact_mod_cast hp
  exact (Real.exp_lt_exp.mpr
    (mul_lt_mul_of_pos_right (neg_lt_neg hA) hn')).not_ge (hh.trans (hn j μ hμ))

/-- A rational prefix of linear height may be subtracted before testing the
sequential assertion. The prefix itself can grow with the scale. -/
theorem Sequential.add_prefix (hf : Sequential f Ω)
    (a : α → ℕ → ℚ) (ha : ∀ v, HeightO id (fun n => (a v n : ℂ))) :
    Sequential (fun v n => (a v n : ℂ) + f v n) Ω := by
  classical
  intro N hN V J hV hJ X κ hκ hli K hK m hm S b hb hs he
  let R := repRing N hN K m
  have hmem (v : V) : (fun n => (a (X v) (N n) : ℂ)) ∈ R := by
    obtain ⟨C, hc⟩ := ha (X v)
    have hh : HeightO N (fun n => (a (X v) (N n) : ℂ)) :=
      ⟨C, hN.tendsto_atTop.eventually hc⟩
    have hK' : ∀ n, (a (X v) (N n) : ℂ) ∈ K := fun n => K.algebraMap_mem _
    exact ⟨VarRep.exact hN hh hK', hh.expO hK'⟩
  let A : V → R := fun v => ⟨_, hmem v⟩
  let c (j : J) (μ : V →₀ ℕ) : R :=
    if h : μ ∈ S then ⟨b j μ, hb j μ h, (hb j μ h).expO hN⟩ else 0
  have hc (j : J) (μ : V →₀ ℕ) (h : μ ∈ S) : (c j μ).val = b j μ := by simp [c, h]
  let p (j : J) : MvPolynomial V R := ∑ μ ∈ S, monomial μ (c j μ)
  have hp : Rapid N (fun n => ∑ j, κ j *
      eval₂Hom (readAt n) (fun v => f (X v) (N n)) (shift A (p j))) := by
    convert he using 1
    funext n
    refine Finset.sum_congr rfl fun j _ => congrArg (κ j * ·) ?_
    rw [eval_shift]
    simp only [p, map_sum, eval₂Hom_monomial, eval_monomial, one_mul]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [← hc j μ hμ]
    rfl
  have hq := poly_rapid hf X κ hκ hli hm (fun j => shift A (p j)) hp
  have hh : ∀ j μ, μ ∈ S → Rapid N (b j μ) := by
    intro j μ hμ
    have hr := shift_rapid (-A) (shift A (p j)) (hq j) μ
    rw [shift_inverse] at hr
    have eq : (p j).coeff μ = c j μ := by
      simp only [p, coeff_sum, coeff_monomial, Finset.sum_ite_eq', ite_eq_left hμ]
    rwa [eq, hc j μ hμ] at hr
  obtain ⟨D, hd⟩ := hs
  obtain ⟨_, h1, h2⟩ := (hd.and (rapid_small hN S b hh D)).exists
  exact h2 h1

end Champernowne
