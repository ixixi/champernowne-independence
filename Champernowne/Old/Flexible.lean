module

public import Champernowne.Core.Basic
public import OrbitProof.Orbit.Field
public import OrbitProof.Orbit.Subsequence

/-!
# Flexible approximation at a common sequence of scales

This adapts OrbitProof.Orbit.Basic, Joint, Families and Field (revision
a3d8ac123c83) to the simultaneous scale ceil(N i / σ). The field, small
variables and degree bound have to be fixed before σ and the accuracy.
-/

@[expose] public noncomputable section

namespace Champernowne.Old

open OrbitProof MvPolynomial Filter NumberField IntermediateField
open scoped Topology

def large (N : ℕ → ℕ) (σ : ℝ) (i : ℕ) : ℕ := ⌈(N i : ℝ) / σ⌉₊

theorem large_tendsto {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {σ : ℝ} (hσ : 0 < σ) : Tendsto (large N σ) atTop atTop :=
  tendsto_nat_ceil_atTop.comp ((tendsto_natCast_atTop_atTop.comp hN).atTop_div_const hσ)

variable {ι κ : Type}

/-- Data chosen after fixing the precision and the height budget. -/
def ApproxOn (R : ℕ → ℕ) (F : IntermediateField ℚ ℂ) (m : ℕ) (Y : Type) (D : ℕ)
    (C σ A : ℝ) (u : ι → ℂ) : Prop :=
  ∃ (Z T : Type) (_ : Finite Z) (_ : Finite T) (U : ℕ)
    (P : T → Formula F Y Z ι) (t : ℕ → T) (y : ℕ → Y → F) (z : ℕ → Z → F),
    (∀ j, (P j).Bounded D U) ∧
    (∀ j, IsAux m (fun i => R i) (fun i => z i j)) ∧
    ∀ᶠ i in atTop, (∀ j, absLogHeight₁ (y i j : ℂ) ≤ C * σ * R i) ∧
      (P (t i)).Approx (y i) (z i) u (Real.exp (-A * R i))

/-- Definition 2.2. The degree and number of small-height variables are fixed
before either of the two real parameters. -/
def AdmissibleOn (N : ℕ → ℕ) (u : ι → ℂ) : Prop :=
  ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (_ : IsGalois ℚ F)
    (m : ℕ) (_ : 0 < m) (Y : Type) (_ : Finite Y) (D : ℕ) (C : ℝ), 0 < C ∧
    ∀ σ : ℝ, 0 < σ → σ ≤ 1 → ∀ A : ℝ, 1 ≤ A → ApproxOn (large N σ) F m Y D C σ A u

/-- The membership predicate before proving closure under the field operations. -/
def MemberOn (N : ℕ → ℕ) (x : ℂ) : Prop := AdmissibleOn N (fun _ : Unit => x)


variable {F G : NumField} {m n D D' : ℕ} {Y Y' : Type}
  {C C' σ A : ℝ} {u : ι → ℂ} {v : κ → ℂ} {N R : ℕ → ℕ} {x y : ℂ}

theorem of_admissible (hN : Tendsto N atTop atTop) (hu : Admissible u) :
    AdmissibleOn N u := by
  obtain ⟨F, hn, hg, m, hm, Y, hY, D, C, hc, h⟩ := hu
  refine ⟨F, hn, hg, m, hm, Y, hY, D, C, hc, fun σ hs hs' A hA => ?_⟩
  obtain ⟨Z, T, hZ, hT, U, P, t, a, b, hb, hz, ha⟩ := h σ hs hs' A hA
  have ht := large_tendsto hN hs
  exact ⟨Z, T, hZ, hT, U, P, t ∘ large N σ, a ∘ large N σ, b ∘ large N σ, hb,
    fun j => (hz j).subseq ht, ht.eventually ha⟩

theorem ApproxOn.joint (hu : ApproxOn R F m Y D C σ A u)
    (hv : ApproxOn R G n Y' D' C' σ A v) (hs : 0 < σ) :
    ApproxOn R (F ⊔ G) (m*n) (Y ⊕ Y') (D+D') (max C C') σ A (Sum.elim u v) := by
  obtain ⟨Z, T, _, _, U, P, t, y, z, hb, hz, ha⟩ := hu
  obtain ⟨Z', T', _, _, U', P', t', y', z', hb', hz', ha'⟩ := hv
  let f := inclusion (le_sup_left : F ≤ F ⊔ G)
  let g := inclusion (le_sup_right : G ≤ F ⊔ G)
  let yy (i : ℕ) := Sum.elim (f ∘ y i) (g ∘ y' i)
  let zz (i : ℕ) := Sum.elim (f ∘ z i) (g ∘ z' i)
  refine ⟨Z ⊕ Z', T × T', inferInstance, inferInstance, U + U',
    fun j => ((P j.1).extend le_sup_left Sum.inl Sum.inl).joint
      ((P' j.2).extend le_sup_right Sum.inr Sum.inr),
    fun i => (t i, t' i), yy, zz, ?_, ?_, ?_⟩
  · intro j
    exact ((hb j.1).extend le_sup_left Sum.inl_injective Sum.inl_injective).joint
      ((hb' j.2).extend le_sup_right Sum.inr_injective Sum.inr_injective)
  · rintro (j|j)
    · exact (hz j).of_dvd (dvd_mul_right m n)
    · exact (hz' j).of_dvd (dvd_mul_left n m)
  · filter_upwards [ha, ha'] with i hi hi'
    refine ⟨?_, ?_⟩
    · rintro (j|j)
      · exact (hi.1 j).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le) (Nat.cast_nonneg _))
      · exact (hi'.1 j).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le) (Nat.cast_nonneg _))
    · exact (hi.2.extend le_sup_left Sum.inl Sum.inl (yy i) (zz i)
        (fun _ => rfl) (fun _ => rfl)).joint
        (hi'.2.extend le_sup_right Sum.inr Sum.inr (yy i) (zz i) (fun _ => rfl) (fun _ => rfl))

theorem AdmissibleOn.joint (hu : AdmissibleOn N u) (hv : AdmissibleOn N v) : AdmissibleOn N (Sum.elim u v) := by
  obtain ⟨F, _, _, m, hm, Y, _, D, C, hc, h⟩ := hu
  obtain ⟨G, _, _, n, hn, Y', _, D', C', hc', h'⟩ := hv
  refine ⟨F ⊔ G, {}, {}, m*n, mul_pos hm hn, Y ⊕ Y', inferInstance, D+D', max C C',
    hc.trans_le (le_max_left _ _), ?_⟩
  intro σ hs hs' A hA
  exact (h σ hs hs' A hA).joint (h' σ hs hs' A hA) hs

/-- Taking components requires no change to the parameters. -/
theorem AdmissibleOn.comp (h : AdmissibleOn N u) (f : κ → ι) : AdmissibleOn N (u ∘ f) := by
  obtain ⟨F, hn, hg, m, hm, Y, hY, D, C, hc, h⟩ := h
  refine ⟨F, hn, hg, m, hm, Y, hY, D, C, hc, fun σ hs hs' A hA => ?_⟩
  obtain ⟨Z, T, hZ, hT, U, P, t, y, z, hb, hz, ha⟩ := h σ hs hs' A hA
  refine ⟨Z, T, hZ, hT, U, fun j => ⟨(P j).den, (P j).num ∘ f⟩, t, y, z,
    fun j => ⟨(hb j).1, fun i => (hb j).2 (f i)⟩, hz, ?_⟩
  filter_upwards [ha] with i hi
  exact ⟨hi.1, hi.2.1, fun j => hi.2.2 (f j)⟩

theorem admissibleOn_iff (hN : Tendsto N atTop atTop) [Finite ι] : AdmissibleOn N u ↔ ∀ i, MemberOn N (u i) := by
  refine ⟨fun h i => h.comp (fun _ : Unit => i), ?_⟩
  revert u
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro u hu
    have h := (ih (u := u ∘ e) (fun i => hu (e i))).comp e.symm
    simpa [Function.comp_def] using h
  | h_empty =>
    intro u _
    have h : AdmissibleOn N (fun _ : Unit => (0 : ℂ))  :=
      of_admissible hN (IsOrbit.algebraic (zero_mem _))
    convert h.comp (fun _ : PEmpty => ()) using 1
    funext i
    exact i.elim
  | h_option ih =>
    intro u hu
    have h := (ih (u := u ∘ some) (fun i => hu (some i))).joint (hu none)
    convert h.comp (fun j => Option.elim j (Sum.inr ()) Sum.inl) using 1
    funext j
    cases j <;> rfl

/-- A common observation used for the three rational operations. -/
private theorem transform (hN : Tendsto N atTop atTop) (h : AdmissibleOn N u) (d : ℕ → ℕ)
    (op : ∀ {F : IntermediateField ℚ ℂ} {Y Z : Type}, Formula F Y Z ι → Formula F Y Z Unit)
    (deg : ∀ {F : IntermediateField ℚ ℂ} {Y Z : Type} {P : Formula F Y Z ι} {D U : ℕ},
      P.Bounded D U → (op P).Bounded (d D) (d U))
    (err : ∀ A : ℝ, 1 ≤ A → ∀ᶠ i : ℕ in atTop, ∀ {F : IntermediateField ℚ ℂ}
      {Y Z : Type} {P : Formula F Y Z ι} {a : Y → F} {b : Z → F},
      P.Approx a b u (Real.exp (-(A+1)*i)) →
        (op P).Approx a b (fun _ => x) (Real.exp (-A*i))) : MemberOn N x := by
  obtain ⟨F, hn, hg, m, hm, Y, hY, D, C, hc, h⟩ := h
  refine ⟨F, hn, hg, m, hm, Y, hY, d D, C, hc, fun σ hs hs' A hA => ?_⟩
  obtain ⟨Z, T, hZ, hT, U, P, t, a, b, hb, hz, ha⟩ := h σ hs hs' (A+1) (by linarith)
  refine ⟨Z, T, hZ, hT, d U, fun j => op (P j), t, a, b, fun j => deg (hb j), hz, ?_⟩
  filter_upwards [ha, (large_tendsto hN hs).eventually (err A hA)] with i hi he
  exact ⟨hi.1, he hi.2⟩

theorem MemberOn.add (hN : Tendsto N atTop atTop) (hx : MemberOn N x) (hy : MemberOn N y) : MemberOn N (x+y) := by
  apply transform hN (AdmissibleOn.joint hx hy) id
    (fun P => ⟨P.den, fun _ => P.num (.inl ()) + P.num (.inr ())⟩)
    (fun h => ⟨h.1, fun _ => (h.2 _).add (h.2 _)⟩)
  intro A _
  filter_upwards [exp_reserve A 2] with i hi F Y Z P a b h
  refine ⟨h.1, fun _ => ?_⟩
  simp only [map_add, IntermediateField.coe_add, add_div, add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add (h.2 (.inl ())) (h.2 (.inr ()))).trans
    (by rw [two_mul] at hi; exact hi))

private theorem norm_mul_error {a b x y : ℂ} {e : ℝ}
    (ha : ‖a-x‖ ≤ e) (hb : ‖b-y‖ ≤ e) (he : e ≤ 1) :
    ‖a*b-x*y‖ ≤ (‖x‖+1+‖y‖)*e := by
  have hA : ‖a‖ ≤ ‖x‖ + 1 := by linarith [norm_sub_norm_le a x]
  rw [show a*b-x*y = a*(b-y) + (a-x)*y by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, add_mul, mul_comm ‖y‖]
  exact add_le_add (mul_le_mul hA hb (norm_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _))

theorem MemberOn.mul (hN : Tendsto N atTop atTop) (hx : MemberOn N x) (hy : MemberOn N y) : MemberOn N (x*y) := by
  apply transform hN (AdmissibleOn.joint hx hy) (fun d => d+d)
    (fun P => ⟨P.den * P.den, fun _ => P.num (.inl ()) * P.num (.inr ())⟩)
    (fun h => ⟨h.1.mul h.1, fun _ => (h.2 _).mul (h.2 _)⟩)
  intro A hA
  filter_upwards [exp_reserve A (‖x‖ + 1 + ‖y‖)] with i hi F Y Z P a b h
  have he : Real.exp (-(A+1)*i) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  refine ⟨by simpa only [map_mul] using mul_ne_zero h.1 h.1, fun _ => ?_⟩
  simp only [map_mul, IntermediateField.coe_mul, ← div_mul_div_comm]
  exact (norm_mul_error (h.2 (.inl ())) (h.2 (.inr ())) he).trans hi

private theorem norm_inv_error {a x : ℂ} {e : ℝ} (hx : x ≠ 0)
    (ha : ‖a-x‖ ≤ e) (he : e < ‖x‖/2) :
    a ≠ 0 ∧ ‖a⁻¹-x⁻¹‖ ≤ (‖x‖/2*‖x‖)⁻¹*e := by
  have hp := norm_pos_iff.mpr hx
  have hA : ‖x‖/2 ≤ ‖a‖ := by linarith [norm_sub_norm_le x a, norm_sub_rev x a]
  have h0 : a ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨h0, ?_⟩
  rw [inv_sub_inv h0 hx, norm_div, norm_mul, norm_sub_rev, inv_mul_eq_div]
  exact div_le_div₀ (le_trans (norm_nonneg _) ha) ha (by positivity)
    (mul_le_mul_of_nonneg_right hA hp.le)

theorem MemberOn.inv (hN : Tendsto N atTop atTop) (hx : MemberOn N x) : MemberOn N x⁻¹ := by
  by_cases h0 : x = 0
  · simpa [h0] using hx
  apply transform hN hx id (fun P => ⟨P.num (), fun _ => P.den⟩)
    (fun h => ⟨h.2 (), fun _ => h.1⟩)
  intro A hA
  have hp := norm_pos_iff.mpr h0
  filter_upwards [exp_reserve A (‖x‖/2*‖x‖)⁻¹,
    (exp_accuracy (A := A+1) (by linarith)).eventually (gt_mem_nhds (half_pos hp))]
    with i hi he F Y Z P a b h
  have hn := norm_inv_error h0 (h.2 ()) he
  refine ⟨?_, fun _ => ?_⟩
  · exact fun e => hn.1 (by simp [e])
  · simpa only [inv_div] using hn.2.trans hi

/-- The flexible approximation field for a given sequence of indices. -/
def fieldOn (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) : IntermediateField k ℂ where
  carrier := {z | MemberOn N z}
  mul_mem' := MemberOn.mul hN
  add_mem' := MemberOn.add hN
  inv_mem' := fun _ h => MemberOn.inv hN h
  algebraMap_mem' := fun z => of_admissible hN (IsOrbit.algebraic z.property)
  zero_mem' := of_admissible hN (IsOrbit.algebraic (zero_mem _))
  one_mem' := of_admissible hN (IsOrbit.algebraic (one_mem _))


theorem old_le_fieldOn (hN : Tendsto N atTop atTop) :
    orbitField ≤ fieldOn N hN := fun _ h => of_admissible hN h

end Champernowne.Old
