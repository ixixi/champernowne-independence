module

public import Champernowne.Main.Intersection

/-! # Splitting monomials between the left and right families -/

@[expose] public noncomputable section

namespace Champernowne

open OrbitProof MvPolynomial

namespace Split

variable {α β V J I : Type}

theorem independent [Fintype J] [Fintype I] {κ : J → ℂ} {z : I → ℂ}
    (hκ : ∀ j, κ j ∈ (⊥ : CoeffField)) (hli : LinearIndependent k κ)
    (hz : LinearIndependent k z) :
    LinearIndependent k (fun p : J × I => κ p.1 * z p.2) := by
  classical
  choose c hc using fun j => IntermediateField.mem_bot.mp (hκ j)
  rw [Fintype.linearIndependent_iff] at hli hz ⊢
  intro g hg
  let u (i : I) := ∑ j, g (j,i) * c j
  have he : ∑ i, u i • z i = 0 := by
    rw [← hg, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [u, Algebra.smul_def, map_sum, map_mul, hc, Finset.sum_mul, mul_assoc]
  intro p
  have h := congrArg (algebraMap k ℂ) (hz u he p.2)
  simp only [u, map_sum, map_mul, hc, map_zero] at h
  apply hli (fun j => g (j,p.2)) _ p.1
  simpa only [Algebra.smul_def] using h

theorem product (f : α → ℂ) (z : β → ℂ) (e : V ↪ β ⊕ α) (μ : V →₀ ℕ) :
    powers (Sum.elim z f ∘ e) μ =
      powers z (Finsupp.sumFinsuppEquivProdFinsupp (μ.embDomain e)).1 *
      powers f (Finsupp.sumFinsuppEquivProdFinsupp (μ.embDomain e)).2 := by
  have h (m : β ⊕ α →₀ ℕ) : powers (Sum.elim z f) m =
      powers z (Finsupp.sumFinsuppEquivProdFinsupp m).1 *
      powers f (Finsupp.sumFinsuppEquivProdFinsupp m).2 := by
    obtain ⟨⟨u,v⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective m
    rw [Equiv.apply_symm_apply]
    simp only [powers, eval_monomial, one_mul, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply,
      Finsupp.prod_sumElim]
    rfl
  rw [← h]
  simp only [powers, eval_monomial, one_mul, Finsupp.prod_embDomain]
  rfl

theorem separate [Fintype V] (f : α → ℂ) (z : β → ℂ) (X : V ↪ β ⊕ α) :
    ∃ (W : Type) (_ : Fintype W) (Y : W ↪ α)
      (e : (V →₀ ℕ) ↪ (β →₀ ℕ) × (W →₀ ℕ)),
      ∀ μ, powers (Sum.elim z f ∘ X) μ =
        powers z (e μ).1 * powers (f ∘ Y) (e μ).2 := by
  classical
  let T : Set α := Sum.inr ⁻¹' Set.range X
  have hT : T.Finite := (Set.finite_range X).preimage Sum.inr_injective.injOn
  let Y : T ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  let i (v : V) : β ⊕ T :=
    match h : X v with
    | .inl b => .inl b
    | .inr a => .inr ⟨a, v, h⟩
  have hi (v : V) : Sum.map id Y (i v) = X v := by
    unfold i
    split <;> rename_i heq <;> exact heq.symm
  let e : V ↪ β ⊕ T := ⟨i, fun v w h => X.injective
    ((hi v).symm.trans ((congrArg (Sum.map id Y) h).trans (hi w)))⟩
  refine ⟨T, hT.fintype, Y,
    ⟨fun μ => Finsupp.sumFinsuppEquivProdFinsupp (μ.embDomain e),
      Finsupp.sumFinsuppEquivProdFinsupp.injective.comp (Finsupp.embDomain_injective e)⟩, ?_⟩
  have he : Sum.elim z f ∘ X = Sum.elim z (f ∘ Y) ∘ e := by
    funext v
    rw [Function.comp_apply, ← hi v]
    change Sum.elim z f (Sum.map id Y (i v)) = Sum.elim z (f ∘ Y) (i v)
    cases i v <;> rfl
  intro μ
  rw [he]
  exact product _ _ _ _


variable {W L : Type}

def pad (S : Finset (V →₀ ℕ)) (e : (V →₀ ℕ) ↪ (β →₀ ℕ) × (W →₀ ℕ))
    (a : J → (V →₀ ℕ) → L → ℂ) (j : J) (t : (β →₀ ℕ) × (W →₀ ℕ)) : L → ℂ :=
  Function.extend (fun μ : S => e μ.val) (fun μ => a j μ.val) (fun _ _ => 0) t

theorem pad_mem (S : Finset (V →₀ ℕ)) (e : (V →₀ ℕ) ↪ (β →₀ ℕ) × (W →₀ ℕ))
    (a : J → (V →₀ ℕ) → L → ℂ) (j : J) (μ : V →₀ ℕ) (hμ : μ ∈ S) :
    pad S e a j (e μ) = a j μ :=
  (e.injective.comp (Subtype.val_injective (p := (· ∈ S)))).extend_apply
    (fun μ => a j μ.val) (fun _ _ => 0) ⟨μ, hμ⟩

theorem pad_out (S : Finset (V →₀ ℕ)) (e : (V →₀ ℕ) ↪ (β →₀ ℕ) × (W →₀ ℕ))
    (a : J → (V →₀ ℕ) → L → ℂ) (j : J) (t : (β →₀ ℕ) × (W →₀ ℕ))
    (ht : t ∉ Set.range (fun μ : S => e μ.val)) :
    pad S e a j t = 0 := Function.extend_apply' _ _ _ ht

theorem poly_sum [Fintype L] [Fintype J]
    (S : Finset (V →₀ ℕ)) (e : (V →₀ ℕ) ↪ (β →₀ ℕ) × (W →₀ ℕ))
    (U : Finset (β →₀ ℕ)) (T : Finset (W →₀ ℕ))
    (hu : ∀ μ ∈ S, (e μ).1 ∈ U) (ht : ∀ μ ∈ S, (e μ).2 ∈ T)
    (x : V → ℂ) (z : β → ℂ) (y : W → ℂ)
    (hx : ∀ μ, powers x μ = powers z (e μ).1 * powers y (e μ).2)
    (a : J → (V →₀ ℕ) → L → ℂ) (b : L → ℂ) (κ : J → ℂ) :
    PolySum S κ (combine b a) x =
    PolySum T (fun p : J × U => κ p.1 * powers z p.2.val)
      (combine b (fun p ν => pad S e a p.1 (p.2.val, ν))) y := by
  classical
  let emb (μ : S) : U × T :=
    (⟨(e μ).1, hu μ μ.property⟩, ⟨(e μ).2, ht μ μ.property⟩)
  have hi : Function.Injective emb := by
    intro μ ν he
    exact Subtype.ext (e.injective (Prod.ext (congrArg (fun p => p.1.val) he)
      (congrArg (fun p => p.2.val) he)))
  unfold PolySum
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  let G (p : U × T) := (κ j * powers z p.1.val) *
    ((∑ l, pad S e a j (p.1.val, p.2.val) l * b l) * powers y p.2.val)
  calc
    _ = ∑ p, G p := by
      rw [Finset.mul_sum, Finset.sum_subtype S (fun μ => Iff.rfl)]
      apply Fintype.sum_of_injective emb hi
      · intro p hp
        have h : (p.1.val, p.2.val) ∉ Set.range (fun μ : S => e μ.val) := by
          rintro ⟨μ, h⟩
          exact hp ⟨μ, Prod.ext (Subtype.ext (congrArg Prod.fst h))
            (Subtype.ext (congrArg Prod.snd h))⟩
        simp only [G, pad_out S e a j _ h, Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero]
      · intro μ
        change κ j * (combine b a j μ.val * powers x μ.val) =
          κ j * powers z (e μ).1 * ((∑ l, pad S e a j (e μ) l * b l) * powers y (e μ).2)
        rw [pad_mem S e a j _ μ.property, hx]
        unfold combine
        ring
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, Finset.sum_subtype T (fun ν => Iff.rfl)]
      rfl

end Split

end Champernowne
