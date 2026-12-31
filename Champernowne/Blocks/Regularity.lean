module

public import Champernowne.Blocks.Coordinates
public import Champernowne.Blocks.Principal
public import Champernowne.Blocks.Collision
public import Champernowne.Blocks.Independence

/-!
# Regular rings for the block coefficients
-/

@[expose] public noncomputable section

namespace Champernowne.Blocks

open Filter Poles
open Support (frame)
variable {F : Ultrafilter ℕ} {M : ℕ → ℕ} (K : NumField) [NumberField K]
variable (hM : Tendsto M (F : Filter ℕ) atTop)

local notation "L" => SeqField F K

theorem base_inv_mem (b : Base) : (b.val : L)⁻¹ ∈ ((frame K hM).R₀) := by
  simpa using ((frame K hM).R₀).algebraMap_mem ((b.val : K)⁻¹)

theorem Z_mem (b : Base) (s : ℕ) : (b.val : L)^s * Z F K M b ∈ ((frame K hM).R₀) := by
  obtain ⟨g,c,_,he,_⟩ := Z_degree K hM b
  rw [he]
  exact ((frame K hM).R₀).mul_mem (((frame K hM).R₀).pow_mem (natCast_mem _ _) _)
    (((frame K hM).R₀).smul_mem ((frame K hM).u_mem g) c)

theorem U_mem (b : Base) (t : ℕ) : U F K M b t ∈ ((frame K hM).R₀) := by
  obtain ⟨g,c,_,he,_⟩ := U_degree K hM b t
  rw [he]
  exact ((frame K hM).R₀).smul_mem ((frame K hM).u_mem g) c

theorem U_unit (b : Base) (t : ℕ) : U F K M b t ≠ 0 ∧ (U F K M b t)⁻¹ ∈ ((frame K hM).R₀) := by
  obtain ⟨g,c,hc,he,_⟩ := U_degree K hM b t
  rw [he, Algebra.smul_def, mul_inv_rev]
  exact ⟨mul_ne_zero ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hc)
    ((frame K hM).u_ne g), ((frame K hM).R₀).mul_mem ((frame K hM).u_inv_mem g)
      (by rw [← map_inv₀]; exact ((frame K hM).R₀).algebraMap_mem _)⟩

/-- Each element uses finitely many block denominators. -/
def fixedRing : Subring L :=
  Subring.closure ((((frame K hM).R₀) : Set L) ∪ {x | ∃ (b : Base) (s : ℕ),
    x = ((b.val : L)^s * Z F K M b - 1)⁻¹})

theorem fixed_mem {x : L} (hx : x ∈ ((frame K hM).R₀)) : x ∈ fixedRing K hM :=
  Subring.subset_closure (Or.inl hx)

theorem fixed_inv (b : Base) (s : ℕ) :
    ((b.val : L)^s * Z F K M b - 1)⁻¹ ∈ fixedRing K hM :=
  Subring.subset_closure (Or.inr ⟨b,s,rfl⟩)

omit [NumberField K] in
theorem z_succ (F : Ultrafilter ℕ) (M : ℕ → ℕ) (b : Base) (t : ℕ) :
    (b.val : SeqField F K) * ((b.val : SeqField F K)^t * Z F K M b) =
      (b.val : SeqField F K)^(t+1) * Z F K M b := by rw [pow_succ', mul_assoc]

theorem series_mem {ι : Base → Type} (σ : (b : Base) → ι b → Mask) (a : Label ι) (z : ℝ) :
    (series K hM σ a).coeff z ∈ fixedRing K hM := by
  unfold series
  by_cases h : z ∈ Set.range (wt hM a.fst)
  · obtain ⟨t, rfl⟩ := h
    rw [formalSeries_coeff]
    exact (fixedRing K hM).mul_mem (fixed_mem K hM (U_mem K hM _ _))
      (jump_mem a.fst _ _ _ (fixed_mem K hM (base_inv_mem K hM _))
        (fixed_mem K hM (Z_mem K hM _ _)) (fixed_inv K hM _ _)
        (by rw [z_succ]; exact fixed_inv K hM _ _))
  · rw [formalSeries_zero _ _ _ h]
    exact zero_mem _

/-- The single parameter used at the front of the block. -/
def parameter (F : Ultrafilter ℕ) (M : ℕ → ℕ) (b : Base) (t : ℕ) : SeqField F K :=
  (b.val : SeqField F K)^(t+1) * Z F K M b - 1

structure LocalRings (b : Base) where
  V : ℕ → Subring L
  regular : ∀ t, ∀ x ∈ ((frame K hM).R₀), x ∈ V t
  inverse : ∀ t (c : Base) s,
    (c.val : L)^s * Z F K M c ≠ (b.val : L)^(t+1) * Z F K M b →
      ((c.val : L)^s * Z F K M c - 1)⁻¹ ∈ V t
  eventual : ∀ x ∈ fixedRing K hM, ∀ᶠ t in atTop, x ∈ V t
  avoid : ∀ x ∈ fixedRing K hM, x ≠ 0 →
    ∀ᶠ t in atTop, ∀ y ∈ V t, x ≠ parameter K F M b t * y

theorem localRings_nonempty (b : Base) : Nonempty (LocalRings K hM b) := by
  obtain ⟨φ,hφ⟩ := scaling_intertwines K hM
  let Y := fun t : ℕ => ((b.val : L)^(t+1) * Z F K M b)⁻¹
  have hn (t) : Y t ≠ 0 := inv_ne_zero (Z_at_ne K F M b _)
  have hi : Function.Injective Y := by
    intro s t h
    exact Nat.succ.inj (Z_at_injective K F M b (inv_injective h))
  let T := fun t => scale (frame K hM) φ (Y t)
  have hs (t : ℕ) (c : Base) (s : ℕ)
      (he : (c.val : L)^s * Z F K M c ≠ (b.val : L)^(t+1) * Z F K M b) :
      Safe ((frame K hM).R₀) T t ((c.val : L)^s * Z F K M c - 1) := by
    refine ⟨Y t * ((c.val : L)^s * Z F K M c) - 1, sub_ne_zero.mpr ?_, hφ _ (hn _) c s⟩
    unfold Y
    exact fun h => he ((inv_mul_eq_one₀ (Z_at_ne K F M b _)).mp h).symm
  have hw : fixedRing K hM ≤ regular ((frame K hM).R₀) T atTop := by
    apply Subring.closure_le.mpr
    rintro x (hx|⟨c,s,rfl⟩)
    · exact regular_mem ((frame K hM).R₀) T hx _
    · apply regular_inv ((frame K hM).R₀) T
        (((frame K hM).R₀).sub_mem (Z_mem K hM c s) ((frame K hM).R₀).one_mem)
        (sub_ne_zero.mpr (Z_at_ne_one K hM c s))
      by_cases h : ∃ v, (c.val : L)^s * Z F K M c = (b.val : L)^(v+1) * Z F K M b
      · obtain ⟨v,hv⟩ := h
        filter_upwards [eventually_gt_atTop v] with t ht
        exact hs _ _ _ (fun he => ht.ne (Nat.succ.inj (Z_at_injective K F M b (hv.symm.trans he))))
      · exact Eventually.of_forall (fun t => hs _ _ _ (fun he => h ⟨t,he⟩))
  have hp (t) (x : L) (hx : x ∈ ((frame K hM).R₀)) : T t (parameter K F M b t * x) = 0 := by
    unfold parameter T
    rw [hφ _ (hn t) _ _ _ hx, show Y t * _ = 1 from inv_mul_cancel₀ (Z_at_ne K F M b _),
      sub_self, zero_mul]
  exact ⟨⟨fun t => regular ((frame K hM).R₀) T (pure t), fun _ _ hx => regular_mem ((frame K hM).R₀) T hx _,
    fun t c s h => regular_inv ((frame K hM).R₀) T
      (((frame K hM).R₀).sub_mem (Z_mem K hM c s) ((frame K hM).R₀).one_mem)
      (sub_ne_zero.mpr (Z_at_ne_one K hM c s)) (eventually_pure.mpr (hs t c s h)),
    fun _ hx => regular_eventually ((frame K hM).R₀) T (hw hx),
    fun _ hx h => regular_avoid ((frame K hM).R₀) T (fun _ => scale_ne_eventually (frame K hM) φ Y hn hi)
      _ hp (hw hx) h⟩⟩

end Champernowne.Blocks
