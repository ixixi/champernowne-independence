module

public import Champernowne.Support.Matrix
public import Champernowne.Support.Boxes
public import Champernowne.Support.Order
public import Champernowne.Support.Columns

/-! # The support-independent estimate

Fix the finite sum, and then a single enlargement of its set of shifts.
The application of the projective theorem takes place with this fixed
finite-dimensional system. Only the resulting numerical inequality is
used when varying the enlargement factor.
-/

@[expose] public noncomputable section
namespace Champernowne.Support

open Filter NumberField OrbitProof Real Finset
open scoped Classical

variable {F : Ultrafilter ℕ} {N : ℕ → ℕ} {K : NumField} [NumberField K]
variable {Γ I : Type} [AddCommGroup Γ] [Fintype I]
variable {Ω : CoeffField}

theorem fixed_box [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (P : UnitFrame K (SeqField F K) Γ)
    (hN : Tendsto N (F : Filter ℕ) atTop) (hΩ : ST₀ Ω)
    (hm : ∀ g, MarkedGerm (P.u g)) (hu : ∀ g, ∃ C, SeqHeight N C (P.u g))
    (hw : ∀ g, Rate N (P.w g) (toComplexSeq F K (P.u g)))
    {E : I → SeqField F K} (hi : LinearIndependent P.R E) {H : ℝ}
    (hE : ∀ i, SeqHeight N H (E i)) {b : I → Γ → ℂ} (hb : ∀ i g, b i g ∈ Ω)
    {s : Finset Γ} {i₀ : I} {g₀ : Γ} (hg : g₀ ∈ s) (hb₀ : b i₀ g₀ ≠ 0)
    (hmin : ∀ g ∈ s, b i₀ g ≠ 0 → g₀ ≤ g)
    {r : ℝ} (hr : Rate N r (formSum P E s b)) {A B : Finset Γ} (hA : A.Nonempty)
    (hAB : ∀ h ∈ A, ∀ g ∈ s, h + g ∈ B) {t : ℝ} (ht : t < r - P.w g₀ - H / mainWeight K) :
    mainWeight K * t * A.card ≤ B.card * ((Fintype.card I : ℝ) * (Fintype.card I + 1) * H) := by
  let hB := fun h hh => hAB h hh g₀ hg
  let p := shiftEmbedding A B i₀ g₀ hB
  let M : A → I × B → ℂ := shiftMatrix P b s
  let z := fun j : I × B => E j.1 * P.u j.2.val
  have : Nonempty (I × B) := ⟨p ⟨hA.choose,hA.choose_spec⟩⟩
  have hli : LinearIndependent ℂ (replaceRows p M).row := by
    apply replaceRows_li
    · exact shiftMatrix_diag P b i₀ hg hb₀ hB
    · exact shiftMatrix_tri P b i₀ hmin hB
  have hratio (a : A) : Rate N (r - P.w g₀ - H / mainWeight K) (rowRatio z (M a) (p a)) := by
    unfold rowRatio z M
    rw [shiftMatrix_sum P b E s hAB a]
    exact shifted_rate P hN hw (hE i₀) hr a.val g₀
  obtain ⟨C,hC⟩ := columns_proj hE (u := fun g : B => P.u g.val) (fun g => hu _)
  obtain ⟨S,hS⟩ := columns_cost hE (u := fun g : B => P.u g.val) (fun g => hm _)
  have h := gain_bound hΩ hN S p M hli (shiftMatrix_mem P b hb s)
    (shifted_independent P hi B) hC hS ht hratio
  simp only [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul] at h
  linarith

theorem pass_boxes (s : Finset Γ) {v C : ℝ} (hC : 0 ≤ C)
    (h : ∀ A B : Finset Γ, A.Nonempty → (∀ a ∈ A, ∀ g ∈ s, a + g ∈ B) →
      v * A.card ≤ B.card * C) : v ≤ C := by
  by_contra! he
  let q := (v+1)/(C+1)
  have hq : 1 < q := (one_lt_div (by positivity)).mpr (by linarith)
  have hq' : q * C < v := by
    unfold q
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨A,B,ha,hb,hab⟩ := small_box s hq
  have hlt := mul_lt_mul_of_pos_right hq' (Nat.cast_pos.mpr (card_pos.mpr ha) : (0:ℝ) < A.card)
  linarith [h A B ha hab, mul_le_mul_of_nonneg_right hb hC]

theorem rate_bound [IsAddTorsionFree Γ] (P : UnitFrame K (SeqField F K) Γ)
    (hN : Tendsto N (F : Filter ℕ) atTop) (hΩ : ST₀ Ω)
    (hm : ∀ g, MarkedGerm (P.u g)) (hu : ∀ g, ∃ C, SeqHeight N C (P.u g))
    (hw : ∀ g, Rate N (P.w g) (toComplexSeq F K (P.u g)))
    {E : I → SeqField F K} {H : ℝ} (hH : 0 ≤ H) (hi : LinearIndependent P.R E)
    (hE : ∀ i, SeqHeight N H (E i)) {b : I → Γ → ℂ} (hb : ∀ i g, b i g ∈ Ω)
    {s : Finset Γ} {r : ℝ} (hr : Rate N r (formSum P E s b)) {i : I} {g : Γ}
    (hg : g ∈ s) (hb' : b i g ≠ 0) : r ≤ P.w g + supportCost K (Fintype.card I) H := by
  obtain ⟨lo, hmono, hwmono⟩ := weight_order P.w
  have hmemb : g ∈ s.filter (fun t => b i t ≠ 0) :=
    mem_filter.mpr ⟨hg, hb'⟩
  obtain ⟨g₀, hg₀, hmin⟩ := exists_min_image _ id ⟨g, hmemb⟩
  obtain ⟨hg₀',hb₀⟩ := mem_filter.mp hg₀
  have hg' : P.w g₀ ≤ P.w g := hwmono (hmin g hmemb)
  have he (a : Γ) (ha : a ∈ s) (hb : b i a ≠ 0) : g₀ ≤ a :=
    hmin a (mem_filter.mpr ⟨ha,hb⟩)
  let C := (Fintype.card I : ℝ) * (Fintype.card I + 1) * H
  have hc : 0 ≤ C := by unfold C; positivity
  have hv : mainWeight K * (r - P.w g₀ - H / mainWeight K) ≤ C := by
    by_contra! h
    have h' := (div_lt_iff₀' mainWeight_pos).mpr h
    obtain ⟨t, ht, ht'⟩ := exists_between h'
    apply (div_lt_iff₀' mainWeight_pos |>.mp ht).not_ge
    exact pass_boxes s hc fun A B hA hAB =>
      fixed_box P hN hΩ hm hu hw hi hE hb hg₀' hb₀ he hr hA hAB ht'
  have hd : 0 < mainWeight K := mainWeight_pos
  have hr' := (le_div_iff₀' hd).mpr hv
  unfold C at hr'
  unfold supportCost
  rw [add_mul, one_mul, add_div]
  linarith

theorem frame_bound_of_rates [IsAddTorsionFree Γ] (P : UnitFrame K (SeqField F K) Γ)
    (hN : Tendsto N (F : Filter ℕ) atTop) (hΩ : ST₀ Ω)
    (hm : ∀ g, MarkedGerm (P.u g)) (hu : ∀ g, ∃ C, SeqHeight N C (P.u g))
    (hw : ∀ g, Rate N (P.w g) (toComplexSeq F K (P.u g))) : P.Bound N Ω := by
  intro I J _ _ H E κ c hH hi hE hk hκ r hr i j g hg
  rw [form_collect] at hr
  exact rate_bound P hN hΩ hm hu hw hH hi hE (coeff_mem hk c) hr
    (support_sub c i j (Finsupp.mem_support_iff.mpr hg)) (coeff_ne hκ hg)

/-- Lemma 3.2 for the frame containing every unit sequence used in the proof. -/
theorem frame_bound (hN : Tendsto N (F : Filter ℕ) atTop)
    (hΩ : ST₀ Ω) : (frame K hN).Bound N Ω :=
  frame_bound_of_rates _ hN hΩ (fun _ => valU_marked _) (fun _ => valU_height _)
    (frame_rate hN)

end Champernowne.Support
