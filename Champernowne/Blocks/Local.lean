module

public import Champernowne.Blocks.Scaling

/-!
# Regularity at moving points

A denominator is allowed when its multiplication acts on the linear scaling
by a nonzero scalar. This scalar may depend on the point. An expression with
one fixed denominator allowed at all sufficiently late points cannot vanish
there identically on an infinite subsequence.
-/

@[expose] public noncomputable section
namespace Champernowne.Poles

open Filter
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable (R : Subalgebra K L) (T : ℕ → L →ₗ[K] L)

/-- Multiplication by the denominator intertwines the specialization. -/
def Safe (t : ℕ) (d : L) : Prop :=
  ∃ c : L, c ≠ 0 ∧ ∀ y ∈ R, T t (d*y) = c * T t y

theorem Safe.mul {d e : L} {t : ℕ} (h : Safe R T t d) (he : Safe R T t e)
    (hem : e ∈ R) : Safe R T t (d*e) := by
  obtain ⟨c, hc, hd⟩ := h
  obtain ⟨c', hc', he'⟩ := he
  refine ⟨c*c', mul_ne_zero hc hc', fun y hy => ?_⟩
  rw [mul_assoc, hd _ (R.mul_mem hem hy), he' _ hy, mul_assoc]

/-- One fixed denominator works on a set belonging to the filter. -/
def regular (F : Filter ℕ) : Subring L where
  carrier := {x | ∃ d ∈ R, d ≠ 0 ∧ d*x ∈ R ∧ ∀ᶠ t in F, Safe R T t d}
  zero_mem' := ⟨1, one_mem _, one_ne_zero, by simp, Eventually.of_forall fun _ =>
    ⟨1, one_ne_zero, by simp⟩⟩
  one_mem' := ⟨1, one_mem _, one_ne_zero, by simp, Eventually.of_forall fun _ =>
    ⟨1, one_ne_zero, by simp⟩⟩
  add_mem' := by
    rintro x y ⟨d, hd, hdn, hx, hs⟩ ⟨e, he, hen, hy, hs'⟩
    refine ⟨d*e, R.mul_mem hd he, mul_ne_zero hdn hen, ?_,
      (hs.and hs').mono (fun _ h => Safe.mul R T h.1 h.2 he)⟩
    rw [mul_add, mul_assoc, mul_left_comm d e x, mul_assoc d e y]
    exact R.add_mem (R.mul_mem he hx) (R.mul_mem hd hy)
  neg_mem' := by
    rintro x ⟨d, hd, hdn, hx, hs⟩
    exact ⟨d, hd, hdn, by rw [mul_neg]; exact R.neg_mem hx, hs⟩
  mul_mem' := by
    rintro x y ⟨d, hd, hdn, hx, hs⟩ ⟨e, he, hen, hy, hs'⟩
    exact ⟨d*e, R.mul_mem hd he, mul_ne_zero hdn hen, by
      rw [mul_mul_mul_comm]; exact R.mul_mem hx hy,
      (hs.and hs').mono (fun _ h => Safe.mul R T h.1 h.2 he)⟩

theorem regular_mem {x : L} (hx : x ∈ R) (F : Filter ℕ) :
    x ∈ regular R T F :=
  ⟨1, one_mem _, one_ne_zero, by simpa, Eventually.of_forall fun _ =>
    ⟨1, one_ne_zero, by simp⟩⟩

theorem regular_inv {x : L} (hx : x ∈ R) (hn : x ≠ 0)
    {F : Filter ℕ} (hs : ∀ᶠ t in F, Safe R T t x) : x⁻¹ ∈ regular R T F :=
  ⟨x, hx, hn, by rw [mul_inv_cancel₀ hn]; exact one_mem _, hs⟩

theorem regular_eventually {x : L} (hx : x ∈ regular R T atTop) :
    ∀ᶠ t in atTop, x ∈ regular R T (pure t) := by
  obtain ⟨d, hd, hdn, hm, hs⟩ := hx
  exact hs.mono fun t ht => ⟨d, hd, hdn, hm, eventually_pure.mpr ht⟩

/-- For every fixed nonzero regular fraction the class modulo the moving
parameter is nonzero outside a finite set. -/
theorem regular_avoid
    (hinj : ∀ x ∈ R, x ≠ 0 → ∀ᶠ t in atTop, T t x ≠ 0)
    (p : ℕ → L) (hp : ∀ t, ∀ x ∈ R, T t (p t * x) = 0)
    {x : L} (hx : x ∈ regular R T atTop) (hn : x ≠ 0) :
    ∀ᶠ t in atTop, ∀ y ∈ regular R T (pure t), x ≠ p t * y := by
  obtain ⟨d, hd, hdn, hm, _⟩ := hx
  filter_upwards [hinj (d*x) hm (mul_ne_zero hdn hn)] with t ht
  rintro y ⟨e, _, _, he, he'⟩ h
  obtain ⟨c, hc, hce⟩ := eventually_pure.mp he'
  have h' := hce _ hm
  rw [show e * (d*x) = p t * (d * (e*y)) by rw [h]; ring,
    hp _ _ (R.mul_mem hd he)] at h'
  exact mul_ne_zero hc ht h'.symm

end Champernowne.Poles
