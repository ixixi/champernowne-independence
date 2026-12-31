module

public import Champernowne.Main.Moving
public import Champernowne.Values.MovingResultant

/-! # Descent of Mahler U-numbers -/

@[expose] public noncomputable section

namespace Champernowne

open Filter OrbitProof OrbitProof.Approx Polynomial

/-- Scales with bounded ratios on a tail. -/
def BoundedRatios (N : ℕ → ℕ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, (N (n+1) : ℝ) ≤ R * N n

theorem boundedRatios_id : BoundedRatios id := by
  refine ⟨2, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [id_eq, Nat.cast_add, Nat.cast_one]
  linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]

variable {N : ℕ → ℕ} {Ω E : CoeffField} {x : ℂ}

namespace Descent

/-- Select a scale after any fixed threshold. -/
theorem select_scale (hN : StrictMono N) {R : ℝ} (hR : 0 < R) {r : ℕ}
    (hr : ∀ n ≥ r, (N (n+1) : ℝ) ≤ R * N n)
    {u : ℝ} (hu : (N r : ℝ) < u) : ∃ n ≥ r, u ≤ N n ∧ (N n : ℝ) ≤ R * u := by
  classical
  have he : ∃ n, u ≤ (N n : ℝ) :=
    (((tendsto_natCast_atTop_atTop (R := ℝ)).comp hN.tendsto_atTop).eventually
      (eventually_ge_atTop u)).exists
  let n := Nat.find he
  have hs : u ≤ N n := Nat.find_spec he
  have hgt : r < n := by
    by_contra! hh
    exact hu.not_ge (hs.trans (Nat.cast_le.mpr (hN.monotone hh)))
  have hlt : (N (n-1) : ℝ) < u :=
    lt_of_not_ge (Nat.find_min he (m := n-1) (by change n-1 < n; omega))
  refine ⟨n,hgt.le,hs,?_⟩
  have h := hr (n-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
  exact h.trans (mul_le_mul_of_nonneg_left hlt.le hR.le)

theorem bounded (hN : StrictMono N) (hR : BoundedRatios N) (d : ℕ)
    (h : ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop, ∀ P : ℤ[X], P.natDegree ≤ d →
      1 ≤ polyHeight P → Real.log (polyHeight P) ≤ N n →
      Real.exp (-A * N n) ≤ ‖aeval x P‖) : BddAbove (complexExponents x d) := by
  obtain ⟨A,hA,h⟩ := h
  obtain ⟨R,hR,hr⟩ := hR
  obtain ⟨r,hu⟩ := eventually_atTop.mp (h.and hr)
  refine ⟨A * R, ?_⟩
  intro w hw
  obtain ⟨P,hdeg,hH,_,he⟩ := hw (Real.exp (N r) + 1)
  have hp : Real.exp (N r) < polyHeight P := (lt_add_one _).trans_le hH
  have hp1 : 1 < polyHeight P := (Real.one_le_exp (by positivity)).trans_lt hp
  have hlog : (N r : ℝ) < Real.log (polyHeight P) := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hp
  obtain ⟨n,hn,hl,hb⟩ := select_scale hN hR (fun i hi => (hu i hi).2) hlog
  have ha := ((hu n hn).1 P hdeg hp1.le hl).trans he
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hp1), Real.exp_le_exp] at ha
  apply le_of_mul_le_mul_right _ (Real.log_pos hp1)
  calc
    w * Real.log (polyHeight P) ≤ A * N n := by linarith
    _ ≤ A * (R * Real.log (polyHeight P)) := mul_le_mul_of_nonneg_left hb hA.le
    _ = _ := (mul_assoc _ _ _).symm

end Descent

theorem Moving.bounded_exponents {α : Type} {f : α → ℂ} (hf : Moving f N Ω)
    (hN : StrictMono N) (hR : BoundedRatios N) (hE : E ≤ BOn N)
    (hx : x ∈ acl (Ω ⊔ E ⊔ IntermediateField.adjoin k (Set.range f)))
    (ht : x ∉ acl E) (d : ℕ) : BddAbove (complexExponents x d) := by
  obtain ⟨I,z,hi,hz,ha⟩ := hf.reduce_algebraic hN E hx
  exact Descent.bounded hN hR d (Descent.scale_bound hN hz hi hE
    (fun h => ht (mem_acl.mpr h)) ha d)

/-- Theorem B on scales with bounded ratios. The comparison field may
be chosen inside the field associated to these scales. -/
theorem theoremB_on (hN : StrictMono N) (hR : BoundedRatios N)
    (Ω : CoeffField) (hΩ : ST₀ Ω) (hE : E ≤ BOn N)
    (hx : x ∈ acl (Ω ⊔ E ⊔ CField)) (ht : x ∉ acl E) (d : ℕ) :
    BddAbove (complexExponents x d) :=
  (theoremD N hN Ω hΩ).bounded_exponents hN hR hE hx ht d

/-- Theorem B on all integral scales. -/
theorem theoremB (Ω : CoeffField) (hΩ : ST₀ Ω) (hE : E ≤ B)
    (hx : x ∈ acl (Ω ⊔ E ⊔ CField)) (ht : x ∉ acl E) (d : ℕ) :
    BddAbove (complexExponents x d) :=
  theoremB_on strictMono_id boundedRatios_id Ω hΩ hE hx ht d

theorem IsUNumber.descend_on (hu : IsUNumber x)
    (hN : StrictMono N) (hR : BoundedRatios N) (hΩ : ST₀ Ω) (hE : E ≤ BOn N)
    (hx : x ∈ acl (Ω ⊔ E ⊔ CField)) : x ∈ acl E := by
  by_contra ht
  obtain ⟨d,_,hd⟩ := hu.2
  exact hd (theoremB_on hN hR Ω hΩ hE hx ht d)

theorem IsUNumber.descend (hu : IsUNumber x) (hΩ : ST₀ Ω) (hE : E ≤ B)
    (hx : x ∈ acl (Ω ⊔ E ⊔ CField)) : x ∈ acl E :=
  hu.descend_on strictMono_id boundedRatios_id hΩ hE hx

end Champernowne
