module

public import Champernowne.Digits.Liminf

/-! # Extended liminf and the minimum Hamming distance -/

@[expose] public noncomputable section
namespace Champernowne.Digits
open Filter Finset OrbitProof
open scoped Classical

variable {α : Type}

/-- Using the extended real order distinguishes divergence to infinity. -/
theorem goodLengths_iff (w : ℕ → α) :
    GoodLengths w ↔
      liminf (fun n : ℕ => (((factorCount w n : ℝ) / n : ℝ) : EReal)) atTop < ⊤ := by
  constructor
  · rintro ⟨C,h⟩
    apply lt_of_le_of_lt _ (EReal.coe_lt_top (C : ℝ))
    apply liminf_le_of_frequently_le'
    apply (h.and_eventually (eventually_gt_atTop 0)).mono
    rintro n ⟨hn,hp⟩
    apply EReal.coe_le_coe_iff.mpr
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < n)).mpr (by exact_mod_cast hn)
  · intro h
    obtain ⟨r,hr,-⟩ := EReal.exists_between_coe_real h
    obtain ⟨C,hC⟩ := exists_nat_gt r
    refine ⟨C,?_⟩
    have hf := frequently_lt_of_liminf_lt (h := hr)
    apply (hf.and_eventually (eventually_gt_atTop 0)).mono
    rintro n ⟨hn,hp⟩
    have he := ((div_lt_iff₀ (by positivity : (0 : ℝ) < n)).mp
      ((EReal.coe_lt_coe_iff.mp hn).trans hC)).le
    exact_mod_cast he

theorem transcendental_of_liminf (b : Base) (x : ℝ) (hi : Irrational x)
    (h : liminf (fun n : ℕ =>
      (((factorCount (digit b x) n : ℝ) / n : ℝ) : EReal)) atTop < ⊤) :
    Transcendental k (x : ℂ) :=
  transcendental_of_good_lengths b x hi ((goodLengths_iff _).mpr h)

theorem mem_of_common_lengths {J : Type} (b : J → Base) (x : J → ℝ) (C : J → ℕ)
    (h : ∃ᶠ n in atTop, ∀ j, factorCount (digit (b j) (x j)) n ≤ C j * n) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ ∀ j, (x j : ℂ) ∈ BOn N := by
  obtain ⟨N,hN,hf⟩ := extraction_of_frequently_atTop h
  exact ⟨N,hN,fun j => mem_of_factor_bounds (b j) (x j) hN (C := C j)
    (Eventually.of_forall fun i => hf i j)⟩

def minDistance (w : ℕ → α) (c : ℝ) (M : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ v : ℕ → α, SimplePrefix v c M ∧ hamming w v M = d}

theorem minDistance_witness (w : ℕ → α) {c : ℝ} (hc : 1 ≤ c) (M : ℕ) :
    ∃ v : ℕ → α, SimplePrefix v c M ∧ hamming w v M = minDistance w c M := by
  let v : ℕ → α := fun _ => w 0
  have hv : SimplePrefix v c M := by
    intro n hn _
    have hb : complexity v M n ≤ 1 := by
      have hsub : (range (M+1-n)).image (window v n) ⊆ {fun _ => w 0} := by
        intro u hu
        obtain ⟨j,_,rfl⟩ := mem_image.mp hu
        exact mem_singleton.mpr rfl
      exact (card_le_card hsub).trans (by simp)
    exact (show (complexity v M n : ℝ) ≤ 1 by exact_mod_cast hb).trans
      (one_le_mul_of_one_le_of_one_le hc (by exact_mod_cast hn))
  exact Nat.sInf_mem (s := {d : ℕ | ∃ u, SimplePrefix u c M ∧ hamming w u M = d})
    ⟨_,v,hv,rfl⟩

theorem minDistance_le (w : ℕ → α) {v : ℕ → α} {c : ℝ} {M : ℕ} (hv : SimplePrefix v c M) :
    minDistance w c M ≤ hamming w v M :=
  Nat.sInf_le (s := {d : ℕ | ∃ u, SimplePrefix u c M ∧ hamming w u M = d}) ⟨v,hv,rfl⟩

theorem hamming_limit_iff (w : ℕ → α) {c : ℝ} (hc : 1 ≤ c) :
    (∀ D : ℝ, ∀ᶠ M in atTop, ∀ v : ℕ → α, SimplePrefix v c M →
      D * Real.log M < (hamming w v M : ℝ)) ↔
      Tendsto (fun M => (minDistance w c M : ℝ) / Real.log M) atTop atTop := by
  constructor
  · intro h
    apply tendsto_atTop.mpr
    intro D
    filter_upwards [h D,eventually_gt_atTop 1] with M hd hm
    obtain ⟨v,hv,he⟩ := minDistance_witness w hc M
    refine ((lt_div_iff₀ (Real.log_pos (by exact_mod_cast hm))).mpr ?_).le
    rw [← he]
    exact hd v hv
  · intro h D
    filter_upwards [h.eventually (eventually_gt_atTop D), eventually_gt_atTop 1] with M hd hm
    intro v hv
    exact ((lt_div_iff₀ (Real.log_pos (by exact_mod_cast hm))).mp hd).trans_le
      (Nat.cast_le.mpr (minDistance_le w hv))

theorem minDistance_limit {x : ℝ} (h : prefixConsequences x) (b : Base) {c : ℝ} (hc : 1 ≤ c) :
    Tendsto (fun M => (minDistance (digit b x) c M : ℝ) / Real.log M) atTop atTop :=
  (hamming_limit_iff _ hc).mp (h b c hc).2

end Champernowne.Digits
