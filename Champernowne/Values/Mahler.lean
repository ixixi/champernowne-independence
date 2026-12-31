module

public import Champernowne.Values.Singular

/-! # The inclusion of the field of finite scalar Mahler values -/

@[expose] public noncomputable section

namespace Champernowne

open OrbitProof Polynomial Filter Topology Finset

namespace Mahler

variable {t q : ℕ} {D : k[X]} {P : Fin t → k[X]} {f : ℂ → ℂ}

def companion (hD : D ≠ 0) (P : Fin t → k[X]) : System (Fin (t+1)) :=
  ⟨D, Fin.cases (Fin.lastCases 0 P)
    (fun i j => if j = i.castSucc then D else 0), hD⟩

def column (q t : ℕ) (f : ℂ → ℂ) (i : Fin (t+1)) (z : ℂ) : ℂ :=
  f (z ^ (q ^ i.val))

@[simp] theorem column_zero (q t : ℕ) (f : ℂ → ℂ) :
    column q t f 0 = f := by funext z; simp [column]

theorem companion_law (hD : D ≠ 0) (he : MahlerEquation q Fin.val D P f)
    (a : ℂ) (ha : ‖a‖ < 1) :
    ∀ᶠ z in 𝓝[≠] a, (companion hD P).Law (column q t f) q z := by
  filter_upwards [he a ha] with z hz i
  cases i using Fin.cases with
  | zero =>
    rw [column_zero, Fin.sum_univ_castSucc]
    simpa [column, companion, pow_succ', pow_mul] using hz
  | succ i =>
    simp [column, companion, apply_ite (aeval z), ite_mul, pow_succ', pow_mul]

theorem column_analytic (hq : 2 ≤ q) (hf : AnalyticAt ℂ f 0) (i : Fin (t+1)) :
    AnalyticAt ℂ (column q t f i) 0 := by
  apply analytic_pow
  rw [zero_pow (pow_ne_zero _ (by omega : q ≠ 0))]
  exact hf

theorem column_field (h0 : AnalyticAt ℂ f 0)
    (ha : ∀ i, iteratedDeriv i f 0 ∈ k) (hq : 2 ≤ q)
    (hD : D ≠ 0) (he : MahlerEquation q Fin.val D P f) :
    ∀ᶠ s : Finset k in atTop, ∀ i n, iteratedDeriv n (column q t f i) 0 ∈ fieldOf s := by
  filter_upwards [common_field h0 ha hq hD he] with s hs i n
  let S := (fieldOf s).toSubfield.toSubring
  have hz := zero_pow (M₀ := ℂ) (pow_ne_zero i.val (by omega : q ≠ 0))
  apply jet_comp_pow S S.zero_mem (pow_pos (by omega : 0 < q) i.val)
  · rw [hz]; exact h0
  · rw [hz]
    exact fun j _ _ => hs j

end Mahler

open Mahler

theorem IsMahlerValue.represented {x : ℂ} (hx : IsMahlerValue x) :
    Represented id x := by
  obtain ⟨a, ha, ha', f, hf, rfl, h0, hcoeff, q, hq, t, D, hD, P, he⟩ := hx
  by_cases h : a = 0
  · rw [h]
    apply Represented.algebraic strictMono_id
    simpa using hcoeff 0
  have hs : AnalyticAt ℂ (column q t f 0) a := by rw [column_zero]; exact hf
  simpa only [column_zero] using (companion hD P).represented (column q t f) ⟨a, ha⟩
    hq ha' h (column_analytic hq h0) (column_field h0 hcoeff hq hD he)
    (companion_law hD he) 0 hs

theorem mahlerField_le_B : mahlerField ≤ B :=
  IntermediateField.adjoin_le_iff.mpr fun _ h => (IsMahlerValue.represented h).mem

end Champernowne
