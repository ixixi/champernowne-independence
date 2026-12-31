module

public import Champernowne.Digits.Compression

/-! # Routing finite sums to fixed coefficient slots -/

@[expose] public noncomputable section
namespace Champernowne.Digits
open Finset Filter OrbitProof
open scoped Classical

variable {K : NumField} {I : Type} {N : ℕ → ℕ} {a : ℂ} {m : ℕ}
    {y : I → ℕ → ℂ} {f g : ℕ → ℂ}

/-- The finite sum in Definition 2.1 without the remainder. -/
def Encoded (N : ℕ → ℕ) (K : NumField) (m : ℕ) (y : I → ℕ → ℂ) (f : ℕ → ℂ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (i : J → I) (c u : J → ℕ → ℂ),
    (∀ j, (∀ n, c j n ∈ K) ∧ (Set.range (c j)).Finite) ∧
    (∀ j, UnitSeq N K m (u j)) ∧
    ∀ᶠ n in atTop, f n = ∑ j, y (i j) n * (c j n * u j n)

namespace Encoded

theorem congr (hf : Encoded N K m y f) (he : ∀ᶠ n in atTop, g n = f n) :
    Encoded N K m y g := by
  obtain ⟨J, hJ, i, c, u, hc, hu, h⟩ := hf
  exact ⟨J, hJ, i, c, u, hc, hu, (he.and h).mono fun _ H => H.1.trans H.2⟩

theorem add (hf : Encoded N K m y f) (hg : Encoded N K m y g) :
    Encoded N K m y (fun n => f n + g n) := by
  obtain ⟨J, hJ, i, c, u, hc, hu, h⟩ := hf
  obtain ⟨J', hJ', i', c', u', hc', hu', h'⟩ := hg
  refine ⟨J ⊕ J', inferInstance, Sum.elim i i', Sum.elim c c', Sum.elim u u', ?_, ?_, ?_⟩
  · rintro (j|j)
    · exact hc j
    · exact hc' j
  · rintro (j|j)
    · exact hu j
    · exact hu' j
  · filter_upwards [h, h'] with n hn hn'
    rw [hn, hn', Fintype.sum_sum_type]
    rfl

theorem approx {z : ℂ} {A : ℕ} (hf : Encoded N K m y f)
    (he : ∀ᶠ n in atTop, ‖z - f n‖ ≤ Real.exp (-(A : ℝ)*N n)) :
    ApproxAt N K m y z A := by
  obtain ⟨J, hJ, i, c, u, hc, hu, h⟩ := hf
  refine ⟨J, hJ, i, c, u, hc, hu, ?_⟩
  filter_upwards [h, he] with n hn he'
  rwa [← hn]

theorem fixed (hN : StrictMono N) (K : NumField) (m : ℕ) (y : I → ℕ → ℂ) (i : I) :
    Encoded N K m y (y i) := by
  refine ⟨Unit, inferInstance, fun _ => i, fun _ _ => 1, fun _ _ => 1, ?_, ?_, ?_⟩
  · exact fun _ => ⟨fun _ => one_mem _, by simp⟩
  · exact fun _ => UnitSeq.one K m hN
  · simp

variable [NumberField K]

theorem powers [Fintype I] (ha : a ∈ K) (hm : IsAuxUnit m a)
    (y : I → ℕ → ℂ) {J : Type} [Fintype J] (idx : J → ℕ → I) (e : J → ℕ → ℕ)
    (he : ∀ j, ∃ C : ℕ, ∀ᶠ i in atTop, e j i ≤ C * N i) :
    Encoded N K m y (fun n => ∑ j, y (idx j n) n * a^(e j n)) := by
  refine ⟨J × I, inferInstance, Prod.snd,
    fun p n => if p.2 = idx p.1 n then 1 else 0, fun p n => a^(e p.1 n), ?_, ?_, ?_⟩
  · intro p
    constructor
    · intro n
      by_cases hp : p.2 = idx p.1 n <;> simp [hp]
    · apply (Set.finite_singleton (0 : ℂ) |>.insert 1).subset
      rintro _ ⟨n,rfl⟩
      by_cases hp : p.2 = idx p.1 n <;> simp [hp]
  · exact fun p => unitSeq_pow ha hm _ (he p.1)
  · apply Eventually.of_forall
    intro n
    rw [Fintype.sum_prod_type]
    simp [ite_mul, mul_ite]

theorem sparse (ha : a ∈ K) (hm : IsAuxUnit m a)
    (y : I → ℕ → ℂ) (i : I) (hi : ∀ n, y i n = 1)
    (s : ℕ → Finset ℕ) (c : ℕ → ℕ → ℂ) {D C : ℕ}
    (hs : ∀ᶠ n in atTop, (s n).card ≤ D ∧ ∀ j ∈ s n, j ≤ C * N n)
    (hc : ∀ n j, c n j ∈ K) (hfin : (Set.range (fun p : ℕ × ℕ => c p.1 p.2)).Finite) :
    Encoded N K m y (fun n => ∑ j ∈ s n, c n j * a^j) := by
  let t (n : ℕ) := if (s n).card ≤ D then s n else ∅
  have ht (n : ℕ) : (t n).card ≤ D := by
    unfold t
    split <;> simp_all only [card_empty, Nat.zero_le]
  have hex (n : ℕ) : ∃ e : (t n) ↪ Fin D, True := by
    obtain ⟨e⟩ : Nonempty ((t n) ↪ Fin D) :=
      Function.Embedding.nonempty_of_card_le (by simpa using ht n)
    exact ⟨e, trivial⟩
  choose e _ using hex
  let b (p : Fin D) (n : ℕ) :=
    Function.extend (e n) (fun j : t n => c n j.val) (fun _ => 0) p
  let u (p : Fin D) (n : ℕ) :=
    Function.extend (e n) (fun j : t n => j.val) (fun _ => 0) p
  refine ⟨Fin D, inferInstance, fun _ => i, b, fun p n => a^(u p n), ?_, ?_, ?_⟩
  · intro p
    constructor
    · intro n
      unfold b
      by_cases h : ∃ j : t n, e n j = p
      · obtain ⟨j, rfl⟩ := h
        rw [(e n).injective.extend_apply]
        exact hc _ _
      · rw [Function.extend_apply' _ _ _ h]
        exact zero_mem _
    · apply (hfin.insert 0).subset
      rintro _ ⟨n,rfl⟩
      unfold b
      by_cases h : ∃ j : t n, e n j = p
      · obtain ⟨j,rfl⟩ := h
        rw [(e n).injective.extend_apply]
        exact Set.mem_insert_of_mem _ ⟨(n, j.val), rfl⟩
      · rw [Function.extend_apply' _ _ _ h]
        exact Set.mem_insert _ _
  · intro p
    refine unitSeq_pow ha hm _ ⟨C, ?_⟩
    filter_upwards [hs] with n hn
    unfold u
    by_cases h : ∃ j : t n, e n j = p
    · obtain ⟨j,rfl⟩ := h
      rw [(e n).injective.extend_apply]
      exact hn.2 _ (by simpa only [t, ite_eq_left hn.1] using j.property)
    · rw [Function.extend_apply' _ _ _ h]
      exact Nat.zero_le _
  · filter_upwards [hs] with n hn
    have htn : t n = s n := ite_eq_left hn.1
    rw [← htn, ← sum_attach]
    let G (p : Fin D) := y i n * (b p n * a^(u p n))
    have hsum : ∑ p ∈ (t n).attach.image (e n), G p = ∑ p, G p := by
      apply sum_subset (subset_univ _)
      intro p hp h
      have hh : ¬∃ j : t n, e n j = p := by simpa using h
      simp [G, b, Function.extend_apply' _ _ _ hh]
    rw [sum_image (e n).injective.injOn] at hsum
    refine Eq.trans ?_ hsum
    apply sum_congr rfl
    intro j hj
    simp only [G, b, u, hi, one_mul, (e n).injective.extend_apply]

end Encoded
end Champernowne.Digits
