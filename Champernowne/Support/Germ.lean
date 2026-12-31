module

public import Champernowne.Core.Basic

/-! # The simultaneous sequence field

A free ultrafilter makes the choices for all finite lists at once.
The representative map below is used only under that filter.
-/

@[expose] public noncomputable section
namespace Champernowne

open Filter OrbitProof

abbrev SeqField (F : Ultrafilter ℕ) (K : Type) := Germ (F : Filter ℕ) K

variable {F : Ultrafilter ℕ} {K : Type}

instance seqAlgebra (F : Ultrafilter ℕ) (K : Type) [Field K] :
    Algebra K (SeqField F K) where
  algebraMap := (Germ.coeRingHom (F : Filter ℕ)).comp (Pi.constRingHom ℕ K)
  commutes' _ _ := mul_comm _ _
  smul_def' a x := by
    induction x using Germ.inductionOn with
    | _ x => rfl

def seqOut (x : SeqField F K) : ℕ → K := Quotient.out x

@[simp] theorem seqOut_eq (x : SeqField F K) :
    (seqOut x : SeqField F K) = x := Quotient.out_eq x

theorem seqOut_coe (x : ℕ → K) :
    seqOut (x : SeqField F K) =ᶠ[(F : Filter ℕ)] x := Germ.coe_eq.mp (seqOut_eq _)

theorem seqOut_const (x : K) :
    seqOut (Germ.const x : SeqField F K) =ᶠ[(F : Filter ℕ)] fun _ => x :=
  seqOut_coe _

theorem seqOut_zero [Zero K] :
    seqOut (0 : SeqField F K) =ᶠ[(F : Filter ℕ)] (0 : ℕ → K) := seqOut_coe _

theorem seqOut_one [One K] :
    seqOut (1 : SeqField F K) =ᶠ[(F : Filter ℕ)] (1 : ℕ → K) := seqOut_coe _

theorem seqOut_add [Add K] (x y : SeqField F K) :
    seqOut (x+y) =ᶠ[(F : Filter ℕ)] seqOut x + seqOut y := by
  apply Germ.coe_eq.mp
  rw [Germ.coe_add, seqOut_eq, seqOut_eq, seqOut_eq]

theorem seqOut_sub [Sub K] (x y : SeqField F K) :
    seqOut (x-y) =ᶠ[(F : Filter ℕ)] seqOut x - seqOut y := by
  apply Germ.coe_eq.mp
  rw [Germ.coe_sub, seqOut_eq, seqOut_eq, seqOut_eq]

theorem seqOut_mul [Mul K] (x y : SeqField F K) :
    seqOut (x*y) =ᶠ[(F : Filter ℕ)] seqOut x * seqOut y := by
  apply Germ.coe_eq.mp
  rw [Germ.coe_mul, seqOut_eq, seqOut_eq, seqOut_eq]

theorem seqOut_inv [Inv K] (x : SeqField F K) :
    seqOut x⁻¹ =ᶠ[(F : Filter ℕ)] (seqOut x)⁻¹ := by
  apply Germ.coe_eq.mp
  rw [Germ.coe_inv, seqOut_eq, seqOut_eq]

theorem seqOut_ne [Zero K] {x : SeqField F K} (hx : x ≠ 0) :
    ∀ᶠ n in (F : Filter ℕ), seqOut x n ≠ 0 := by
  by_contra h
  have he : ∀ᶠ n in (F : Filter ℕ), seqOut x n = 0 := by
    simpa only [not_not, Ultrafilter.frequently_iff_eventually] using not_eventually.mp h
  exact hx ((seqOut_eq x).symm.trans (Germ.coe_eq.mpr (show seqOut x =ᶠ[(F : Filter ℕ)] 0 from he)))

def toComplexSeq (F : Ultrafilter ℕ) (E : NumField) : SeqField F E →+* SeqField F ℂ where
  toFun x := x.map E.val
  map_one' := congrArg (Germ.ofFun (l := (F : Filter ℕ))) (funext (fun _ => map_one E.val))
  map_zero' := congrArg (Germ.ofFun (l := (F : Filter ℕ))) (funext (fun _ => map_zero E.val))
  map_add' x y := by
    induction x, y using Germ.inductionOn₂ with
    | _ x y =>
      exact congrArg (Germ.ofFun (l := (F : Filter ℕ)))
        (funext (fun n => map_add E.val (x n) (y n)))
  map_mul' x y := by
    induction x, y using Germ.inductionOn₂ with
    | _ x y =>
      exact congrArg (Germ.ofFun (l := (F : Filter ℕ)))
        (funext (fun n => map_mul E.val (x n) (y n)))

theorem toComplexSeq_coe {E : NumField} (x : ℕ → E) :
    toComplexSeq F E (x : SeqField F E) = ((fun n => (x n : ℂ)) : SeqField F ℂ) := rfl

theorem seqOut_toComplexSeq {E : NumField} (x : SeqField F E) :
    seqOut (toComplexSeq F E x) =ᶠ[(F : Filter ℕ)] fun n => E.val (seqOut x n) := by
  apply Germ.coe_eq.mp
  change (seqOut (toComplexSeq F E x) : SeqField F ℂ) = toComplexSeq F E (seqOut x : SeqField F E)
  rw [seqOut_eq, seqOut_eq]

/-- Lower bound on the rate of decay. This includes identically zero germs. -/
def Rate (N : ℕ → ℕ) (r : ℝ) (f : SeqField F ℂ) : Prop :=
  ∀ t < r, ∀ᶠ n in (F : Filter ℕ), ‖seqOut f n‖ ≤ Real.exp (-t * N n)

end Champernowne
