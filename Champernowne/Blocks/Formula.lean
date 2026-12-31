module

public import Champernowne.Blocks.Basic

/-!
# Rational functions at the ends of a block

A finite difference of powers gives a triangular recurrence for the moments.
Both directions of ordering use the same block positions.
-/

@[expose] public noncomputable section
namespace Champernowne

open Finset

/-- The last complete length at scale `n` in the auxiliary comparison
`k * b^k ≤ n`. -/
def kBlock (b : Base) (n : ℕ) : ℕ :=
  Nat.findGreatest (fun k => k * b.val ^ k ≤ n) n

def blockZ (b : Base) (n : ℕ) : ℚ := (b.val : ℚ) ^ kBlock b n

def blockU (b : Base) (n t : ℕ) : ℚ :=
  ((b.val : ℚ) ^ N b.val (kBlock b n + t))⁻¹

variable {L : Type*} [Field L]

/-- The rational sum of the infinite continuation of increasing entries. -/
def blockF (A Z : L) : ℕ → L
  | 0 => (Z - 1)⁻¹
  | r+1 => (A^(r+1) + ∑ i : Fin (r+1), ((r+1).choose i.val : L) *
      blockF A Z i.val) / (Z - 1)
termination_by r => r

/-- The rational sum for the decreasing entries `A-1, A-2, ...`. -/
def blockRev (A Z : L) : L := (A - 1) / (Z - 1) - 1 / (Z - 1)^2

def blockFront (b : Base) (r : ℕ) (rev : Bool) (Z : L) : L :=
  if rev then blockRev (b.val * Z) (b.val * Z) else blockF Z (b.val * Z) r

def blockBack (b : Base) (r : ℕ) (rev : Bool) (Z : L) : L :=
  if rev then blockRev (Z / b.val) Z else blockF Z Z r

def blockJump (b : Base) (r : ℕ) (prev next : Bool) (Z : L) : L :=
  blockFront b r next Z - blockBack b r prev Z

variable {ι : Base → Type} (σ : (b : Base) → ι b → Mask)

def blockDegree : Label ι → ℕ
  | ⟨_, .inl r⟩ => r
  | ⟨_, .inr _⟩ => 1

def blockMask : Label ι → Mask
  | ⟨_, .inl _⟩ => fun _ => false
  | ⟨b, .inr x⟩ => σ b x

def blockJ (a : Label ι) (n t : ℕ) : ℚ :=
  blockJump a.fst (blockDegree a) (blockMask σ a (kBlock a.fst n + t))
    (blockMask σ a (kBlock a.fst n + t + 1))
    (a.fst.val ^ t * blockZ a.fst n)

end Champernowne
