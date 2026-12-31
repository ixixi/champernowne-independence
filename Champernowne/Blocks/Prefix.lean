module

public import Champernowne.Blocks.Formula

/-!
# Rational prefixes in the block expansion
-/

@[expose] public noncomputable section

namespace Champernowne

open Finset

/-- Weight of an entry at offset `h` in the block with `j+1` digits. -/
def blockEntry (b : Base) (r : ℕ) (rev : Bool) (j h : ℕ) : ℕ :=
  if rev then b.val^(j+1) - 1 - h else (b.val^j + h)^r

def rationalBlock (b : Base) (r : ℕ) (rev : Bool) (j : ℕ) : ℚ :=
  ∑ h ∈ range (b.val^(j+1) - b.val^j),
    (blockEntry b r rev j h : ℚ) / (b.val : ℚ) ^ (N b.val j + (h+1)*(j+1))

def prefixAt (b : Base) (r : ℕ) (mask : Mask) (k : ℕ) : ℚ :=
  (∑ j ∈ range (k-1), rationalBlock b r (mask (j+1)) j) +
  ((b.val : ℚ) ^ N b.val (k-1))⁻¹ * blockFront b r (mask k) ((b.val : ℚ) ^ (k-1))

def blockPrefix {ι : Base → Type} (σ : (b : Base) → ι b → Mask)
    (a : Label ι) (n : ℕ) : ℚ :=
  prefixAt a.fst (blockDegree a) (blockMask σ a) (kBlock a.fst n)

end Champernowne
