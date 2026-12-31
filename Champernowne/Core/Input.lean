module

public import Champernowne.Support.Input
public import Champernowne.Core.Basic
public import OrbitProof.Library

/-! # Specialization of the projective input -/

@[expose] public noncomputable section

namespace Champernowne

open OrbitProof OAI.NumberTheory.Transcendence

theorem ST₀.mono {Ω Ω' : CoeffField} (h : ST₀ Ω') (hle : Ω ≤ Ω') : ST₀ Ω := by
  intro K _ S J _ _ hd A ha hA
  exact h K S J hd A ha fun i j => hle (hA i j)

theorem st₀_period : ST₀ Curves.periodField := st₀_of_st periodST

theorem st₀_bot : ST₀ ⊥ := st₀_period.mono bot_le

end Champernowne
