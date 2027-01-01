module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacHardIdentity
public import Kinetic.NoCutChain
public import Kinetic.NoCutTurn

@[expose] public section
noncomputable section
namespace Kinetic

/-- The H-theorem with equality for one curve, hard potentials and Maxwell molecules with any angular
singularity of the class. -/
theorem NoCut.hard_chain_all (γ : ℝ) (b : ℝ → ℝ) (h : NoCut.Steep γ b) : NoCut.HardChain γ b :=
  NoCut.hard_chain h (NoCut.turns_hard h.lo h.hi)

/-- Theorem 1.8, from the superposition principle and three published theorems on conservative solutions:
uniqueness, moments and the rate in the weighted norm. -/
theorem Kac.Hard.rate_theorem (sp : Kac.Superposition) (hU : Kac.UniqueKept) (hM : Kac.MomentsKept)
    (hR : Kac.RateKept) : thmRate :=
  Kac.Hard.rate_result_two sp hU hM hR NoCut.hard_chain_all

end Kinetic
end
