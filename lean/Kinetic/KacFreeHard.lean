module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFreeResult
public import Kinetic.NoCutChain
public import Kinetic.NoCutTurn

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Free

/-- The entropy identity for the kernels of Theorem 1.7, from the particles and the estimate for one rotation. -/
theorem balanced_hard (sp : Superposition) (hU : UniqueKept) (hM : MomentsKept) : Balanced :=
  balanced_of_chain sp hU hM fun _ _ hh => NoCut.hard_chain (Hard.steep_of_hard hh) (NoCut.turns_hard hh.1 hh.2.1)

/-- Theorem 1.7(b), from the superposition principle and the uniqueness and the moments of the conservative solutions. -/
theorem relaxation_result (sp : Superposition) (hU : UniqueKept) (hM : MomentsKept) : HardRelaxation :=
  relaxation_free sp hU hM (fun _ hh => warm_free hh) (balanced_hard sp hU hM)

/-- Theorem 1.7 from the superposition principle, the uniqueness and the moments of the conservative solutions, and
the Gaussian lower bound for positive times. -/
theorem hard_result_two (sp : Superposition) (hU : UniqueKept) (hM : MomentsKept) (hL : FloorLate) : thmHard :=
  hard_result sp hU hM (balanced_hard sp hU hM) hL

end Kinetic.Kac.Free
end
