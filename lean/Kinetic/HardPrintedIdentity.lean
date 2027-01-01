module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.HardPrintedStart
public import Kinetic.HardPrintedTime
public import Kinetic.KacHardIdentity
public import Kinetic.KacFreeUnique
public import Kinetic.KacFreeMomentum
public import Kinetic.NoCutChain
public import Kinetic.NoCutTurn

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed
open Kac

/-- Lemma 13.1(ii). The equality in the H-theorem for the conservative solution follows from the particles, from the
uniqueness and from the moments. Lu proved it first. -/
theorem entropy_kept (sp : Superposition) (hU : UniqueKept) (hM : MomentsKept) : EntropyKept := by
  intro γ b hh f₀ h0 f hf
  obtain ⟨A,hA⟩ := Free.ample_of_hard hh
  obtain ⟨P,hI,hP,_⟩ := Build.particles_exist hh h0
  refine Hard.identity_hard sp hh (NoCut.hard_chain (Hard.steep_of_hard hh) (NoCut.turns_hard hh.1 hh.2.1)) hI hP hf
    (Free.momentum_fixed hA h0 hf.1) ?_ fun g hg => Free.unique_free hU hh h0 hg hf.1
  rcases hh.1.eq_or_lt with hz|hz
  · subst hz
    exact Hard.moments_flat hf
  · exact Hard.moments_hard hM hh hz h0 hf

/-- Proposition 13.7 from the superposition theorem, the uniqueness and the moments. -/
theorem one_time_result (sp : Superposition) (hU : UniqueKept) (hM : MomentsKept) : OneTime :=
  one_time (entropy_kept sp hU hM) hM

/-- Proposition 13.5 from the same theorems and the published rate in the weighted norm. -/
theorem exponential_decay_result (sp : Superposition) (hU : UniqueKept) (hM : MomentsKept) (hR : RateKept) : ExponentialDecay :=
  exponential_decay (entropy_kept sp hU hM) hR

end Kinetic.Printed
end
