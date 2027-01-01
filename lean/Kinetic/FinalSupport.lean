module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.ChainPrintedFinal
public import Kinetic.FactsPrinted
public import Kinetic.FactsPrintedSystems
public import Kinetic.GainPrinted
public import Kinetic.GroupPrinted
public import Kinetic.HardPrinted
public import Kinetic.KacPrintedB
public import Kinetic.KacPrintedC
public import Kinetic.KeptUnique
public import Kinetic.SuperTheorem

@[expose] public section
noncomputable section
namespace Kinetic.Printed

/-- Proposition 11.3. The measure on the curves is given as the law of a random continuous curve. -/
theorem superposition_support : propSuper := superposition_proposition Super.superposition

/-- Lemma 13.1. -/
theorem facts_support : lemFacts := facts_result Super.superposition Kac.Hard.Uniq.unique_kept

/-- Proposition 13.3. -/
theorem equilibrium_support : HardEquilibrium := hard_equilibrium_final Super.superposition Kac.Hard.Uniq.unique_kept

/-- Proposition 13.5, from the theorem of Lu and Mouhot on the rate of convergence of the solution in the weighted norm. -/
theorem rate_support (rate : Kac.RateKept) : ExponentialDecay :=
  exponential_entropy Super.superposition Kac.Hard.Uniq.unique_kept rate

/-- Proposition 13.7. -/
theorem time_support : OneTime ∧ OneTimeParticles := one_time_all Super.superposition Kac.Hard.Uniq.unique_kept

end Kinetic.Printed
end
