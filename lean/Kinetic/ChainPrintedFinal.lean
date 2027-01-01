module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.ChainPrintedEqui
public import Kinetic.HardPrintedIdentity
public import Kinetic.KeptGainAll

@[expose] public section
noncomputable section
namespace Kinetic.Printed

/-- Proposition 13.3, given two published theorems: the superposition principle of Ambrosio and Trevisan, and the
uniqueness of the solution with a constant energy for `γ > 0`. The moments and the H-theorem with equality are proved. -/
theorem hard_equilibrium_final (sp : Kac.Superposition) (hU : Kac.UniqueKept) : HardEquilibrium :=
  hard_equilibrium Kac.Hard.Gain.moments_kept (entropy_kept sp hU Kac.Hard.Gain.moments_kept)

end Kinetic.Printed
end
