module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Statement
public import Kinetic.Limits
public import Kinetic.Companion

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

/-- The contribution of the companion result is exactly the conservation of mass. -/
theorem radial_mass (cm : Matter.MassConservation) {γ T : ℝ} {f : Path}
    (h : RadialData γ T f) : ∀ t ∈ Icc 0 T, mass (f t) = mass (f 0) := by
  obtain ⟨hγ, hu, ht, hf, hr, hd, _⟩ := h
  exact cm γ T f hγ hu ht.le hf hr hd
end Kinetic
end
