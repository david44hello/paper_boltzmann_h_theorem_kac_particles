module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutMomentC
public import Kinetic.NoCutMomentTime

@[expose] public section
noncomputable section
namespace Kinetic.NoCut

/-- Lemma 14.1. The particles gain all moments, uniformly in their number and in the cut-off. -/
theorem gains_hard {γ : ℝ} {b : ℝ → ℝ} (h : Steep γ b) (hγ : 0 < γ) : Gains γ b :=
  gains_of_even hγ (even_of_drift h hγ (drifts_hard h hγ))

end Kinetic.NoCut
end
