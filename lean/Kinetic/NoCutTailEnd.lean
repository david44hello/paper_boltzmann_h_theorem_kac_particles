module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutTail
public import Kinetic.NoCutWarm

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut

variable {γ : ℝ} {b : ℝ → ℝ}

theorem warm_tails (h : Steep 0 b) : WarmTails b := fun _ h0 _ hf hD => energy_tails h h0 hf hD

/-- The entropy of each curve tends to its minimum. -/
theorem settles_hard (h : Steep γ b) : Settles γ b :=
  settles_hard_of h fun h0 => warm_tails (h0 ▸ h)

end Kinetic.NoCut
end
