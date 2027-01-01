module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Landau

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem offAxis_full : ∀ᵐ z : Pair, z ∈ offAxis := by
  rw [ae_iff]
  have h : {z : Pair | ¬ z ∈ offAxis} =
      (Set.univ : Set Vel) ×ˢ ({0} : Set Vel) := by
    ext z
    simp [offAxis]
  rw [h]
  change ((volume : Measure Vel).prod (volume : Measure Vel))
    ((Set.univ : Set Vel) ×ˢ ({0} : Set Vel)) = 0
  rw [Measure.prod_prod, measure_singleton, mul_zero]

end Kinetic
end
