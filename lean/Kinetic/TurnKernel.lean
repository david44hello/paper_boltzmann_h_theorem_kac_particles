module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing
public import Kinetic.SymmetryKernel

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem turn_preserves (R : Vel ≃ₗᵢ[ℝ] Vel) :
    MeasurePreserving (turn R) (volume : Measure Pair) (volume : Measure Pair) := by
  have hid : MeasurePreserving (id : Vel → Vel) volume volume :=
    ⟨measurable_id, by simp⟩
  have hR : MeasurePreserving R (volume : Measure Vel) (volume : Measure Vel) :=
    R.measurePreserving
  exact hid.prod hR

theorem even_turn (R : Vel ≃ₗᵢ[ℝ] Vel) {F : Pair → ℝ} (he : evenPair F) :
    evenPair (fun z => F (turn R z)) := by
  intro c k
  change F (c, R (-k)) = F (c, R k)
  rw [map_neg]
  exact he c (R k)

theorem mass_turn (R : Vel ≃ₗᵢ[ℝ] Vel) (δ : ℝ) (c : Vel) (F : Pair → ℝ) :
    localMass δ c (fun z => F (turn R z)) = localMass δ c F := by
  simpa only [localMass, damping, radialFactor, turn, R.norm_map] using
    (rotate_integral R (fun z : Pair => damping δ c z * F z))

theorem smoothing_turn (R : Vel ≃ₗᵢ[ℝ] Vel) (δ : ℝ) (c k : Vel) (F : Pair → ℝ) :
    smoothPair δ F c (R k) = smoothPair δ (fun z => F (turn R z)) c k := by
  have hnorm (v : Vel) : ‖R k - R v‖ = ‖k - v‖ := by
    rw [← map_sub, R.norm_map]
  simpa only [smoothPair, turn, gRel, hnorm] using
    (rotate_integral R (fun z : Pair =>
      gCenter δ (c - z.1) * gRel δ (R k - z.2) * F z)).symm

end Kinetic
end
