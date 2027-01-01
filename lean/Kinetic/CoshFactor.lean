module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem gaussian_even {δ : ℝ} (hδ : 0 < δ) (k h : Vel) :
    (gRel δ (k-h) + gRel δ (k+h)) / 2 =
      gRel δ k * radialFactor δ h * Real.cosh (crossArg δ k h) := by
  have hδ0 : δ ≠ 0 := ne_of_gt hδ
  have hsub :
      -‖k - h‖^2 / (4 * δ^2) =
        -‖k‖^2 / (4 * δ^2) + -‖h‖^2 / (4 * δ^2) +
          crossArg δ k h := by
    unfold crossArg
    rw [norm_sub_sq_real]
    field_simp <;> ring
  have hadd :
      -‖k + h‖^2 / (4 * δ^2) =
        -‖k‖^2 / (4 * δ^2) + -‖h‖^2 / (4 * δ^2) +
          (-crossArg δ k h) := by
    unfold crossArg
    rw [norm_add_sq_real]
    field_simp <;> ring
  unfold gRel radialFactor
  rw [hsub, hadd, Real.cosh_eq]
  simp only [Real.exp_add]
  ring

end Kinetic
end
