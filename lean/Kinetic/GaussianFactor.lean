module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem gaussian_factor {δ : ℝ} (hδ : 0 < δ) (c k : Vel) :
    gVel δ (c + (1/2 : ℝ) • k) * gVel δ (c - (1/2 : ℝ) • k) =
      gCenter δ c * gRel δ k := by
  have h₁ : 0 ≤ 2 * Real.pi * δ^2 := by positivity
  have h₂ : 0 ≤ Real.pi * δ^2 := by positivity
  have h₃ : 0 ≤ 4 * Real.pi * δ^2 := by positivity
  have hp :
      (2 * Real.pi * δ^2) ^ (-3/2 : ℝ) *
          (2 * Real.pi * δ^2) ^ (-3/2 : ℝ) =
        (Real.pi * δ^2) ^ (-3/2 : ℝ) *
          (4 * Real.pi * δ^2) ^ (-3/2 : ℝ) := by
    rw [← Real.mul_rpow h₁ h₁, ← Real.mul_rpow h₂ h₃]
    congr 1
    ring
  have he :
      -‖c + (1/2 : ℝ) • k‖^2 / (2 * δ^2) +
          -‖c - (1/2 : ℝ) • k‖^2 / (2 * δ^2) =
        -‖c‖^2 / δ^2 + -‖k‖^2 / (4 * δ^2) := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    field_simp
    <;> ring
  unfold gVel gCenter gRel
  rw [mul_mul_mul_comm, ← Real.exp_add, hp, he, Real.exp_add]
  exact mul_mul_mul_comm _ _ _ _

end Kinetic
end
