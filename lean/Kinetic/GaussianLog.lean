module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem gaussian_shift_log {δ : ℝ} (hδ : 0 < δ) (k h : Vel) (R : Vel ≃ₗᵢ[ℝ] Vel) :
    Real.log (gRel δ (k-h) / gRel δ (R k-h)) = inner ℝ k (h - R.symm h) / (2 * δ^2) := by
  have hC : 0 < (4 * Real.pi * δ^2) ^ (-3/2 : ℝ) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hpos (v : Vel) : 0 < gRel δ v := by
    unfold gRel
    exact mul_pos hC (Real.exp_pos _)
  have hlog (v : Vel) :
      Real.log (gRel δ v) =
        Real.log ((4 * Real.pi * δ^2) ^ (-3/2 : ℝ)) + (-‖v‖^2 / (4*δ^2)) := by
    unfold gRel
    rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hnorm : ‖R k - h‖ = ‖k - R.symm h‖ := by
    simpa only [map_sub, R.apply_symm_apply] using R.norm_map (k - R.symm h)
  rw [Real.log_div (hpos _).ne' (hpos _).ne', hlog, hlog, hnorm,
    norm_sub_sq_real, norm_sub_sq_real, R.symm.norm_map, inner_sub_right]
  field_simp <;> ring

end Kinetic
end
