module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing
public import Kinetic.GaussianSpace

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem inverse_move {ψ : ℝ} {R : Vel ≃ₗᵢ[ℝ] Vel}
    (hR : ∀ k, ‖k - R k‖ ≤ ψ * ‖k‖) (h : Vel) :
    ‖h - R.symm h‖ ≤ ψ * ‖h‖ := by
  rw [norm_sub_rev]
  simpa only [R.apply_symm_apply, R.symm.norm_map] using hR (R.symm h)

theorem inverse_shift (δ : ℝ) (R : Vel ≃ₗᵢ[ℝ] Vel) (k h : Vel) :
    gRel δ (R k - h) = gRel δ (k - R.symm h) := by
  have hn : ‖R k - h‖ = ‖k - R.symm h‖ := by
    rw [← R.norm_map (k - R.symm h), map_sub, R.apply_symm_apply]
  unfold gRel
  rw [hn]

end Kinetic
end
