module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing
public import Kinetic.GaussianSpace
public import Kinetic.ShiftPair
public import Kinetic.InverseMove
public import Kinetic.GaussianLog
public import Kinetic.RelativeMoment
public import Kinetic.SymmetryKernel
public import Kinetic.DissReal

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def shiftJ (δ : ℝ) (R : Vel ≃ₗᵢ[ℝ] Vel) (k h : Vel) : ℝ :=
  (gRel δ (k-h) - gRel δ (R k-h)) * Real.log (gRel δ (k-h) / gRel δ (R k-h))

theorem shiftJ_integral {δ : ℝ} (hd : 0 < δ) (R : Vel ≃ₗᵢ[ℝ] Vel) (h : Vel)
    (hi : Integrable (gRel δ)) (hu : (∫ k, gRel δ k) = 1) :
    (∫⁻ k, ENNReal.ofReal (shiftJ δ R k h)) =
      ENNReal.ofReal (‖h - R.symm h‖^2 / (2*δ^2)) := by
  obtain ⟨hI, hval⟩ :=
    shift_pair_identity hd hi (relative_first_moment hd) hu h (R.symm h)
  have heq : (fun k : Vel => shiftJ δ R k h) =
      (fun k : Vel => (gRel δ (k-h) - gRel δ (k-R.symm h)) *
        inner ℝ k (h-R.symm h) * (2*δ^2)⁻¹) := by
    funext k
    rw [shiftJ, gaussian_shift_log hd k h R, inverse_shift δ R k h,
      ← mul_div_assoc, div_eq_mul_inv]
  have hJ : Integrable (fun k : Vel => shiftJ δ R k h) := by
    rw [heq]
    exact hI.mul_const _
  have hg (v : Vel) : 0 ≤ gRel δ v := by
    unfold gRel
    exact (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)).le
  have hn : 0 ≤ᵐ[volume] (fun k : Vel => shiftJ δ R k h) := by
    filter_upwards with k
    exact j_nonneg (hg (k-h)) (hg (R k-h))
  rw [← ofReal_integral_eq_lintegral_ofReal hJ hn, heq,
    integral_mul_const, hval, div_eq_mul_inv]

end Kinetic
end
