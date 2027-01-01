module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing
public import Kinetic.RotatedDifference

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem rot_gain_square {δ ψ : ℝ} (hd : 0 < δ) (hψ : 0 ≤ ψ)
    (R : Vel ≃ₗᵢ[ℝ] Vel) (k h : Vel) (hk : ‖k‖ ≤ δ) (hR : ‖k - R k‖ ≤ ψ * ‖k‖)
    (p x : ℝ) :
    (p * radialFactor δ h * (Real.cosh (crossArg δ k h) - Real.cosh (crossArg δ (R k) h)) * x)^2 ≤
      (p * radialFactor δ h * x) *
        (p * ψ^2 * (‖k‖/δ)^4 * momentWeight (‖h‖/δ) * x) := by
  let d := Real.cosh (crossArg δ k h) - Real.cosh (crossArg δ (R k) h)
  let b := ψ * (‖k‖/δ)^2 * (‖h‖/δ)^2 * Real.exp (‖h‖/(2*δ))
  have hg : |d| ≤ b / 4 := rot_cosh_gain hd hψ R k h hk hR
  have hb : |d| ≤ b := by
    linarith only [hg, abs_nonneg d]
  have hsq : d^2 ≤ b^2 := by
    rw [← sq_abs d]
    exact pow_le_pow_left₀ (abs_nonneg d) hb 2
  have hexp : radialFactor δ h * Real.exp (‖h‖/(2*δ))^2 =
      Real.exp (-(‖h‖/δ)^2 / 4 + ‖h‖/δ) := by
    unfold radialFactor
    rw [sq (Real.exp _), ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp <;> ring
  calc
    (p * radialFactor δ h * d * x)^2 =
        (p * radialFactor δ h * x)^2 * d^2 := by ring
    _ ≤ (p * radialFactor δ h * x)^2 * b^2 :=
      mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = (p * radialFactor δ h * x) *
        (p * ψ^2 * (‖k‖/δ)^4 * momentWeight (‖h‖/δ) * x) := by
      unfold momentWeight
      rw [← hexp]
      dsimp [b]
      ring

end Kinetic
end
