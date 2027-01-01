module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing
public import Kinetic.Gaussian

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem small_cosh_gain {δ : ℝ} (hδ : 0 < δ) (k h : Vel) (hk : ‖k‖ ≤ δ) :
    |Real.cosh (crossArg δ k h) - 1| ≤
      (‖k‖/δ)^2 * (‖h‖/δ)^2 * Real.exp (‖h‖ / (2*δ)) / 8 := by
  obtain ⟨h₀, h₁⟩ := even_gaussian_gain (crossArg δ k h)
  have hcross : |crossArg δ k h| ≤ ‖k‖ * ‖h‖ / (2 * δ^2) := by
    rw [crossArg, abs_div, abs_of_pos (show 0 < 2 * δ^2 by positivity)]
    exact div_le_div_of_nonneg_right (abs_real_inner_le_norm k h) (by positivity)
  have hsmall : |crossArg δ k h| ≤ ‖h‖ / (2 * δ) := by
    calc
      |crossArg δ k h| ≤ ‖k‖ * ‖h‖ / (2 * δ^2) := hcross
      _ ≤ δ * ‖h‖ / (2 * δ^2) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hk (norm_nonneg h)) (by positivity)
      _ = ‖h‖ / (2 * δ) := by
        field_simp <;> ring
  have hsq : (crossArg δ k h)^2 ≤ (‖k‖ * ‖h‖ / (2 * δ^2))^2 := by
    rw [← sq_abs (crossArg δ k h), sq, sq]
    exact mul_self_le_mul_self (abs_nonneg _) hcross
  rw [abs_of_nonneg h₀]
  calc
    Real.cosh (crossArg δ k h) - 1
        ≤ (crossArg δ k h)^2 / 2 * Real.exp |crossArg δ k h| := h₁
    _ ≤ (‖k‖ * ‖h‖ / (2 * δ^2))^2 / 2 * Real.exp (‖h‖ / (2 * δ)) := by
      exact mul_le_mul
        (div_le_div_of_nonneg_right hsq (by norm_num))
        (Real.exp_le_exp.mpr hsmall)
        (Real.exp_pos _).le
        (by positivity)
    _ = (‖k‖/δ)^2 * (‖h‖/δ)^2 * Real.exp (‖h‖ / (2*δ)) / 8 := by
      field_simp <;> ring

end Kinetic
end
