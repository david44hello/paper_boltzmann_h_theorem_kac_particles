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

theorem center_flux_gain {δ : ℝ} (hd : 0 < δ) (k h : Vel) (hh : ‖h‖ ≤ δ) :
    |radialFactor δ h * (Real.cosh (crossArg δ k h) - 1)| ≤
      (‖k‖^2/δ^4 * Real.exp (‖k‖/(2*δ))) * ‖h‖^2 := by
  have hden : 0 < 2 * δ^2 := by positivity
  have hcross : |crossArg δ k h| ≤ ‖k‖ * ‖h‖ / (2 * δ^2) := by
    rw [crossArg, abs_div, abs_of_pos hden]
    exact div_le_div_of_nonneg_right (abs_real_inner_le_norm k h) hden.le
  have hsmall : |crossArg δ k h| ≤ ‖k‖ / (2 * δ) := by
    calc
      _ ≤ ‖k‖ * ‖h‖ / (2 * δ^2) := hcross
      _ ≤ ‖k‖ * δ / (2 * δ^2) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hh (norm_nonneg k)) hden.le
      _ = ‖k‖ / (2 * δ) := by
        field_simp <;> ring
  have hsq : crossArg δ k h ^ 2 / 2 ≤ ‖k‖^2 / δ^4 * ‖h‖^2 := by
    calc
      _ ≤ (‖k‖ * ‖h‖ / (2 * δ^2)) ^ 2 / 2 := by
        rw [← sq_abs (crossArg δ k h)]
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) hcross 2) (by norm_num)
      _ = (‖k‖^2 / δ^4 * ‖h‖^2) / 8 := by
        field_simp <;> ring
      _ ≤ ‖k‖^2 / δ^4 * ‖h‖^2 := by
        exact div_le_self (by positivity) (by norm_num)
  have hr₀ : 0 ≤ radialFactor δ h := by
    unfold radialFactor
    exact (Real.exp_pos _).le
  have hr₁ : radialFactor δ h ≤ 1 := by
    unfold radialFactor
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  obtain ⟨hcosh, hgain⟩ := even_gaussian_gain (crossArg δ k h)
  rw [abs_of_nonneg (mul_nonneg hr₀ hcosh)]
  calc
    _ ≤ Real.cosh (crossArg δ k h) - 1 :=
      mul_le_of_le_one_left hcosh hr₁
    _ ≤ crossArg δ k h ^ 2 / 2 * Real.exp |crossArg δ k h| := hgain
    _ ≤ (‖k‖^2 / δ^4 * ‖h‖^2) * Real.exp (‖k‖ / (2 * δ)) :=
      mul_le_mul hsq (Real.exp_le_exp.mpr hsmall)
        (Real.exp_pos _).le (by positivity)
    _ = (‖k‖^2/δ^4 * Real.exp (‖k‖/(2*δ))) * ‖h‖^2 := by
      ring

end Kinetic
end
