module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

/-- Small-relative-velocity cancellation in an even Gaussian kernel. -/
theorem even_gaussian_gain (x : ℝ) :
    0 ≤ Real.cosh x - 1 ∧ Real.cosh x - 1 ≤ x^2 / 2 * Real.exp |x| := by
  constructor
  · exact sub_nonneg.mpr (Real.one_le_cosh x)
  · have hcosh : Real.cosh |x| = Real.cosh x := by
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, Real.cosh_neg]
    have hmul : Real.exp (-|x|) * Real.exp |x| = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hid : Real.cosh |x| - 1 =
        (1 - Real.exp (-|x|)) ^ 2 / 2 * Real.exp |x| := by
      rw [Real.cosh_eq]
      linear_combination (1 - Real.exp (-|x|) / 2) * hmul
    have h₀ : 0 ≤ 1 - Real.exp (-|x|) := by
      apply sub_nonneg.mpr
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x))
    have h₁ : 1 - Real.exp (-|x|) ≤ |x| := by
      linarith [Real.add_one_le_exp (-|x|)]
    have hsq : (1 - Real.exp (-|x|)) ^ 2 ≤ x ^ 2 := by
      rw [← sq_abs x, sq, sq]
      exact mul_self_le_mul_self h₀ h₁
    rw [← hcosh, hid]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hsq (by norm_num))
      (Real.exp_pos _).le

end Kinetic
end
