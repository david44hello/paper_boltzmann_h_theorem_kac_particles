module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.LogMean
public import Kinetic.EntropyBound
public import Kinetic.MeanUpper
public import Kinetic.QuadSplit
public import Kinetic.MomentControl

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem action_factor {p u w x y : ℝ} (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hf : quadratic u (w * logMean x y) < ⊤) :
    (p*u)^2 = (p * logMean x y) * (p*w*(quadratic u (w * logMean x y)).toReal) := by
  rw [mul_pow, quadratic_finite_sq (mul_nonneg hw (mean_nonneg hx hy)) hf]
  ring

theorem action_factor_small {p u w x y r K t : ℝ}
    (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : Real.exp (-1) ≤ t)
    (hk : r^4*w ≤ K) (hf : quadratic u (w * logMean x y) < ⊤) :
    (p*r^2*|u|)^2 ≤ (p*t*((x+y)/2)) *
      (Real.exp 1 * K * (p*(quadratic u (w * logMean x y)).toReal)) := by
  have ht1 : 1 ≤ t * Real.exp 1 := by
    calc
      (1 : ℝ) = Real.exp (-1) * Real.exp 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ ≤ t * Real.exp 1 :=
        mul_le_mul_of_nonneg_right ht (Real.exp_pos 1).le
  have hK : 0 ≤ K := (show 0 ≤ r^4*w by positivity).trans hk
  have hm : logMean x y ≤ (t * Real.exp 1) * ((x+y)/2) := by
    calc
      logMean x y ≤ (x+y)/2 := mean_upper hx hy
      _ = 1 * ((x+y)/2) := (one_mul _).symm
      _ ≤ (t * Real.exp 1) * ((x+y)/2) :=
        mul_le_mul_of_nonneg_right ht1 (by positivity)
  calc
    (p*r^2*|u|)^2 =
        (p^2 * (quadratic u (w * logMean x y)).toReal) *
          (r^4*w * logMean x y) := by
      rw [mul_pow, sq_abs,
        quadratic_finite_sq (mul_nonneg hw (mean_nonneg hx hy)) hf]
      ring
    _ ≤ (p^2 * (quadratic u (w * logMean x y)).toReal) *
          (K * ((t * Real.exp 1) * ((x+y)/2))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hk hm (mean_nonneg hx hy) hK)
        (mul_nonneg (sq_nonneg p) ENNReal.toReal_nonneg)
    _ = (p*t*((x+y)/2)) *
        (Real.exp 1 * K * (p*(quadratic u (w * logMean x y)).toReal)) := by
      ring

end Kinetic
end
