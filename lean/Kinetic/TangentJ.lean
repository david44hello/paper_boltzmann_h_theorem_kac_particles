module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private lemma tangent_j_aux {X Y x y : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hx : 0 < x) (hy : 0 < y) :
    (Real.log X + Real.log y - (Real.log Y + Real.log x)) * x ≤
      X / Y * y - x := by
  calc
    _ = Real.log (X * y / (Y * x)) * x := by
      rw [Real.log_div (mul_pos hX hy).ne' (mul_pos hY hx).ne',
        Real.log_mul hX.ne' hy.ne', Real.log_mul hY.ne' hx.ne']
    _ ≤ (X * y / (Y * x) - 1) * x :=
      mul_le_mul_of_nonneg_right
        (Real.log_le_sub_one_of_pos
          (div_pos (mul_pos hX hy) (mul_pos hY hx))) hx.le
    _ = X / Y * y - x := by
      field_simp <;> ring

theorem tangent_j {X Y x y : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hx : 0 < x) (hy : 0 < y) :
    (Real.log (X/Y) + 1 - Y/X)*x + (Real.log (Y/X) + 1 - X/Y)*y ≤
      (x-y) * Real.log (x/y) := by
  rw [Real.log_div hX.ne' hY.ne', Real.log_div hY.ne' hX.ne',
    Real.log_div hx.ne' hy.ne']
  linear_combination tangent_j_aux hX hY hx hy + tangent_j_aux hY hX hy hx

end Kinetic
end
