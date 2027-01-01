module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem j_homogeneous {p : ℝ} (hp : 0 ≤ p) (x y : ℝ) :
    (p*x-p*y) * Real.log (p*x/(p*y)) = p * ((x-y) * Real.log (x/y)) := by
  rcases eq_or_lt_of_le hp with h | h
  · simp [← h]
  · rw [mul_div_mul_left x y h.ne', ← mul_sub, mul_assoc]

theorem j_homogeneous_right {p : ℝ} (hp : 0 ≤ p) (x y : ℝ) :
    (x*p-y*p) * Real.log (x*p/(y*p)) = p * ((x-y) * Real.log (x/y)) := by
  rw [mul_comm x p, mul_comm y p]
  exact j_homogeneous hp x y

end Kinetic
end
