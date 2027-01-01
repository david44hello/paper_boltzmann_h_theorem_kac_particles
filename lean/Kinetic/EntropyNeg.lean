module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem negative_entropy_bound (x r : ℝ) (hx : 0 ≤ x) :
    -(x * Real.log x) ≤ x * r + Real.exp (-r) := by
  by_cases hx0 : x = 0
  · subst x
    simpa using (Real.exp_pos (-r)).le
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have h := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-r)) hxpos)
  rw [Real.log_div (Real.exp_pos (-r)).ne' hx0, Real.log_exp] at h
  have hmul := mul_le_mul_of_nonneg_right h hx
  simp only [sub_mul, div_mul_cancel₀ _ hx0, one_mul] at hmul
  linarith only [hmul, hx]

end Kinetic
end
