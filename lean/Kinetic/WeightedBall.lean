module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem log_growth_moment {s a : ℝ} (hs : 1 ≤ s) (ha : 0 < a) :
    (1 + Real.log s)^2 ≤ (1 + 4/a)^2 * s ^ (a/2) := by
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hc : 0 < 4 / a := div_pos (by norm_num) ha
  have hlog0 : 0 ≤ Real.log s := Real.log_nonneg hs
  have hx1 : 1 ≤ s ^ (a/4) := Real.one_le_rpow hs (by linarith)
  have h : Real.log (s ^ (a/4)) ≤ s ^ (a/4) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hs0 (a/4))
  rw [Real.log_rpow hs0] at h
  have hsq : s ^ (a/2) = (s ^ (a/4))^2 := by
    rw [pow_two, ← Real.rpow_add hs0]
    congr 1
    ring
  rw [hsq]
  generalize s ^ (a/4) = x at hx1 h ⊢
  have hca : 4 / a * (a / 4) = 1 := by
    field_simp
  have h2 : Real.log s ≤ 4 / a * (x - 1) := by
    have h1 := mul_le_mul_of_nonneg_left h hc.le
    rw [← mul_assoc, hca, one_mul] at h1
    exact h1
  have h3 : 1 + Real.log s ≤ (1 + 4 / a) * x := by
    have e1 : 4 / a * (x - 1) = 4 / a * x - 4 / a := by ring
    have e2 : (1 + 4 / a) * x = x + 4 / a * x := by ring
    rw [e1] at h2
    rw [e2]
    linarith
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by linarith) h3 2

end Kinetic
end
