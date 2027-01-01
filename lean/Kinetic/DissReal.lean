module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing
public import Kinetic.SymmetryKernel

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem j_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ (x - y) * Real.log (x / y) := by
  by_cases hx0 : x = 0
  · simp [hx0]
  by_cases hy0 : y = 0
  · simp [hy0]
  have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have hyp : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
  rw [Real.log_div hx0 hy0]
  rcases le_total x y with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      (sub_nonpos.mpr (Real.log_le_log hxp h))
  · exact mul_nonneg (sub_nonneg.mpr h)
      (sub_nonneg.mpr (Real.log_le_log hyp h))

theorem finite_unit_diss {b x y : ℝ} (hb : 0 < b) (hf : diss b x y < ⊤) :
    diss 1 x y < ⊤ := by
  by_cases hxy : x = y
  · simp [diss, hxy]
  by_cases hz : x = 0 ∨ y = 0
  · simp [diss, hb.ne', hxy, hz] at hf
  · rw [diss, if_neg (by simp [hxy]), if_neg hz]
    exact ENNReal.ofReal_lt_top

theorem diss_real_eq {b x y : ℝ} (hf : diss 1 x y < ⊤) :
    diss b x y = ENNReal.ofReal (b * ((x-y) * Real.log (x/y))) := by
  by_cases hb : b = 0
  · simp [diss, hb]
  by_cases hxy : x = y
  · simp [diss, hxy]
  have hz : ¬ (x = 0 ∨ y = 0) := by
    intro h
    simp [diss, hxy, h] at hf
  rw [diss, if_neg (by simp [hb, hxy]), if_neg hz, mul_assoc]

theorem diss_dominates (b x y : ℝ) :
    ENNReal.ofReal (b * ((x-y) * Real.log (x/y))) ≤ diss b x y := by
  by_cases hb : b = 0
  · simp [diss, hb]
  by_cases hxy : x = y
  · simp [diss, hxy]
  rw [diss, if_neg (by simp [hb, hxy])]
  by_cases hz : x = 0 ∨ y = 0
  · rw [if_pos hz]
    exact le_top
  · rw [if_neg hz, mul_assoc]

end Kinetic
end
