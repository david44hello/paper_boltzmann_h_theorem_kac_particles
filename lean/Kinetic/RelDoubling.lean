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

theorem relative_doubling {δ : ℝ} (hd : 0 < δ) (v : Vel) :
    gRel δ v = 8 * Real.exp (-(3:ℝ)/16 * (‖v‖/δ)^2) * gRel (2*δ) v := by
  have htwo : (2 : ℝ) ^ ((2 : ℕ) : ℝ) = 4 := by
    rw [Real.rpow_natCast]
    norm_num
  have hfour : (4 : ℝ) ^ (-3/2 : ℝ) = 1/8 := by
    rw [← htwo, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show ((2 : ℕ) : ℝ) * (-3/2 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    norm_num
  have hbase : 4 * Real.pi * (2 * δ)^2 = 4 * (4 * Real.pi * δ^2) := by
    ring
  have hexp : -‖v‖^2 / (4 * δ^2) =
      -(3 : ℝ)/16 * (‖v‖/δ)^2 + -‖v‖^2 / (4 * (2 * δ)^2) := by
    field_simp <;> ring
  unfold gRel
  rw [hbase, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4)
    (by positivity : 0 ≤ 4 * Real.pi * δ^2), hfour, hexp, Real.exp_add]
  ring

end Kinetic
end
