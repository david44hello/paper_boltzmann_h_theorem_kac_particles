module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem jump_momentum (l : Vel →L[ℝ] ℝ) (z : Collision) : jump l z = 0 := by
  simp only [jump, pairTest, map_add, map_sub]
  ring

theorem jump_energy (z : Collision) : jump (fun v => ‖v‖^2) z = 0 := by
  have hσ : ‖z.2.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using z.2.property
  have hk : ‖‖z.1.2‖ • z.2.val‖ = ‖z.1.2‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hσ, mul_one]
  have hh : ‖(1/2 : ℝ) • (‖z.1.2‖ • z.2.val)‖ =
      ‖(1/2 : ℝ) • z.1.2‖ := by
    rw [norm_smul, hk, norm_smul]
  simp only [jump, pairTest, norm_add_sq_real, norm_sub_sq_real, hh]
  ring

end Kinetic
end
