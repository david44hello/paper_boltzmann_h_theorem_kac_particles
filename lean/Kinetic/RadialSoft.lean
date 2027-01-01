module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RadialWeight

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Radial

open scoped ContDiff

def soft (R : ℝ) (v : Vel) := R * ‖v‖^2 / (R + ‖v‖^2)

theorem soft_smooth {R : ℝ} (hr : 0 < R) : ContDiff ℝ ∞ (soft R) :=
  (contDiff_const.mul (contDiff_norm_sq ℝ)).div
    (contDiff_const.add (contDiff_norm_sq ℝ)) (fun v => by positivity)

theorem soft_bounds {R : ℝ} (hr : 0 < R) (v : Vel) :
    0 ≤ soft R v ∧ soft R v ≤ cap R v ∧ cap R v ≤ 2 * soft R v := by
  have h := sq_nonneg ‖v‖
  unfold soft cap
  refine ⟨by positivity, le_min ?_ ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith only [sq_nonneg R]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (‖v‖^2)]
  · rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    rcases le_total R (‖v‖^2) with he|he
    · rw [min_eq_left he]
      nlinarith only [mul_le_mul_of_nonneg_left he hr.le]
    · rw [min_eq_right he]
      nlinarith only [mul_le_mul_of_nonneg_left he h]

theorem soft_norm {R : ℝ} (hr : 0 < R) (v : Vel) : ‖soft R v‖ ≤ 1 * cap R v := by
  rw [Real.norm_of_nonneg (soft_bounds hr v).1,one_mul]
  exact (soft_bounds hr v).2.1

theorem soft_int {R : ℝ} (hr : 0 < R) {u : Density} (h : Integrable u) :
    Integrable (fun v => soft R v * u v) := by
  refine h.bdd_mul (c := R) (soft_smooth hr).continuous.aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (soft_bounds hr v).1]
  exact (soft_bounds hr v).2.1.trans (min_le_left ..)

theorem cap_to_soft {R : ℝ} (hr : 0 < R) {u : Density} (h : Integrable u)
    (hn : ∀ v, 0 ≤ u v) : clipped R u ≤ 2 * (∫ v, soft R v * u v) := by
  rw [← integral_const_mul]
  refine integral_mono (cap_int hr.le h) ((soft_int hr h).const_mul _) ?_
  intro v
  change cap R v * u v ≤ 2 * (soft R v * u v)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (soft_bounds hr v).2.2 (hn v)

theorem soft_to_energy {R : ℝ} (hr : 0 < R) {u : Density} (h : Integrable u)
    (hn : ∀ v, 0 ≤ u v) (he : Integrable (fun v => ‖v‖^2 * u v)) :
    (∫ v, soft R v * u v) ≤ energy u :=
  integral_mono (soft_int hr h) he (fun v => mul_le_mul_of_nonneg_right
    ((soft_bounds hr v).2.1.trans (min_le_right ..)) (hn v))

end Radial

end Kinetic
end
