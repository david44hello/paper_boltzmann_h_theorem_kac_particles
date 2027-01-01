module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RadialFrequency
public import Kinetic.MomentumTest

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Radial

def cap (R : ℝ) (x : Vel) := min R (‖x‖^2)
def clipped (R : ℝ) (u : Density) := ∫ v, cap R v * u v
def probe (φ : Density) (z : Collision) := φ (velocities z.1).1
def loss (γ : ℝ) (u : Density) (φ : Density) (z : Collision) :=
  probe φ z * (‖z.1.2‖^γ * incoming u z)

theorem cap_nonneg {R : ℝ} (hr : 0 ≤ R) (x : Vel) : 0 ≤ cap R x :=
  le_min hr (sq_nonneg _)

theorem cap_meas (R : ℝ) : Measurable (cap R) := by unfold cap; fun_prop

theorem cap_int {R : ℝ} (hr : 0 ≤ R) {u : Density} (hi : Integrable u) :
    Integrable (fun v => cap R v * u v) := by
  refine hi.bdd_mul (c := R) (cap_meas R).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (cap_nonneg hr v)]
  exact min_le_left ..

theorem cap_power {γ R D : ℝ} (hl : -2 < γ) (hu : γ < 0) (hR : 0 ≤ R)
    (hd : 1 ≤ D) {v : Vel} (hv : v ≠ 0) :
    cap R v * ‖v‖^γ ≤ D^2 + D^γ * cap R v := by
  have hp := norm_pos_iff.mpr hv
  have hD := zero_lt_one.trans_le hd
  have hb := cap_nonneg hR v
  rcases le_total D ‖v‖ with h|h
  · exact (mul_comm _ _).trans_le ((mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hD h hu.le) hb).trans (le_add_of_nonneg_left (sq_nonneg _)))
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  refine (mul_le_mul_of_nonneg_right (min_le_right R (‖v‖^2))
    (Real.rpow_nonneg (norm_nonneg _) γ)).trans ?_
  rw [← Real.rpow_two, ← Real.rpow_add hp, ← Real.rpow_two]
  exact (Real.rpow_le_rpow hp.le h (by linarith : 0 ≤ 2+γ)).trans
    (Real.rpow_le_rpow_of_exponent_le hd (by linarith))

theorem loss_meas {φ u : Density} (hφ : Measurable φ) (hu : Measurable u) (γ : ℝ) :
    Measurable (loss γ u φ) := by
  have hm : Measurable (probe φ) :=
    hφ.comp (measurable_fst.comp (velocityEquiv.measurable.comp measurable_fst))
  exact hm.mul (((measurable_snd.comp measurable_fst).norm.pow_const _).mul (incoming_meas hu))

theorem loss_nonneg {φ u : Density} (hφ : ∀ v, 0 ≤ φ v) (hu : ∀ v, 0 ≤ u v)
    (γ : ℝ) (z : Collision) : 0 ≤ loss γ u φ z :=
  mul_nonneg (hφ _) (mul_nonneg (by positivity) (mul_nonneg (hu _) (hu _)))

end Radial

end Kinetic
end
