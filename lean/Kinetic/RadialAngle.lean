module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.PrePost
public import Kinetic.Consequences

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Radial

variable {γ : ℝ}

private theorem cone_bound (v w : Vel) (σ : Direction)
    (h : halfDrop (unitVel v) σ.val ∈ Ioo (0:ℝ) 1) :
    ‖w‖^2 * halfDrop (unitVel v) σ.val ≤ ‖v - ‖w‖ • σ.val‖^2 := by
  let p := halfDrop (unitVel v) σ.val
  have hd : inner ℝ v σ.val = ‖v‖ * (1-2*p) := by
    have h' : ‖v‖ • unitVel v = v := restore_direction v
    have he := real_inner_smul_left (x := unitVel v) (y := σ.val) (r := ‖v‖)
    rw [h'] at he
    rw [he]
    unfold p halfDrop
    ring
  rw [norm_sub_sq_real, real_inner_smul_right, norm_direction_scaled, hd]
  have ha := mul_nonneg (sq_nonneg (‖v‖-‖w‖)) (sub_nonneg.mpr h.2.le)
  have hb := mul_nonneg (mul_nonneg (norm_nonneg v)
    (add_nonneg (norm_nonneg v) (mul_nonneg zero_le_two (norm_nonneg w)))) h.1.le
  change ‖w‖^2 * p ≤ _
  change 0 ≤ _ * (1-p) at ha
  change 0 ≤ _ * p at hb
  linarith only [ha,hb]

private theorem sq_rpow (x : ℝ) (h : 0 ≤ x) (γ : ℝ) : (x^2)^(γ/2) = x^γ := by
  rw [← Real.rpow_natCast_mul h]
  norm_num
  ring_nf

def avgConstant (γ : ℝ) := ∫ p in Ioo (0:ℝ) 1, p^(γ/2)

theorem avg_nonneg (γ : ℝ) : 0 ≤ avgConstant γ :=
  setIntegral_nonneg measurableSet_Ioo (fun _ hp => Real.rpow_nonneg hp.1.le _)

theorem mean_power (hl : -2 < γ) (hu : γ < 0) (v : Vel) {w : Vel} (hw : w ≠ 0) :
    (∫⁻ σ : Direction, ENNReal.ofReal (‖v - ‖w‖ • σ.val‖^γ) ∂sphereLaw) ≤
      ENNReal.ofReal (‖w‖^γ * avgConstant γ) := by
  have hi : IntegrableOn (fun p : ℝ => p^(γ/2)) (Ioo 0 1) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (show -1 < γ/2 by linarith)).1).mono_set Ioo_subset_Ioc_self
  have hm : Measurable (fun p : ℝ => ENNReal.ofReal (p^(γ/2))) := by fun_prop
  have hn : ∀ᵐ p ∂volume.restrict (Ioo (0:ℝ) 1), 0 ≤ p^(γ/2) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hp => Real.rpow_nonneg hp.1.le _
  rw [ENNReal.ofReal_mul (by positivity), avgConstant, ofReal_integral_eq_lintegral_ofReal hi hn,
    ← sphere_drop (unitVel_norm v) hm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [(unit_drop_law (unitVel_norm v)).quasiMeasurePreserving.ae
    (ae_restrict_mem measurableSet_Ioo)] with σ hp
  have hl' := mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hw)) hp.1
  have H := Real.rpow_le_rpow_of_nonpos hl' (cone_bound v w σ hp) (by linarith : γ/2 ≤ 0)
  rw [Real.mul_rpow (sq_nonneg _) hp.1.le, sq_rpow _ (norm_nonneg _),
    sq_rpow _ (norm_nonneg _)] at H
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal H

end Radial

end Kinetic
end
