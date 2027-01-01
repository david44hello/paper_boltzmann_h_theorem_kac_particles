module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem variance_pos {f : Density} (hf : Admissible f) (hm : 0 < mass f)
    (a : Vel) (hi : Integrable (fun v => ‖v-a‖^2 * f v)) :
    0 < ∫ v, ‖v-a‖^2 * f v := by
  have hnonneg : 0 ≤ᵐ[volume] (fun v : Vel => ‖v-a‖^2 * f v) :=
    Eventually.of_forall fun v => mul_nonneg (sq_nonneg _) (hf.2.1 v)
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnonneg) ?_
  intro h
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hnonneg hi).mp h.symm
  have hne : ∀ᵐ v : Vel ∂volume, v ≠ a := by
    simp [ae_iff]
  have hfzero : f =ᵐ[volume] 0 := by
    filter_upwards [hzero, hne] with v hv hva
    change ‖v-a‖^2 * f v = 0 at hv
    exact (mul_eq_zero.mp hv).resolve_left
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hva)))
  apply (ne_of_gt hm)
  unfold mass
  rw [integral_congr_ae hfzero]
  simp

end Kinetic
end
