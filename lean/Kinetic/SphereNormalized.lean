module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing
public import Kinetic.Gaussian

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem sphere_univ : sphereLaw univ = 1 := by
  let area := (volume : Measure Vel).toSphere
  change ((area univ)⁻¹ • area) univ = 1
  rw [Measure.smul_apply, smul_eq_mul]
  apply ENNReal.inv_mul_cancel
  · have hne : area ≠ 0 := by
      apply Measure.toSphere_ne_zero
    intro h
    apply hne
    ext s
    change area s = 0
    exact le_antisymm ((measure_mono (subset_univ s)).trans h.le) bot_le
  · exact measure_ne_top area univ

theorem sphere_integral_bound (f : Direction → ℝ) :
    ENNReal.ofReal |∫ σ, f σ ∂sphereLaw| ≤ ∫⁻ σ, ENNReal.ofReal |f σ| ∂sphereLaw := by
  simp only [← Real.eNorm_eq_ofReal_abs]
  apply enorm_integral_le_lintegral_enorm

end Kinetic
end
