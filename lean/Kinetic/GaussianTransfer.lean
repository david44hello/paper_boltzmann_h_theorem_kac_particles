module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.DissEnvelope
public import Kinetic.KernelUnit
public import Kinetic.IntegrateTwo
public import Kinetic.IntegrateMajorant
public import Kinetic.GaussianSpace
public import Kinetic.GaussianBounds

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem gaussianKernel_unit {δ s : ℝ} (hd : 0 < δ) (hs : 0 < s)
    (y : Pair → Vel) (z : Pair) :
    (∫⁻ x, gaussianKernel δ s y x z) = 1 := by
  refine lintegral_prod_unit (μ := (volume : Measure Vel)) (ν := (volume : Measure Vel))
    ?_ ?_ (center_unit hd z.1) (relative_unit hs (y z))
  · unfold gCenter
    fun_prop
  · unfold gRel
    fun_prop

theorem gaussian_transfer {δ s : ℝ} (hd : 0 < δ) (hs : 0 < s)
    {y : Pair → Vel} (hy : Measurable y)
    {Q : Pair → ℝ≥0∞} (hq : Measurable Q) (C : ℝ≥0∞) :
    (∫⁻ x, ∫⁻ z, gaussianKernel δ s y x z * (C * Q z)) ≤ C * ∫⁻ z, Q z :=
  integrate_majorant hq (measurable_gaussianKernel hy)
    (gaussianKernel_unit hd hs y) (ae_of_all _ fun _ => le_rfl)

theorem relative_real_unit {δ : ℝ} (hd : 0 < δ) :
    Integrable (gRel δ) ∧ (∫ k, gRel δ k) = 1 := by
  have hi : Integrable (gRel δ) := by
    have h := gaussian_space (b := (4 * δ^2)⁻¹) (by positivity)
    refine (h.const_mul ((4 * Real.pi * δ^2)^(-3/2 : ℝ))).congr ?_
    filter_upwards with v
    unfold gRel
    rw [div_eq_mul_inv _ (4 * δ^2), neg_mul, neg_mul, mul_comm (‖v‖^2)]
  refine ⟨hi, ?_⟩
  have hl : (∫⁻ k, ENNReal.ofReal (gRel δ k)) = 1 := by
    simpa only [sub_zero] using relative_unit hd 0
  have hpos : ∀ᵐ k, 0 ≤ gRel δ k := ae_of_all _ fun k => (rel_bound hd k).1.le
  rw [← ofReal_integral_eq_lintegral_ofReal hi hpos] at hl
  simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae hpos), ENNReal.toReal_one]
    using congrArg ENNReal.toReal hl

end Kinetic
end
