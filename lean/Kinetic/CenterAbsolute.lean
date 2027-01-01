module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing
public import Kinetic.Gaussian
public import Kinetic.SphereNormalized

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem weighted_center {U p : Pair → ℝ} (hu : Measurable U)
    (hm : Measurable p) (hp : ∀ z, 0 ≤ p z)
    (hi : Integrable (fun z => p z * |U z|))
    (hb : (∫⁻ z, ENNReal.ofReal (p z * |radialMean U z|)) ≤
      ∫⁻ z, ENNReal.ofReal (p z * |U z|)) :
    Integrable (fun z => p z * |U z-radialMean U z|) ∧
    (∫ z, p z * |U z-radialMean U z|) ≤ 2 * ∫ z, p z * |U z| := by
  letI : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  have hr : Measurable (radialMean U) := by
    have hc : Continuous (fun x : Pair × Direction =>
        (x.1.1, ‖x.1.2‖ • x.2.val)) := by
      fun_prop
    have hf : StronglyMeasurable (fun x : Pair × Direction =>
        U (x.1.1, ‖x.1.2‖ • x.2.val)) :=
      (hu.comp hc.measurable).stronglyMeasurable
    unfold radialMean
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    exact hf
  have hu0 : ∀ᵐ z ∂(volume : Measure Pair), 0 ≤ p z * |U z| :=
    Eventually.of_forall fun z => mul_nonneg (hp z) (abs_nonneg _)
  have hr0 : ∀ᵐ z ∂(volume : Measure Pair), 0 ≤ p z * |radialMean U z| :=
    Eventually.of_forall fun z => mul_nonneg (hp z) (abs_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hu0] at hb
  have hri : Integrable (fun z => p z * |radialMean U z|) := by
    refine ⟨(hm.mul hr.abs).aestronglyMeasurable, ?_⟩
    have he : ∀ z, ‖p z * |radialMean U z|‖ₑ =
        ENNReal.ofReal (p z * |radialMean U z|) := by
      intro z
      rw [Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (mul_nonneg (hp z) (abs_nonneg _))]
    change (∫⁻ z, ‖p z * |radialMean U z|‖ₑ) < ⊤
    simp only [he]
    exact lt_of_le_of_lt hb ENNReal.ofReal_lt_top
  have hbound : (∫ z, p z * |radialMean U z|) ≤ ∫ z, p z * |U z| := by
    rw [← ofReal_integral_eq_lintegral_ofReal hri hr0] at hb
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae hr0),
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hu0)] using ht
  have hsum : Integrable (fun z =>
      p z * |U z| + p z * |radialMean U z|) :=
    hi.add hri
  have hle : ∀ z, p z * |U z - radialMean U z| ≤
      p z * |U z| + p z * |radialMean U z| := by
    intro z
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hp z)
    simpa only [Real.norm_eq_abs] using norm_sub_le (U z) (radialMean U z)
  have hcenter : Integrable (fun z => p z * |U z - radialMean U z|) := by
    refine hsum.mono' (hm.mul (hu.sub hr).abs).aestronglyMeasurable ?_
    apply Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (hp z) (abs_nonneg _))]
    exact hle z
  refine ⟨hcenter, (integral_mono hcenter hsum hle).trans ?_⟩
  rw [integral_add hi hri, two_mul]
  exact add_le_add le_rfl hbound

end Kinetic
end
