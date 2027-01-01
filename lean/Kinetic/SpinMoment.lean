module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SpinProjection
public import Kinetic.KernelBase
public import Kinetic.AxisMoment

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


attribute [local instance] frame_topological

def baseDeflection (b : ℝ → ℝ) (p : ℝ) := ENNReal.ofReal (b (deflectionAngle p))

theorem baseDeflection_meas {b : ℝ → ℝ} (h : BaseAngular b) :
    Measurable (baseDeflection b) := (h.meas.comp deflectionAngle_meas).ennreal_ofReal

theorem angle_upper_sq {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    deflectionAngle q ^ 2 ≤ Real.pi^2 * q := by
  have hm := deflectionAngle_mem hq
  have h := Real.cos_le_one_sub_mul_cos_sq
    (show |deflectionAngle q| ≤ Real.pi by rw [abs_of_pos hm.1]; exact hm.2.le)
  have he : Real.cos (deflectionAngle q) = 1 - 2*q :=
    Real.cos_arccos (by linarith [hq.2]) (by linarith [hq.1])
  rw [he] at h
  field_simp at h
  linarith

theorem deflection_moment {b : ℝ → ℝ} (hb : BaseAngular b) :
    (∫⁻ p in Ioo (0:ℝ) 1, baseDeflection b p * ENNReal.ofReal p) ≤
      ENNReal.ofReal (1/4:ℝ) * angularMoment b 2 := by
  have he : angularMoment b 2 =
      ∫⁻ p in Ioo (0:ℝ) 1, ENNReal.ofReal (b (deflectionAngle p) * deflectionAngle p^2) :=
    (angular_moment_change hb.meas (fun θ _ => hb.nonneg θ)).symm
  have hm := ((hb.meas.comp deflectionAngle_meas).mul
    (deflectionAngle_meas.pow_const (2:ℕ))).ennreal_ofReal
  rw [he,← lintegral_const_mul _ (show Measurable (fun p =>
    ENNReal.ofReal (b (deflectionAngle p) * deflectionAngle p^2)) from hm)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
  simp only [baseDeflection,← ENNReal.ofReal_mul (hb.nonneg _),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/4)]
  apply ENNReal.ofReal_le_ofReal
  linarith only [mul_le_mul_of_nonneg_left (deflectionAngle_sq hp) (hb.nonneg (deflectionAngle p))]

theorem mixture_moment {μ : Measure ℝ} (hq : ∀ᵐ q ∂μ, q ∈ Ioo (0:ℝ) 1)
    {b : ℝ → ℝ} (hb : BaseAngular b) (hp : projectsTo μ (baseDeflection b)) :
    (∫⁻ q, ENNReal.ofReal (deflectionAngle q^2) ∂μ) ≤
      ENNReal.ofReal (3*Real.pi^2/8) * angularMoment b 2 := by
  have ht := deflection_moment hb
  have he := hp ENNReal.ofReal ENNReal.measurable_ofReal
  rw [he] at ht
  let C := 3 * Real.pi^2 / 2
  have hC : 0 ≤ C := by unfold C; positivity
  have hc : ENNReal.ofReal (3*Real.pi^2/8) = ENNReal.ofReal C * ENNReal.ofReal (1/4:ℝ) := by
    rw [← ENNReal.ofReal_mul hC]
    congr 1
    unfold C
    ring
  rw [hc,mul_assoc]
  refine le_trans ?_ (mul_le_mul_right ht (ENNReal.ofReal C))
  have hm : Measurable (deflectionIntegral ENNReal.ofReal) := by
    have h : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (z.1*(1-z.2^2))) := by fun_prop
    exact h.lintegral_prod_right'.div_const 2
  rw [← lintegral_const_mul _ hm]
  refine lintegral_mono_ae (hq.mono (fun q h => ?_))
  change ENNReal.ofReal (deflectionAngle q^2) ≤ ENNReal.ofReal C *
    deflectionIntegral ENNReal.ofReal q
  rw [deflectionIntegral,mean_deflection h.1.le,← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal ((angle_upper_sq h).trans_eq (by unfold C; ring))

def spinAngle (r : Spin) := deflectionAngle r.1

theorem spinAngle_moment {μ : Measure ℝ} (hq : ∀ᵐ q ∂μ, q ∈ Ioo (0:ℝ) 1)
    {b : ℝ → ℝ} (hb : BaseAngular b) (hp : projectsTo μ (baseDeflection b)) :
    (∫⁻ r, ENNReal.ofReal (spinAngle r^2) ∂spinLaw μ) ≤
      ENNReal.ofReal (3*Real.pi^2/8) * angularMoment b 2 := by
  have hm : Measurable (fun r : Spin => ENNReal.ofReal (spinAngle r^2)) :=
    ((deflectionAngle_meas.comp measurable_fst).pow_const _).ennreal_ofReal
  unfold spinLaw
  rw [lintegral_prod _ hm.aemeasurable]
  simpa [spinAngle] using mixture_moment hq hb hp

end Kinetic
end
