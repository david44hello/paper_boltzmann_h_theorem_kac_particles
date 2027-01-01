module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.PairCorrection

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem outer_radial (r : ℝ) (U : Pair → ℝ) (z : Pair) :
    radialMean (outerFlux r U) z = if r ≤ ‖z.2‖ then radialMean U z else 0 := by
  by_cases h : r ≤ ‖z.2‖
  · rw [if_pos h]
    apply integral_congr_ae
    filter_upwards with σ
    have hh := mem_sphere_zero_iff_norm.mp σ.property
    simp [outerFlux, norm_smul, hh, h]
  · simp only [radialMean, truncation_on_sphere (not_le.mp h) U, integral_zero, if_neg h]

theorem inner_radial (r : ℝ) (U : Pair → ℝ) (z : Pair) :
    radialMean (innerFlux r U) z = if r ≤ ‖z.2‖ then 0 else radialMean U z := by
  have he (σ : Direction) :
      innerFlux r U (z.1, ‖z.2‖ • σ.val) =
        if r ≤ ‖z.2‖ then 0 else U (z.1, ‖z.2‖ • σ.val) := by
    have hh := mem_sphere_zero_iff_norm.mp σ.property
    by_cases h : r ≤ ‖z.2‖ <;> simp [innerFlux,outerFlux,norm_smul,hh,h]
  by_cases h : r ≤ ‖z.2‖ <;> simp [radialMean,he,h]

theorem cut_centered_linear (r δ : ℝ) (U : Pair → ℝ) (z : Pair) :
    centeredSmall δ (innerFlux r U) z =
      centeredSmall δ U z - centeredSmall δ (outerFlux r U) z := by
  by_cases h : r ≤ ‖z.2‖ <;> by_cases hd : ‖z.2‖ < δ <;>
    simp only [centeredSmall,outer_radial,inner_radial,h,hd,ite_true,ite_false,
      not_true_eq_false,innerFlux,outerFlux,sub_self,sub_zero]

theorem cut_small_linear {r δ : ℝ} {U : Pair → ℝ} {c k : Vel}
    (hi : Integrable (smallIntegrand δ U c k))
    (ho : Integrable (smallIntegrand δ (outerFlux r U) c k)) :
    smallFlux δ (innerFlux r U) c k =
      smallFlux δ U c k - smallFlux δ (outerFlux r U) c k := by
  unfold smallFlux
  rw [← mul_sub, ← integral_sub hi ho]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  simp only [smallIntegrand,cut_centered_linear,mul_sub]

theorem cut_smoothing_near {r δ : ℝ} (hr : r ≤ δ) {U : Pair → ℝ} {c k : Vel}
    (hi : Integrable (smallIntegrand δ U c k))
    (ho : Integrable (smallIntegrand δ (outerFlux r U) c k)) :
    smoothFlux δ (innerFlux r U) c k =
      smoothFlux δ U c k - smoothFlux δ (outerFlux r U) c k := by
  have hs (V : Pair → ℝ) : smoothFlux δ V c k =
      smoothPair δ (outerFlux δ V) c k + smallFlux δ V c k := rfl
  have h₁ : outerFlux δ (innerFlux r U) = 0 := by
    funext z
    by_cases h : δ ≤ ‖z.2‖
    · simp [outerFlux,innerFlux,h,hr.trans h]
    · exact if_neg h
  have h₂ : outerFlux δ (outerFlux r U) = outerFlux δ U := by
    funext z
    by_cases h : δ ≤ ‖z.2‖
    · simp [outerFlux,h,hr.trans h]
    · simp [outerFlux,h]
  rw [hs,hs,hs,h₁,h₂,cut_small_linear hi ho]
  simp [smoothPair]

end Kinetic
end
