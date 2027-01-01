module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauWidth

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


theorem smoothFlux_sub {a δ : ℝ} (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ)
    {F U V : Pair → ℝ} (hf : Integrable F) (hm : Measurable F)
    (hp : ∀ z, 0 ≤ F z) (hU : Measurable U) (hV : Measurable V)
    (hA : scalarAction a F U < ⊤) (hB : scalarAction a F V < ⊤) (c k : Vel) :
    smoothFlux δ (U-V) c k = smoothFlux δ U c k - smoothFlux δ V c k := by
  have hw := radialPower_weight a
  have he (W : Pair → ℝ) : smoothFlux δ W c k =
      smoothPair δ (outerFlux δ W) c k + smallFlux δ W c k := rfl
  have hs : smallFlux δ (U-V) c k = smallFlux δ U c k - smallFlux δ V c k := by
    have hi := rotation_inner_integrable hw ha hu hd hf hm hp hU hA c k
    have hj := rotation_inner_integrable hw ha hu hd hf hm hp hV hB c k
    unfold smallFlux
    rw [← mul_sub,← integral_sub hi hj]
    congr 1
    apply integral_congr_ae
    filter_upwards [rotation_sphere_integrable hw ha hu hf hm hp hU hA,
      rotation_sphere_integrable hw ha hu hf hm hp hV hB] with z hz hy
    have hr : radialMean (U-V) z = radialMean U z - radialMean V z := integral_sub hz hy
    by_cases hk : ‖z.2‖ < δ
    · simp only [smallIntegrand,centeredSmall,ite_eq_left hk,hr,Pi.sub_apply]
      ring
    · simp [smallIntegrand,centeredSmall,hk]
  have ho : smoothPair δ (outerFlux δ (U-V)) c k =
      smoothPair δ (outerFlux δ U) c k - smoothPair δ (outerFlux δ V) c k := by
    have hi := pair_integrable (rotation_outer_integrable hw ha hd hf hm hp hU hA) hd c k false
    have hj := pair_integrable (rotation_outer_integrable hw ha hd hf hm hp hV hB) hd c k false
    have hlin (z) : outerFlux δ (U-V) z = outerFlux δ U z - outerFlux δ V z := by
      by_cases h : δ ≤ ‖z.2‖ <;> simp [outerFlux,h]
    simp only [smoothPair,hlin,mul_sub]
    exact integral_sub hi hj
  rw [he,he,he,hs,ho]
  ring

theorem controlled_work {a δ : ℝ} (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ)
    {F H G U : Pair → ℝ} (hf : Integrable F) (hm : Measurable F)
    (hp : ∀ z, 0 ≤ F z) (he : evenPair F)
    (hH : Measurable H) (hG : Measurable G) (hle : ∀ z, pairSmoothed δ F z ≤ H z)
    (hD : scalarAction (-a) H G < ⊤) (hU : Measurable U) (hA : scalarAction a F U < ⊤) :
    Integrable (scalarWork H G (Function.uncurry (smoothFlux δ U))) ∧
    |scalarIntegral H G (Function.uncurry (smoothFlux δ U))| ≤
      Real.sqrt (actionConstant 1 * (scalarAction a F U).toReal * (scalarAction (-a) H G).toReal) := by
  have hl := landau_action_smoothing ha hu hd hf hm hp he hU hA
  have ht := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := actionConstant 1)) hA
  obtain ⟨hi,hb⟩ := scalar_work_cs (smoothPair_meas hm _) (smoothPair_nonneg hp hd)
    (smoothFlux_meas hU _) hH hG hle (hl.trans_lt ht) hD
  have h := ENNReal.toReal_mono ht.ne hl
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (actionConstant_nonneg 1)] at h
  exact ⟨hi,(sqrt_work_bound hb).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h ENNReal.toReal_nonneg))⟩

end Kinetic
end
