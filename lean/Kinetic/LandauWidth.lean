module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauFixed

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


theorem scalarIntegral_zero {a : ℝ} {F U : Pair → ℝ} (hm : Measurable F)
    (hp : ∀ z, 0 ≤ F z) (hu : Measurable U) (hz : scalarAction a F U = 0) (G : Pair → ℝ) :
    scalarIntegral F G U = 0 := by
  have he : ∀ᵐ z, actionDensity (LinearIsometryEquiv.refl ℝ Vel) (radialPower a) F U z = 0 :=
    (lintegral_eq_zero_iff (measurable_actionDensity hm hu (radialPower_weight a).1 _)).mp hz
  have hf : scalarAction a F U < ⊤ := hz.trans_lt (by simp)
  apply integral_eq_zero_of_ae
  filter_upwards [he,scalarField_zero hm hp hu hf] with z h h₀
  have hu₀ := h₀.1 (congrArg ENNReal.toReal h)
  simp [scalarWork,hu₀]

def smoothScalarWork (δ : ℝ) (i : Fin 3) (F U : Pair → ℝ) :=
  scalarWork (pairSmoothed δ F) (angularSmooth δ i F) (Function.uncurry (smoothFlux δ U))

theorem smooth_scalar_bound {δ a : ℝ} (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ)
    {F U G : Pair → ℝ} (hf : Integrable F) (hm : Measurable F)
    (hp : ∀ z, 0 ≤ F z) (he : evenPair F) (hU : Measurable U)
    (hA : scalarAction a F U < ⊤) (hD : scalarAction (-a) F G < ⊤) (i : Fin 3)
    (hl : scalarAction (-a) (pairSmoothed δ F) (angularSmooth δ i F) ≤
      ENNReal.ofReal (preservationConstant 1) * scalarAction (-a) F G) :
    Integrable (smoothScalarWork δ i F U) ∧
    (∫ z, |smoothScalarWork δ i F U z|)^2 ≤
      actionConstant 1 * (scalarAction a F U).toReal *
        (preservationConstant 1 * (scalarAction (-a) F G).toReal) := by
  have h₁ := landau_action_smoothing ha hu hd hf hm hp he hU hA
  have h₂ := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := actionConstant 1)) hA
  have h₃ := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := preservationConstant 1)) hD
  have hs := smoothPair_meas hm δ
  obtain ⟨hi,hb⟩ := scalar_work_cs hs (smoothPair_nonneg hp hd) (smoothFlux_meas hU δ)
    hs (angularSmooth_measurable hm δ i) (fun _ => le_rfl) (h₁.trans_lt h₂) (hl.trans_lt h₃)
  have hc : 0 ≤ preservationConstant 1 := by unfold preservationConstant; positivity
  have hv := ENNReal.toReal_mono h₂.ne h₁
  have hw := ENNReal.toReal_mono h₃.ne hl
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (actionConstant_nonneg 1)] at hv
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc] at hw
  exact ⟨hi,hb.trans (mul_le_mul hv hw ENNReal.toReal_nonneg
    (mul_nonneg (actionConstant_nonneg 1) ENNReal.toReal_nonneg))⟩

end Kinetic
end
