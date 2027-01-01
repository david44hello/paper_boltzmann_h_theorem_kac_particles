module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SmoothingMeas
public import Kinetic.WorkBound
public import Kinetic.RotationMotion

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def rotationPairing (R : Vel ≃ₗᵢ[ℝ] Vel) (F U : Pair → ℝ) (z : Pair) : ℝ :=
  U z * Real.log (F (turn R z) / F z)

def smoothedPairing (δ : ℝ) (R : Vel ≃ₗᵢ[ℝ] Vel) (F U : Pair → ℝ) : Pair → ℝ :=
  rotationPairing R (pairSmoothed δ F) (Function.uncurry (smoothFlux δ U))

theorem rotation_work_bound {F U : Pair → ℝ} (hm : Measurable F) (hu : Measurable U)
    (hp : ∀ z, 0 ≤ F z) {R : Vel ≃ₗᵢ[ℝ] Vel} {w : Vel → ℝ} (hw : Measurable w)
    (hb : ∀ᵐ z : Pair, 0 ≤ w z.2) {A D : ℝ≥0∞}
    (hA : A < ⊤) (hD : D < ⊤) (ha : rotA R w F U ≤ A) (hd : rotD R w F ≤ D) :
    Integrable (rotationPairing R F U) ∧
    (∫ z, |rotationPairing R F U z|)^2 ≤ A.toReal * D.toReal := by
  obtain ⟨hi,h⟩ := pairing_integrable hm (hm.comp (turn_preserves R).measurable) hu
    (hw.comp measurable_snd) (ae_of_all volume hp) (ae_of_all volume fun z => hp (turn R z))
    hb (lt_of_le_of_lt ha hA) (lt_of_le_of_lt hd hD)
  exact ⟨hi, h.trans (mul_le_mul (ENNReal.toReal_mono hA.ne ha)
    (ENNReal.toReal_mono hD.ne hd) ENNReal.toReal_nonneg ENNReal.toReal_nonneg)⟩

theorem smoothed_work_bound {δ a B : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) {F U : Pair → ℝ} (hf : Integrable F)
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F) (hU : Measurable U)
    {R : Vel ≃ₗᵢ[ℝ] Vel} (hfin : rotA R w F U < ⊤) {D : ℝ≥0∞} (hD : D < ⊤)
    (hb : rotD R w (pairSmoothed δ F) ≤ D) :
    Integrable (smoothedPairing δ R F U) ∧
    (∫ z, |smoothedPairing δ R F U z|)^2 ≤
      actionConstant B * (rotA R w F U).toReal * D.toReal := by
  have hc : 0 ≤ actionConstant B := by unfold actionConstant nearConstant; positivity
  have h := rotation_work_bound (smoothPair_meas hm δ) (smoothFlux_meas hU δ)
    (smoothPair_nonneg hp hd) hw.measurable (pair_norm_pos.mono fun _ hz => (hw.pos hz).le)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin) hD
    (rotation_action hw ha hu hd hf hm hp he hU hfin) hb
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h

/-- The absolute convergence in Lemma 3.4 and the bound needed to integrate the angle. -/
theorem smoothed_work_motion {δ a B ψ : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) (hd' : δ ≤ 1) (hψ : 0 ≤ ψ)
    {F U : Pair → ℝ} (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z)
    (he : evenPair F) (hU : Measurable U) (hM : pairMoment F < ⊤)
    {R : Vel ≃ₗᵢ[ℝ] Vel} (hR : ∀ k, ‖k-R k‖ ≤ ψ*‖k‖) (hfin : rotA R w F U < ⊤) :
    Integrable (smoothedPairing δ R F U) ∧
    (∫ z, |smoothedPairing δ R F U z|)^2 ≤
      actionConstant B * (rotA R w F U).toReal *
        ((B * Real.exp 81 + B) * δ ^ (-a-2) * ψ^2 * (pairMoment F).toReal) := by
  have hb := zero_le_one.trans hw.one_le
  have h := smoothed_work_bound hw ha hu hd hf hm hp he hU hfin
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM)
    (rotation_motion hw ha hu hd hd' hψ hf hm hp he hR)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h

/-- The width-independent bound in the proof of Theorem 3.2 where both costs are finite. -/
theorem smoothed_work_uniform {δ a B : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) {F U : Pair → ℝ} (hf : Integrable F)
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F) (hU : Measurable U)
    {R : Vel ≃ₗᵢ[ℝ] Vel} (hfin : rotA R w F U < ⊤) (hD : rotD R w F < ⊤) :
    Integrable (smoothedPairing δ R F U) ∧
    (∫ z, |smoothedPairing δ R F U z|)^2 ≤
      actionConstant B * (rotA R w F U).toReal *
        (preservationConstant B * (rotD R w F).toReal) := by
  have hc : 0 ≤ preservationConstant B := by unfold preservationConstant; positivity
  have h := smoothed_work_bound hw ha hu hd hf hm hp he hU hfin
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD)
    (rotation_dissipation hw ha hu hd hf hm hp he R)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h

end Kinetic
end
