module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.FarControl
public import Kinetic.GaussianApproximation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def actionMajorant (δ B : ℝ) (R : Vel ≃ₗᵢ[ℝ] Vel) (w : Vel → ℝ)
    (F U : Pair → ℝ) (x : Pair) : ℝ :=
  farConstant B * widen δ (actionField R w F U) x

section
variable {F U : Pair → ℝ} {R : Vel ≃ₗᵢ[ℝ] Vel} {a B r δ : ℝ} {w : Vel → ℝ}

theorem actionMajorant_nonneg (hd : 0 < δ) (x : Pair) :
    0 ≤ actionMajorant δ B R w F U x := by
  apply mul_nonneg (show 0 ≤ farConstant B by unfold farConstant; positivity)
  exact integral_nonneg fun z => mul_nonneg (wide_nonneg hd _) ENNReal.toReal_nonneg

theorem actionMajorant_integrable (hd : 0 < δ) (hw : PowerWeight a B w)
    (hm : Measurable F) (hU : Measurable U) (hfin : rotA R w F U < ⊤) :
    Integrable (actionMajorant δ B R w F U) :=
  (widen_L1 hd (measurable_actionDensity hm hU hw.measurable R) hfin).const_mul _

theorem actionMajorant_limit (hw : PowerWeight a B w) (hm : Measurable F)
    (hU : Measurable U) (hfin : rotA R w F U < ⊤)
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (ht : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |actionMajorant (d n) B R w F U x -
      farConstant B * actionField R w F U x|) atTop (𝓝 0) := by
  have hi : Integrable (actionField R w F U) := (real_action hm hU hw.measurable hfin).2
  have hA := (measurable_actionDensity hm hU hw.measurable R).ennreal_toReal
  have h := (widen_L1_limit hi hA hd ht).const_mul |farConstant B|
  simpa only [actionMajorant, ← mul_sub, abs_mul, integral_const_mul, mul_zero] using h

theorem cut_majorization (hw : PowerWeight a B w) (ha : 0 < a) (hu : a ≤ 4)
    (hd : 0 < δ) (hr : δ ≤ r)
    (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F)
    (hU : Measurable U) (hfin : rotA R w F U < ⊤) :
    ∀ᵐ z, (smoothedPairing δ R F (outerFlux r U) z)^2 ≤
      actionMajorant δ B R w F (outerFlux r U) z *
        dissipField R w (pairSmoothed δ F) z := by
  rw [smoothed_far_eq hw ha hd hr hf hm hp hU hfin]
  filter_upwards [pair_norm_pos] with z hz
  exact far_envelope hw ha hu hd hf hm hp he (outerFlux_measurable hU r)
    ((cut_action r U F w R).2.trans_lt hfin) (cut_nested hr U).1 z hz

theorem rotation_work_integrable (hw : PowerWeight a B w) (hm : Measurable F)
    (hp : ∀ z, 0 ≤ F z) (hU : Measurable U)
    (hfin : rotA R w F U < ⊤) (hD : rotD R w F < ⊤) :
    Integrable (rotationPairing R F U) :=
  (rotation_work_bound hm hU hp hw.measurable
    (pair_norm_pos.mono fun _ hz => (hw.pos hz).le) hfin hD le_rfl le_rfl).1

end

end Kinetic
end
