module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NearKernel
public import Kinetic.CenteredAlgebra
public import Kinetic.CenteredEnvelope
public import Kinetic.ToRealDom
public import Kinetic.RadialMeas

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def nearConstant (B : ℝ) : ℝ := 32 * B^2 * Real.exp 110 * Real.exp 1

theorem near_action {δ a B : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) {F U : Pair → ℝ} (hf : Integrable F)
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F) (hU : Measurable U)
    {R : Vel ≃ₗᵢ[ℝ] Vel} (hfin : rotA R w F U < ⊤) (c k : Vel) (hk : 0 < ‖k‖) :
    quadratic (smallFlux δ U c k) (w k * localMean R (pairSmoothed δ F) (c,k)) ≤
      ∫⁻ z, gaussianKernel δ (2*δ) (fun _ => 0) (c,k) z *
        (ENNReal.ofReal (nearConstant B) * actionDensity R w F U z) := by
  let A := actionDensity R w F U
  have hd' : Integrable (centerCost δ c A) :=
    centerCost_integrable hd c (real_action hm hU hw.measurable hfin).2
  have hD : 0 ≤ ∫ z, centerCost δ c A z :=
    integral_nonneg fun z => mul_nonneg (center_bound hd _).1.le ENNReal.toReal_nonneg
  obtain ⟨hN, hM⟩ := mass_floor hf hp he hd R c k
  obtain ⟨hi, hl⟩ := near_cs hw ha hu hd hf hm hp hU hfin c
  have hv := (centered_gain hd hU (centeredSmall_measurable hU δ) c k hi).2
  have hq := (rel_bound hd k).1.le
  have hq' := (rel_bound (δ := 2*δ) (by positivity) k).1.le
  have hm0 := (mul_nonneg hq hN).trans hM
  have hw' := (hw.pos hk).le
  have hs := centered_algebra hq (gain_nonneg δ k) hN hw' (zero_le_one.trans hw.one_le)
    hD (by positivity : 0 ≤ δ^4 * δ^(-a)) hq' hM hl hv (centered_envelope hw ha hu hd hk)
  have hb : 0 ≤ nearConstant B := by unfold nearConstant; positivity
  have hr := mul_nonneg hq' hb
  refine le_trans (quadratic_of_square (mul_nonneg hw' hm0) (mul_nonneg hr hD) hs) ?_
  have hbnd := weighted_ofReal_transfer (A := A) (p := fun z => gCenter δ (c-z.1))
    hr (fun z => (center_bound hd _).1.le) hd'
  refine le_trans hbnd (lintegral_mono ?_)
  intro z
  simp only [gaussianKernel, sub_zero, ENNReal.ofReal_mul hq', mul_assoc]
  exact le_rfl

end Kinetic
end
