module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauWidth

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


section
variable {a δ r : ℝ} {F U G : Pair → ℝ} {i : Fin 3}

theorem far_scalar_work (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) (hr : δ ≤ r)
    (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z)
    (he : evenPair F) (hU : Measurable U) (hfin : scalarAction a F U < ⊤) (i : Fin 3)
    (x : Pair) (hk : 0 < ‖x.2‖) :
    (smoothScalarWork δ i F (outerFlux r U) x)^2 ≤
      actionMajorant δ 1 (LinearIsometryEquiv.refl ℝ Vel) (radialPower a) F (outerFlux r U) x *
        scalarField (-a) (pairSmoothed δ F) (angularSmooth δ i F) x := by
  let V := outerFlux r U
  let R := LinearIsometryEquiv.refl ℝ Vel
  have hw := radialPower_weight a
  have hv := outerFlux_measurable hU r
  have hc := (cut_action r U F (radialPower a) R).2.trans_lt hfin
  have hj := (cut_smoothing hr hd (rotation_outer_integrable hw ha hd hf hm hp hU hfin)
    (rotation_outer_integrable hw ha (hd.trans_le hr) hf hm hp hU hfin) x.1 x.2).1
  have hx : smoothScalarWork δ i F V x =
      scalarWork (pairSmoothed δ F) (angularSmooth δ i F) (pairSmoothed δ V) x := by
    unfold smoothScalarWork scalarWork Function.uncurry
    rw [show smoothFlux δ V x.1 x.2 = _ from hj]
    rfl
  rw [hx]
  have hM := actionMajorant_nonneg (R := R) (B := 1) (w := radialPower a) (F := F) (U := V) hd x
  rcases (smoothPair_nonneg hp hd x).eq_or_lt with h0|h0
  · simp only [scalarWork,← h0,div_zero,mul_zero,zero_pow two_ne_zero]
    exact mul_nonneg hM (scalarField_nonneg _ _ _ _)
  refine (scalarWork_square a _ _ _ _ hk h0 le_rfl).trans
    (mul_le_mul_of_nonneg_right ?_ (scalarField_nonneg _ _ _ _))
  have h := far_action hw ha hu hd hf hm hp he hv hc x.1 x.2 hk
  rw [(cut_nested hr U).1] at h
  obtain ⟨ht,hi⟩ := real_action hm hv hw.measurable hc
  have h' := h.trans_eq (widen_real hd hi ht (show 0 ≤ farConstant 1 by unfold farConstant; positivity) x)
  have h'' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h'
  exact h''.trans_eq (ENNReal.toReal_ofReal hM)

theorem scalar_field_preserved (hd : 0 < δ) (hm : Measurable F)
    (hD : scalarAction (-a) F G < ⊤)
    (hl : scalarAction (-a) (pairSmoothed δ F) (angularSmooth δ i F) ≤
      ENNReal.ofReal (preservationConstant 1) * scalarAction (-a) F G) :
    Integrable (scalarField (-a) (pairSmoothed δ F) (angularSmooth δ i F)) ∧
    (∫ z, scalarField (-a) (pairSmoothed δ F) (angularSmooth δ i F) z) ≤
      preservationConstant 1 * (scalarAction (-a) F G).toReal := by
  have ht := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := preservationConstant 1)) hD
  obtain ⟨hi,he⟩ := scalarField_integral (smoothPair_meas hm δ)
    (angularSmooth_measurable hm δ i) (hl.trans_lt ht)
  have hf := ENNReal.toReal_mono ht.ne hl
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by unfold preservationConstant; positivity :
    0 ≤ preservationConstant 1)] at hf
  exact ⟨hi,he.trans_le hf⟩
end

end Kinetic
end
